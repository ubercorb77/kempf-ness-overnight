"""G30: matrix-free Levenberg-Marquardt (Gauss-Newton + CG) for banded SISO Markov fitting.

theta = (sub, main, sup, B, C) complex. Model m_k = C . (A^k B), k < K (holomorphic => complex-linear Jacobian J).
J v   : forward mode  dP_0 = dB, dP_{k+1} = A dP_k + dA P_k,  dm_k = C . dP_k + dC . P_k
J^H u : the costate pass of scale_banded.loss_grad with the residual replaced by u.
Cost unit = one gradient-equivalent (one forward + one adjoint pass); a CG step costs one unit.
Usage: scale_gn.py n1,n2 seeds
"""
import sys, time, json
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from scale_banded import forward, matvec, make_truth, loss_grad


def jvp(d, B, C, P, dd, dB, dC):
    K = P.shape[0]; dP = dB.copy(); out = np.empty(K, complex)
    for k in range(K):
        out[k] = C @ dP + dC @ P[k]
        dP = matvec(d, dP) + matvec(dd, P[k])
    return out


def vjp(d, B, C, u):
    # loss_grad computes J^H r for L = sum |m - h|^2 with r = m - h; pass h = m - u so that r = u
    _, m = forward(d, B, C, len(u))
    _, gd, gB, gC = loss_grad(d, B, C, m - u)
    return gd, gB, gC


def pack(gd, gB, gC): return np.concatenate([*gd, gB, gC])
def unpack(x, n):
    a, b, c = n - 1, 2 * n - 1, 3 * n - 2
    return [x[:a], x[a:b], x[b:c]], x[c:c + n], x[c + n:]


def run(n, seed, target=1e-2, noise=1e-3, budget=30000, cg_max=25):
    rng = np.random.default_rng(seed)
    d0, B0, C0 = make_truth(n, rng)
    K = 2 * n
    _, htrue = forward(d0, B0, C0, 2 * K)
    h = htrue[:K] + noise * np.linalg.norm(htrue[:K]) / np.sqrt(K) * (rng.normal(size=K) + 1j * rng.normal(size=K)) / np.sqrt(2)
    r2 = np.random.default_rng(seed + 777)
    c2 = lambda k, sc: sc * (r2.normal(size=k) + 1j * r2.normal(size=k)) / np.sqrt(2)
    d = [c2(n - 1, 0.3), c2(n, 0.3), c2(n - 1, 0.3)]
    gers = np.abs(d[1]).copy(); gers[1:] += np.abs(d[0]); gers[:-1] += np.abs(d[2]); d = [x * (0.7 / gers.max()) for x in d]
    B, C = c2(n, 0.3 / np.sqrt(n)), c2(n, 0.3)
    lam, cost, outer, t0 = 1.0, 0, 0, time.perf_counter()
    while cost < budget:
        P, m = forward(d, B, C, K); r = m - h; L = np.sum(abs(r) ** 2); cost += 1
        err = np.linalg.norm(forward(d, B, C, 2 * K)[1] - htrue) / np.linalg.norm(htrue)
        if err < target:
            return dict(n=n, seed=seed, outer=outer, cost=cost, err=float(err), sec=round(time.perf_counter() - t0, 1))
        g = pack(*vjp(d, B, C, r)); cost += 1
        # CG on (J^H J + lam I) x = -g
        def Hv(x):
            dd, dB, dC = unpack(x, n)
            return pack(*vjp(d, B, C, jvp(d, B, C, P, dd, dB, dC))) + lam * x
        x = np.zeros_like(g); res = -g.copy(); p = res.copy(); rr = np.vdot(res, res).real
        for _ in range(cg_max):
            Ap = Hv(p); cost += 1
            a = rr / np.vdot(p, Ap).real; x += a * p; res -= a * Ap
            rr_new = np.vdot(res, res).real
            if rr_new < 1e-6 * np.vdot(g, g).real: break
            p = res + (rr_new / rr) * p; rr = rr_new
        dd, dB, dC = unpack(x, n)
        d2 = [a_ + b_ for a_, b_ in zip(d, dd)]; B2, C2 = B + dB, C + dC
        L2 = np.sum(abs(forward(d2, B2, C2, K)[1] - h) ** 2); cost += 1
        if np.isfinite(L2) and L2 < L:
            d, B, C = d2, B2, C2; lam = max(lam / 3, 1e-9)
        else:
            lam *= 4
        outer += 1
    return dict(n=n, seed=seed, outer=outer, cost=cost, err=float(err), sec=round(time.perf_counter() - t0, 1), reached=False)


if __name__ == "__main__":
    rng = np.random.default_rng(0); n = 6
    c = lambda k: rng.normal(size=k) + 1j * rng.normal(size=k)
    d = [0.3 * c(n - 1), 0.3 * c(n), 0.3 * c(n - 1)]; B, C = c(n), c(n); K = 10
    P, m = forward(d, B, C, K)
    dd, dB, dC = [c(n - 1), c(n), c(n - 1)], c(n), c(n); eps = 1e-6
    fd = (forward([a + eps * b for a, b in zip(d, dd)], B + eps * dB, C + eps * dC, K)[1]
          - forward([a - eps * b for a, b in zip(d, dd)], B - eps * dB, C - eps * dC, K)[1]) / (2 * eps)
    print(f"Jv check: rel err {np.linalg.norm(fd - jvp(d, B, C, P, dd, dB, dC)) / np.linalg.norm(fd):.1e}", flush=True)
    u = c(K); lhs = np.vdot(u, jvp(d, B, C, P, dd, dB, dC)); rhs = np.vdot(pack(*vjp(d, B, C, u)), pack(dd, dB, dC))
    print(f"adjoint check <u, Jv> vs <J^H u, v>: rel err {abs(lhs - rhs) / abs(lhs):.1e}", flush=True)
    ns = [int(a) for a in sys.argv[1].split(",")] if len(sys.argv) > 1 else [100]
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for n in ns:
        for s in range(seeds):
            print(json.dumps(run(n, s)), flush=True)
