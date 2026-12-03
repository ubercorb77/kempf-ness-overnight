"""G22: Markov-parameter fitting in Calogero-Moser coordinates theta = (x, y, u, v) in R^{4n}.
A = diag(x) + i (diag(y) + Y0), Y0_ij = (v_i u_j - u_i v_j)/(x_i - x_j), B = u + iv, C = B^T (balanced by construction)."""
import sys, time
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from scale_sym import loss_grad_sym, markov, run as run_full

def build(th, n):
    x, y, u, v = np.split(th, 4)
    D = x[:, None] - x[None, :]; np.fill_diagonal(D, np.inf)
    W = np.outer(v, u) - np.outer(u, v)
    A = np.diag(x) + 1j * (np.diag(y) + W / D)
    return A, (u + 1j * v).reshape(n, 1), x, y, u, v, D, W

def loss_grad(th, n, h):
    A, B, x, y, u, v, D, W = build(th, n)
    L, G, gB = loss_grad_sym(A, B, h)
    gB = gB.ravel(); Gc = G.conj(); iD = 1 / D; iD2 = iD ** 2
    M = 1j * Gc * (-W * iD2)
    dx = 2 * np.real(np.diag(G)) + 2 * np.real(M.sum(1) - M.sum(0))
    dy = 2 * np.imag(np.diag(G))
    du = 2 * np.real(1j * ((Gc * iD).T @ v - (Gc * iD) @ v)) + 2 * np.real(gB)
    dv = 2 * np.real(1j * ((Gc * iD) @ u - (Gc * iD).T @ u)) + 2 * np.imag(gB)
    return L, np.concatenate([dx, dy, du, dv])

def run(n, seed, iters_max=20000, target=1e-2, noise=1e-3):
    rng = np.random.default_rng(seed)
    cn = lambda *s: (rng.normal(size=s) + 1j * rng.normal(size=s)) / np.sqrt(2)
    A0 = cn(n, n); A0 *= 0.8 / max(abs(np.linalg.eigvals(A0)))
    B0, C0 = cn(n, 1), cn(1, n); K = 4 * n
    htrue = markov(A0, B0, C0, 2 * K)
    h = htrue[:K] + noise * np.linalg.norm(htrue[:K]) / np.sqrt(K) * cn(K)
    r2 = np.random.default_rng(seed + 1000)
    th = np.concatenate([0.5 * np.linspace(-1, 1, n) + 0.02 * r2.normal(size=n), r2.normal(size=n) * 0.05, r2.normal(size=n) * 0.3 / np.sqrt(n), r2.normal(size=n) * 0.3 / np.sqrt(n)])
    eta, t0, err = 1e-2, time.perf_counter(), np.nan
    for it in range(iters_max):
        L, g = loss_grad(th, n, h)
        if it % 25 == 0:
            A, B = build(th, n)[:2]
            err = np.linalg.norm(markov(A, B, B.T, 2 * K) - htrue) / np.linalg.norm(htrue)
            if err < target: return it, time.perf_counter() - t0, err
        gn = g @ g
        while True:
            th2 = th - eta * g
            A2, B2 = build(th2, n)[:2]
            L2 = np.sum(abs(markov(A2, B2, B2.T, K) - h) ** 2)
            if L2 <= L - 0.25 * eta * gn or eta < 1e-14: break
            eta *= 0.5
        th = th2; eta *= 1.3
        if not np.isfinite(th).all(): return None, time.perf_counter() - t0, np.nan
    return None, time.perf_counter() - t0, err

if __name__ == "__main__":
    rng = np.random.default_rng(0); n = 4; h = rng.normal(size=12) + 1j * rng.normal(size=12)
    th = rng.normal(size=4 * n); L, g = loss_grad(th, n, h); e = rng.normal(size=4 * n); eps = 1e-6
    fd = (loss_grad(th + eps * e, n, h)[0] - loss_grad(th - eps * e, n, h)[0]) / (2 * eps)
    print(f"CM grad check: fd {fd:.8f} vs analytic {g @ e:.8f}", flush=True)
    ns = [int(a) for a in sys.argv[1].split(",")] if len(sys.argv) > 1 else [8]; seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    for n in ns:
        res = [run(n, s) for s in range(seeds)]; its = [r[0] for r in res]; ok = [i for i in its if i is not None]
        print(f"n={n:3d} CM  : reached {len(ok)}/{seeds}; iters median {np.median(ok) if ok else float('nan'):.0f}; "
              f"final errs {[f'{r[2]:.1e}' for r in res]}", flush=True)
