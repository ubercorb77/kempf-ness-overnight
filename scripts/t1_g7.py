"""G7: general-n geometry. (1) cosh-distance identity for m = {Gamma b || c*}. (2) is the path s -> Gamma*(s lam) a geodesic?"""
import sys
import numpy as np
from scipy.linalg import expm, logm, sqrtm
from scipy.optimize import minimize, minimize_scalar
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import kn

rng = np.random.default_rng(3)
cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
H = lambda X: (X + X.conj().T) / 2

def dist(G1, G2):
    """symmetric-space distance, normalized so d(I, diag(e^s, e^-s)) = s; det parts removed."""
    n = G1.shape[0]
    G1 = G1 / np.real(np.linalg.det(G1)) ** (1 / n); G2 = G2 / np.real(np.linalg.det(G2)) ** (1 / n)
    R = np.linalg.inv(sqrtm(G1))
    w = np.linalg.eigvalsh(H(R @ G2 @ R))
    return np.linalg.norm(np.log(w)) / np.sqrt(2)

# (1) identity, n = 3, 4
errs = []
for n in (3, 4):
    for _ in range(15):
        b, c = cn(n), cn(n)
        X = cn(n, n); G = X.conj().T @ X + 0.1 * np.eye(n)
        lhs = np.sqrt(np.real(b.conj() @ G @ b) * np.real(c @ np.linalg.inv(G) @ c.conj())) / abs(c @ b)
        # change basis: M b = e1, c M^-1 = (cb) e1^T
        Bs = np.column_stack([b] + [v for v in np.linalg.svd(c.reshape(1, -1))[2][1:].conj()])  # columns: b, basis of ker c
        M = np.linalg.inv(Bs)
        Gp = np.linalg.inv(M).conj().T @ G @ np.linalg.inv(M)
        # distance from Gp to block-diagonal set diag(a, P'), minimize over a, P'
        k = n - 1
        def f(x):
            Hm = np.zeros((k, k), complex); iu = np.triu_indices(k)
            vals = x[1:1 + len(iu[0])] + 1j * np.concatenate([x[1 + len(iu[0]):], np.zeros(0)])[:len(iu[0])] if False else None
            idx = 1
            for i in range(k):
                Hm[i, i] = x[idx]; idx += 1
            for i in range(k):
                for j in range(i + 1, k):
                    Hm[i, j] = x[idx] + 1j * x[idx + 1]; Hm[j, i] = np.conj(Hm[i, j]); idx += 2
            Gm = np.zeros((n, n), complex); Gm[0, 0] = np.exp(x[0]); Gm[1:, 1:] = expm(Hm)
            return dist(Gp, Gm)
        best = min(minimize(f, rng.normal(size=1 + k * k) * 0.1, method="BFGS", options=dict(gtol=1e-11)).fun for _ in range(3))
        errs.append(abs(lhs - np.cosh(best)) / lhs)
print(f"(1) n=3,4: sqrt(b*Gb cG^-1c*)/|cb| vs cosh dist(G, m): worst rel err {max(errs):.2e}")

# (2) path s -> Gamma*(s lam)
def gstar(lams, R):
    A, B, C = kn.realization(lams, R)
    A, B, C, _ = kn.newton_balance(A, B, C)
    lam, G = kn.gamma_of(A, B)
    order = [int(np.argmin(abs(lam - l))) for l in lams]
    return G[np.ix_(order, order)]

def geodesic(G0, G1, t):
    R = sqrtm(G0); Ri = np.linalg.inv(R)
    W = H(Ri @ G1 @ Ri); w, V = np.linalg.eigh(W)
    return R @ (V * w ** t) @ V.conj().T @ R

for n in (2, 3, 4):
    devs = []
    for trial in range(6):
        lams, R = cn(n), cn(n)
        ss = [1e3, 3, 1.5, 0.8, 0.4, 0.2, 0.1, 1e-3]
        Gs = [gstar(s * lams, R) for s in ss]
        G0 = np.diag(np.abs(R)).astype(complex); G1 = Gs[-1]
        L = dist(G0, G1)
        dv = max(minimize_scalar(lambda t: dist(G, geodesic(G0, G1, t)), bounds=(-0.2, 1.2), method="bounded",
                                 options=dict(xatol=1e-10)).fun for G in Gs[1:-1])
        devs.append(dv / L)
        detvar = np.ptp([np.real(np.linalg.det(G)) for G in Gs]) / np.real(np.linalg.det(G0))
    print(f"(2) n={n}: max deviation of balanced path from geodesic / path length: median {np.median(devs):.2e}, max {np.max(devs):.2e};  det variation (last trial) {detvar:.2e}")
