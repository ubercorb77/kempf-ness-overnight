"""Is det = prod|c| forced by torus stationarity alone? For random Gamma0, minimize
W(t) = 1* (T* G0 T) 1 + c (T* G0 T)^-1 c*  over t in (C*)^n, then compare det(T* G0 T) with prod |c|."""
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(9); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
out = []
for n in (2, 3, 4, 6):
    for _ in range(10):
        X = cn(n, n); G0 = X.conj().T @ X + 0.2 * np.eye(n); c = cn(n); G0i = np.linalg.inv(G0)
        def W(x):
            t = np.exp(x[:n] + 1j * x[n:])
            G = np.conj(t)[:, None] * G0 * t[None, :]
            Gi = G0i / np.conj(t)[None, :] / t[:, None]
            return np.real(G.sum() + c @ Gi @ c.conj())
        r = min((minimize(W, rng.normal(size=2 * n) * 0.3, method="BFGS", options=dict(gtol=1e-12)) for _ in range(3)), key=lambda r: r.fun)
        t = np.exp(r.x[:n] + 1j * r.x[n:])
        G = np.conj(t)[:, None] * G0 * t[None, :]
        out.append((n, np.real(np.linalg.det(G)) / np.prod(abs(c))))
for n in (2, 3, 4, 6):
    v = [o[1] for o in out if o[0] == n]
    print(f"n={n}: det(T*G0T)/prod|c| at torus optimum: min {min(v):.6f} max {max(v):.6f}")
