"""G31: wall-clock Ho-Kalman (dense Hankel SVD) vs Gauss-Newton on identical banded data (same truth/noise as scale_gn.run).
Usage: scale_hk.py n1,n2 seeds [gn]   (gn = also time Gauss-Newton)"""
import sys, time, json
import numpy as np
from scipy.linalg import hankel
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from scale_banded import forward, make_truth
import scale_gn

def data(n, seed, noise=1e-3):
    rng = np.random.default_rng(seed); d0, B0, C0 = make_truth(n, rng); K = 2 * n
    _, htrue = forward(d0, B0, C0, 2 * K)
    h = htrue[:K] + noise * np.linalg.norm(htrue[:K]) / np.sqrt(K) * (rng.normal(size=K) + 1j * rng.normal(size=K)) / np.sqrt(2)
    return h, htrue

def ho_kalman(h, n, r):
    H0 = hankel(h[:n], h[n - 1:2 * n - 1]); H1 = hankel(h[1:n + 1], h[n:2 * n])
    U, s, Vh = np.linalg.svd(H0); U, s, Vh = U[:, :r], s[:r], Vh[:r]
    O = U * np.sqrt(s); Ct = np.sqrt(s)[:, None] * Vh
    A = (U.conj().T @ H1 @ Vh.conj().T) / np.sqrt(s)[:, None] / np.sqrt(s)[None, :]
    return A, Ct[:, 0], O[0]

def predict(A, B, C, M):
    out = np.empty(M, complex); v = B.copy()
    for k in range(M): out[k] = C @ v; v = A @ v
    return out

if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1].split(",")]; seeds = int(sys.argv[2]); gn = len(sys.argv) > 3
    for n in ns:
        for s in range(seeds):
            h, htrue = data(n, s); M = len(htrue)
            t0 = time.perf_counter(); A, B, C = ho_kalman(h, n, n); t_hk = time.perf_counter() - t0
            err_full = float(np.linalg.norm(predict(A, B, C, M) - htrue) / np.linalg.norm(htrue))
            # best truncated order (oracle choice, generous to Ho-Kalman)
            best = min((float(np.linalg.norm(predict(*ho_kalman(h, n, r), M) - htrue) / np.linalg.norm(htrue)), r)
                       for r in sorted({max(2, n // 8), n // 4, n // 2, 3 * n // 4, n}))
            sig = 1e-3 * np.linalg.norm(h) / np.sqrt(len(h)); sv = np.linalg.svd(hankel(h[:n], h[n - 1:2 * n - 1]), compute_uv=False)
            r_auto = max(1, int(np.sum(sv > 4 * sig * np.sqrt(n))))   # noise-floor rule, no oracle
            err_auto = float(np.linalg.norm(predict(*ho_kalman(h, n, r_auto), M) - htrue) / np.linalg.norm(htrue))
            rec = dict(n=n, seed=s, hk_sec=round(t_hk, 2), hk_err_full=err_full, hk_err_best=best[0], hk_best_r=best[1], r_auto=r_auto, hk_err_auto=err_auto)
            if gn:
                g = scale_gn.run(n, s); rec.update(gn_sec=g["sec"], gn_cost=g["cost"], gn_err=g["err"])
            print(json.dumps(rec), flush=True)
