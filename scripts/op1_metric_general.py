import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
from op2_entropy import symmetric_balanced, polish
rng = np.random.default_rng(19); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
vec = lambda a, b, c: np.concatenate([a.ravel(), b.ravel(), c.ravel()])
for n in (3, 4):
    worst = 0
    for _ in range(5):
        lam, R = cn(n), cn(n)
        v, Aso, psi = symmetric_balanced(lam, R, rng); v = polish(v, n)
        A, B, C = v
        # S with A = S Lam S^-1, S complex orthogonal (symmetric gauge): S = exp(i Aso / 2), re-derived from polished v
        l, V = np.linalg.eig(A); V = V[:, [int(np.argmin(abs(l - x))) for x in lam]]
        V = V / np.sqrt(np.sum(V * V, axis=0))           # complex-orthonormal columns (V^T V = I) for symmetric A
        S = V * (np.linalg.solve(V, B).ravel() / psi)    # match B = S psi
        Si = np.linalg.inv(S)
        lifts = []
        for j in range(2 * n):
            dl = np.zeros(n, complex); dp = np.zeros(n, complex)
            if j < n: dl[j] = 1
            else: dp[j - n] = 1 / (2 * psi[j - n])
            lifts.append(vec(S @ np.diag(dl) @ Si, S @ dp, dp @ Si))
        Vm = np.column_stack(lifts)
        full = [np.eye(n)[:, [i]] @ np.eye(n)[[j]] for i in range(n) for j in range(n)]
        o_basis = [M - M.T for M in full if np.argmax(M) // n < np.argmax(M) % n]
        def proj(basis):
            Tc = np.column_stack([vec(X @ A - A @ X, X @ B, -C @ X) for X in basis])
            W = Vm - Tc @ np.linalg.lstsq(Tc, Vm, rcond=None)[0]
            return W.conj().T @ W
        h_full, h_o = proj(full), proj(o_basis)
        worst = max(worst, np.linalg.norm(h_full - h_o) / np.linalg.norm(h_full))
    print(f"n={n}: |h(full projection) - h(o(n,C)-only projection)| / |h| <= {worst:.1e}")
