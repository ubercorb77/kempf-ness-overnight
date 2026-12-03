import sys, numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
rng = np.random.default_rng(4); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
eU, eS, eK = 0, 0, 0
for n in (3, 4, 6):
    for m in (1, 2, 3):
        for _ in range(5):
            X = cn(n, n); A0 = (X + X.T) / 2; B0 = cn(n, m); C0 = B0.T.copy()   # complex-symmetric realization
            M = np.eye(n) + 0.6 * cn(n, n)
            A, B, C = kn.act(M, A0, B0, C0)
            A, B, C, _ = kn.newton_balance(A, B, C)
            # solve for U: A^T U = U A, C^T = U B, B^T = C U*  -> linear in U from first two
            I = np.eye(n)
            Mlin = np.vstack([np.kron(I, A.T) - np.kron(A.T, I), np.kron(B.T, I)])  # vec(A^T U - U A), vec(U B)
            rhs = np.concatenate([np.zeros(n * n), C.T.reshape(-1, order="F")])
            u = np.linalg.lstsq(Mlin, rhs, rcond=None)[0]; U = u.reshape(n, n, order="F")
            eU = max(eU, np.linalg.norm(U @ U.conj().T - I) + np.linalg.norm(A.T @ U - U @ A) + np.linalg.norm(B.T - C @ U.conj().T))
            eS = max(eS, np.linalg.norm(U - U.T))
            # (b) complex-orthogonal gauge only: P = expm(i S), S real antisymmetric (the Pos part of O(n,C))
            Kfull = kn.K(A, B, C)
            def f(x):
                S = np.zeros((n, n)); S[np.triu_indices(n, 1)] = x; S = S - S.T
                P = expm(1j * S)
                return kn.K(*kn.act(P, A0, B0, C0))
            # O(n,C) = O(n) x exp(i so(n)); O(n) preserves K, so minimizing over exp(i so(n)) suffices
            r = min((minimize(f, rng.normal(size=n * (n - 1) // 2) * 0.1, method="BFGS", options=dict(gtol=1e-11)) for _ in range(3)), key=lambda r: r.fun)
            eK = max(eK, abs(r.fun - Kfull) / Kfull)
print(f"(a) U unitary & intertwines: max residual {eU:.2e};  |U - U^T| max {eS:.2e}")
print(f"(b) min over exp(i so(n)) gauge of symmetric realization vs full GL(n) min: max rel diff {eK:.2e}")
