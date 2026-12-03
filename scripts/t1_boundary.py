import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
rng = np.random.default_rng(14); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
def best_U_residual(A, B, C):
    n = A.shape[0]; I = np.eye(n)
    M = np.vstack([np.kron(I, A.T) - np.kron(A.T, I), np.kron(B.T, I)])
    rhs = np.concatenate([np.zeros(n * n), C.T.reshape(-1, order="F")])
    u, res, *_ = np.linalg.lstsq(M, rhs, rcond=None); U = u.reshape(n, n, order="F")
    return np.linalg.norm(M @ u - rhs) / np.linalg.norm(rhs), np.linalg.norm(U @ U.conj().T - I)
for kind in ("reciprocal", "non-reciprocal"):
    out = []
    for n in (3, 4):
        for _ in range(5):
            X = cn(n, n); B = cn(n, 2)
            if kind == "reciprocal": A, C = (X + X.T) / 2, B.T.copy()
            else: A, C = X, cn(2, n)
            A, B, C = kn.act(np.eye(n) + 0.5 * cn(n, n), A, B, C)
            A, B, C, _ = kn.newton_balance(A, B, C)
            out.append(best_U_residual(A, B, C))
    print(f"{kind:15s}: intertwining residual of best U: max {max(o[0] for o in out):.1e} min {min(o[0] for o in out):.1e}; unitarity defect max {max(o[1] for o in out):.1e}")
