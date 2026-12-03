import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
def check(n, rng):
    lam = rng.normal(size=n) + 1j * rng.normal(size=n); R = rng.normal(size=n) + 1j * rng.normal(size=n)
    A, B, C = kn.realization(lam, R); A, B, C, _ = kn.newton_balance(A, B, C, tol=1e-15)
    l, Vv = np.linalg.eig(A); Vv = Vv[:, [int(np.argmin(abs(l - x))) for x in lam]]
    S = Vv * np.linalg.solve(Vv, B).ravel(); Si = np.linalg.inv(S)
    A, B, C = S @ np.diag(lam) @ Si, S @ np.ones((n, 1)), R.reshape(1, n) @ Si
    vec = lambda a, b, c: np.concatenate([a.ravel(), b.ravel(), c.ravel()])
    basis = []
    for i in range(n):
        for j in range(n):
            E = np.zeros((n, n), complex); E[i, j] = 1; basis.append(E)
    Tc = np.column_stack([vec(X @ A - A @ X, X @ B, -C @ X) for X in basis])
    lifts = []
    for j in range(2 * n):
        dl = np.zeros(n, complex); dR = np.zeros(n, complex)
        (dl if j < n else dR)[j % n] = 1
        lifts.append(vec(S @ np.diag(dl) @ Si, np.zeros((n, 1)), dR.reshape(1, n) @ Si))
    Vm = np.column_stack(lifts); TT = Tc.conj().T @ Tc
    W = Vm - Tc @ np.linalg.solve(TT, Tc.conj().T @ Vm); h = W.conj().T @ W
    V4 = np.prod([abs(lam[a] - lam[b]) ** 4 for a in range(n) for b in range(a + 1, n)])
    return np.real(np.linalg.det(TT) * np.linalg.det(h)) / V4, np.linalg.norm(kn.mu(A, B, C))
rng = np.random.default_rng(12)
for n in (2, 3, 4, 5):
    r = [check(n, rng) for _ in range(10)]
    print(f"n={n}: det(T*T) det(h) / |V|^4 in [{min(x[0] for x in r):.12f}, {max(x[0] for x in r):.12f}]   (|mu| <= {max(x[1] for x in r):.1e})")
