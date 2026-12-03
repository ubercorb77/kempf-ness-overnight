import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
from op2_entropy import symmetric_balanced, polish
rng = np.random.default_rng(41); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
def cm_triple(x, y, u, v):
    n = len(x); Y = np.diag(y).astype(float)
    for i in range(n):
        for j in range(n):
            if i != j: Y[i, j] = (v[i] * u[j] - u[i] * v[j]) / (x[i] - x[j])
    A = np.diag(x) + 1j * Y; B = (u + 1j * v).reshape(n, 1)
    return A, B, B.T.copy()
def spectral(x, y, u, v):
    A, B, C = cm_triple(x, y, u, v); lam, V = np.linalg.eig(A)
    R = (C @ V).ravel() * np.linalg.solve(V, B).ravel(); o = np.argsort(lam.real)
    return np.concatenate([lam[o].real, lam[o].imag, R[o].real, R[o].imag])
for n in range(2, 7):
    mus, devs, ranks = [], [], []
    for _ in range(6):
        x, y, u, v = (rng.normal(size=n) for _ in range(4))
        mus.append(np.linalg.norm(kn.mu(*cm_triple(x, y, u, v))))
        p = np.concatenate([x, y, u, v]); f0 = spectral(*np.split(p, 4)); eps = 1e-6
        J = np.column_stack([(spectral(*np.split(p + eps * e, 4)) - spectral(*np.split(p - eps * e, 4))) / (2 * eps) for e in np.eye(4 * n)])
        sv = np.linalg.svd(J, compute_uv=False); ranks.append(int(np.sum(sv > 1e-7 * sv[0])))
        # (b) converse: balanced symmetric realization -> CM form
        vb = polish(symmetric_balanced(cn(n), cn(n), rng)[0], n)
        A, B = vb[0], vb[1][:, 0]
        xs, O = np.linalg.eigh(A.real)                       # real orthogonal O keeps the symmetric form
        A2, B2 = O.T @ A @ O, O.T @ B
        Yr = A2.imag; uu, vv = B2.real, B2.imag
        pred = np.array([[(vv[i] * uu[j] - uu[i] * vv[j]) / (xs[i] - xs[j]) if i != j else Yr[i, i] for j in range(n)] for i in range(n)])
        devs.append(np.linalg.norm(Yr - pred) / np.linalg.norm(Yr))
    print(f"n={n}: (a) max |mu| at CM triples {max(mus):.1e};  (b) converse deviation {max(devs):.1e};  (c) Jacobian rank {set(ranks)} of {4 * n}")
