"""OP2 / G14-G15: T*T on u(n) at the complex-symmetric balanced point.

Symmetric balanced realization: v* = e^{iA/2} . (Lam, psi, psi^T), psi = sqrt(R), A in so(n) minimizing the
reduced energy (G10). Basis of u(n): o(n) = real antisymmetric, i sym(n) = i * real symmetric (orthonormal for <x,y> = Re tr(x* y)).
"""
import sys
import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import kn


def skew(x, n):
    A = np.zeros((n, n)); A[np.triu_indices(n, 1)] = x; return A - A.T


def reduced_K(x, lams, psi):
    n = len(lams); E = expm(1j * skew(x, n))
    return np.sum(abs(lams) ** 2) + np.real(lams.conj() @ (E * E - np.eye(n)) @ lams) + 2 * np.real(psi.conj() @ E @ psi)


def symmetric_balanced(lams, R, rng):
    n = len(lams); psi = np.sqrt(np.asarray(R, complex))
    best = min((minimize(reduced_K, rng.normal(size=n * (n - 1) // 2) * 0.1, args=(lams, psi), method="BFGS",
                         options=dict(gtol=1e-13)) for _ in range(3)), key=lambda r: r.fun)
    A = skew(best.x, n)
    S = expm(0.5j * A)
    v = kn.act(S, np.diag(lams).astype(complex), psi.reshape(n, 1), psi.reshape(1, n))
    return v, A, psi


def bases(n):
    o, s = [], []
    for i in range(n):
        for j in range(i + 1, n):
            E = np.zeros((n, n)); E[i, j], E[j, i] = 1, -1; o.append(E.astype(complex) / np.sqrt(2))
    for i in range(n):
        E = np.zeros((n, n), complex); E[i, i] = 1j; s.append(E)
        for j in range(i + 1, n):
            E = np.zeros((n, n), complex); E[i, j] = E[j, i] = 1j / np.sqrt(2); s.append(E)
    return o, s


def T(xi, A, B, C):
    return xi @ A - A @ xi, xi @ B, -C @ xi


def gram(basis, v):
    Ts = [T(x, *v) for x in basis]
    ip = lambda a, b: sum(np.real(np.vdot(p, q)) for p, q in zip(a, b))
    return np.array([[ip(a, b) for b in Ts] for a in Ts])


if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
    print("G14: block structure of T*T on u(n) = o(n) + i sym(n)")
    for n in range(2, 7):
        worst_off, worst_mu, worst_sym = 0, 0, 0
        for _ in range(6):
            lams, R = cn(n) * rng.choice([0.3, 1, 3]), cn(n)
            v, A, psi = symmetric_balanced(lams, R, rng)
            worst_mu = max(worst_mu, np.linalg.norm(kn.mu(*v)))
            worst_sym = max(worst_sym, np.linalg.norm(v[0] - v[0].T) + np.linalg.norm(v[2] - v[1].T))
            o, s = bases(n)
            G = gram(o + s, v)
            k = len(o)
            worst_off = max(worst_off, np.linalg.norm(G[:k, k:]) / np.linalg.norm(G))
        print(f"  n={n}: |off-diagonal block|/|T*T| max {worst_off:.1e}   (|mu| <= {worst_mu:.1e}, symmetry defect <= {worst_sym:.1e})")


def polish(v, n, iters=30):
    """Newton inside the symmetric slice: gauge by expm(sum d_a X_a), X_a = i*xi_a, xi_a in o(n) (complex orthogonal, positive)."""
    o, _ = bases(n)
    Xs = [1j * x for x in o]
    def grad(v):
        m = kn.mu(*v)
        return np.array([2 * np.real(np.trace(X @ m)) for X in Xs])
    for _ in range(iters):
        g = grad(v)
        if np.linalg.norm(g) < 1e-15 * kn.K(*v):
            break
        h = 1e-7
        H = np.column_stack([(grad(kn.act(expm(h * X), *v)) - grad(kn.act(expm(-h * X), *v))) / (2 * h) for X in Xs])
        d = np.linalg.solve(H, -g)
        v = kn.act(expm(sum(di * X for di, X in zip(d, Xs))), *v)
    return v
