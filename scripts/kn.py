"""Core Kempf–Ness tools (float64 numpy), shared by the overnight scripts.

Conventions follow the notes: gauge action M.(A,B,C) = (M A M^-1, M B, C M^-1),
K = |A|^2 + |B|^2 + |C|^2, mu = [A,A*] + BB* - C*C.
"""
from __future__ import annotations

import numpy as np
from scipy.linalg import expm, sqrtm


def K(A, B, C):
    return np.linalg.norm(A) ** 2 + np.linalg.norm(B) ** 2 + np.linalg.norm(C) ** 2


def mu(A, B, C):
    return A @ A.conj().T - A.conj().T @ A + B @ B.conj().T - C.conj().T @ C


def act(M, A, B, C):
    Mi = np.linalg.inv(M)
    return M @ A @ Mi, M @ B, C @ Mi


def balance(A, B, C, tol=1e-13, maxit=200000):
    """Steepest descent of K along the positive gauge directions, M = expm(-eta mu), with backtracking.
    dK/dt along expm(tX) is 2 Re tr(X mu); K is geodesically convex (Thm 3.9), so this converges."""
    eta = 0.1 / max(K(A, B, C), 1e-12)
    k = K(A, B, C)
    for it in range(maxit):
        m = mu(A, B, C)
        nm = np.linalg.norm(m)
        if nm < tol * max(1.0, k):
            return A, B, C, it
        while True:
            A2, B2, C2 = act(expm(-eta * m), A, B, C)
            k2 = K(A2, B2, C2)
            if k2 <= k - 0.5 * eta * nm**2 * 2 * 0.5:
                break
            eta *= 0.5
        A, B, C, k = A2, B2, C2, k2
        eta *= 1.5
    raise RuntimeError(f"balance did not converge, |mu|={nm:.2e}")


def newton_balance(A, B, C, tol=1e-14, maxit=100):
    """Riemannian Newton on Pos(n): solve T*T(xi) = -mu for Hermitian xi, step M = expm(xi)."""
    n = A.shape[0]
    for it in range(maxit):
        m = mu(A, B, C)
        if np.linalg.norm(m) < tol * max(1.0, K(A, B, C)):
            return A, B, C, it
        # build T*T on Hermitian basis numerically (n^2 real dims)
        basis = []
        for i in range(n):
            E = np.zeros((n, n), complex); E[i, i] = 1; basis.append(E)
        for i in range(n):
            for j in range(i + 1, n):
                E = np.zeros((n, n), complex); E[i, j] = E[j, i] = 1; basis.append(E / np.sqrt(2))
                E = np.zeros((n, n), complex); E[i, j] = 1j; E[j, i] = -1j; basis.append(E / np.sqrt(2))

        # Jacobian of mu along Hermitian gauge directions, by central differences
        def mu_at(X):
            return mu(*act(expm(X), A, B, C))
        h = 1e-6
        J = np.zeros((len(basis), len(basis)))
        g = np.array([np.real(np.trace(E @ m)) for E in basis])
        for a, E in enumerate(basis):
            dm = (mu_at(h * E) - mu_at(-h * E)) / (2 * h)
            J[:, a] = [np.real(np.trace(F @ dm)) for F in basis]
        x = np.linalg.solve(J, -g)
        X = sum(xi * E for xi, E in zip(x, basis))
        A, B, C = act(expm(X), A, B, C)
    raise RuntimeError("newton_balance did not converge")


def realization(lams, R):
    """SISO realization with b_hat = 1, c_hat = R, A = diag(lams)."""
    n = len(lams)
    return np.diag(lams).astype(complex), np.ones((n, 1), complex), np.array(R, complex).reshape(1, n)


def gamma_of(A, B):
    """Gamma = S*S where A = S Lam S^-1 with S normalized so that S^-1 B = 1 (SISO gauge of the notes)."""
    lam, V = np.linalg.eig(A)
    w = np.linalg.solve(V, B).ravel()
    S = V * w  # scale columns
    return lam, S.conj().T @ S


def n2_tau(D, r1, r2, theta):
    P = r1 + r2
    Q = 2 * np.sqrt(r1 * r2) * abs(np.sin(theta / 2))
    if Q == 0:
        return 0.0, 0.0
    beta = np.arctanh(min(Q / P, 1 - 1e-16))
    lo, hi = 0.0, beta
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if D * np.sinh(mid) + P * np.tanh(mid) - Q > 0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi), beta


def pairwise_g(lams, R):
    """Pairwise prediction of normalized shear g_{mu nu} from the exact n = 2 formula."""
    n = len(lams)
    G = np.eye(n, dtype=complex)
    for i in range(n):
        for j in range(i + 1, n):
            theta = np.angle(R[i] * np.conj(R[j]))
            tau, _ = n2_tau(abs(lams[i] - lams[j]) ** 2, abs(R[i]), abs(R[j]), theta)
            ph = -np.conj(1 - np.exp(1j * theta))
            ph = ph / abs(ph) if abs(ph) > 0 else 1
            G[i, j] = np.tanh(tau) * ph
            G[j, i] = np.conj(G[i, j])
    return G


def normalized(G):
    d = np.sqrt(np.real(np.diag(G)))
    return G / np.outer(d, d)
