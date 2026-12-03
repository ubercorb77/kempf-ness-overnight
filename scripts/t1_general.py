"""Tests for G4 (common perpendicular), G5 (Fiedler identity), G6 (pairwise approximation, general n)."""
import sys

import numpy as np
from scipy.optimize import minimize_scalar

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import kn

rng = np.random.default_rng(7)
cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)


def detnorm(G):
    return G / np.sqrt(np.real(np.linalg.det(G)))


def hdist_cosh(G1, G2):
    """cosh of hyperbolic distance between det-normalized 2x2 Hermitian PD matrices (curvature -1)."""
    return np.real(np.trace(detnorm(G1) @ np.linalg.inv(detnorm(G2)))) / 2


# ---------------- G5: Fiedler identity ----------------
worst = 0
mineig = np.inf
for n in range(2, 9):
    for _ in range(50):
        X = cn(n, n)
        G = X.conj().T @ X + 0.1 * np.eye(n)
        lam = cn(n)
        lhs = np.real(np.trace(np.linalg.inv(G) @ np.diag(lam).conj() @ G @ np.diag(lam))) - np.sum(abs(lam) ** 2)
        F = G * np.linalg.inv(G).T
        rhs = np.real(lam.conj() @ (F - np.eye(n)) @ lam)
        worst = max(worst, abs(lhs - rhs) / (1 + abs(lhs)))
        mineig = min(mineig, np.linalg.eigvalsh((F + F.conj().T) / 2 - np.eye(n)).min())
print(f"G5  Fiedler identity: worst rel err {worst:.2e}; min eig of (Gamma o Gamma^-T - I) = {mineig:.2e}")

# ---------------- G4: common perpendicular, n = 2 ----------------
errs = []
for _ in range(200):
    b = np.ones(2, complex)
    c = cn(2)
    h = abs(c @ b)
    bperp = np.array([1, -1], complex)

    def m_point(s):
        return np.exp(s) * np.outer(c.conj(), c) / h + np.exp(-s) * np.outer(bperp, bperp.conj())

    X = cn(2, 2)
    G = X.conj().T @ X + 0.05 * np.eye(2)
    lhs = np.sqrt(np.real(b.conj() @ G @ b) * np.real(c @ np.linalg.inv(G) @ c.conj())) / h
    r = minimize_scalar(lambda s: hdist_cosh(G, m_point(s)), bounds=(-30, 30), method="bounded",
                        options=dict(xatol=1e-12))
    errs.append(abs(lhs - r.fun) / lhs)
print(f"G4a sqrt(b*Gb cG^-1c*)/|cb| = cosh dist(G, m): worst rel err {max(errs):.2e} (200 random G)")

errs = []
for _ in range(200):
    lams, R = cn(2), cn(2)
    A, B, C = kn.realization(lams, R)
    A, B, C, _ = kn.newton_balance(A, B, C)
    lam, G = kn.gamma_of(A, B)
    # reorder to match lams
    if abs(lam[0] - lams[0]) > abs(lam[0] - lams[1]):
        G = G[::-1, ::-1]
    theta = np.angle(R[0] * np.conj(R[1]))
    tau, beta = kn.n2_tau(abs(lams[0] - lams[1]) ** 2, abs(R[0]), abs(R[1]), theta)
    dl = np.arccosh(1 / np.sqrt(1 - abs(G[0, 1]) ** 2 / np.real(G[0, 0] * G[1, 1])))
    b = np.ones(2); c = R
    dm = np.arccosh(np.sqrt(np.real(b @ G @ b) * np.real(c @ np.linalg.inv(G) @ c.conj())) / abs(c.sum()))
    errs.append(max(abs(dl - tau), abs(dm - (beta - tau))))
print(f"G4b balanced point: |dist(l) - tau|, |dist(m) - (beta - tau)| worst {max(errs):.2e} (200 random H)")
