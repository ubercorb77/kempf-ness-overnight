"""Test G1/G2/G3: closed-form balanced point for n = 2 SISO.

Closed form (derived on paper, NOTEBOOK 03:05):
  gauge b = (1,1), c = (R1,R2);  P = |R1|+|R2|,  Q = 2 sqrt(|R1||R2|) |sin(theta/2)|,  theta = arg(R1 conj R2)
  tau in [0, beta] solves  |Delta|^2 sinh(tau) + P tanh(tau) = Q,  tanh(beta) = Q/P
  Gamma = [[|R1| cosh tau, gam], [conj gam, |R2| cosh tau]],  |gam| = sqrt(|R1||R2|) sinh tau,
          arg gam = arg(-conj(1 - e^{i theta}))
  Kmin = |l1|^2 + |l2|^2 + |Delta|^2 sinh^2 tau + 2 |R1+R2| cosh(beta - tau)

Checks per random H:
  (a) build (A,B,C) = (S Lam S^-1, S b, c S^-1), S = Gamma^{1/2}; mu(A,B,C) = 0 at 50 digits (mpmath)
  (b) Markov parameters C A^k B equal sum R lam^k (k = 0..5)
  (c) K(A,B,C) equals the Kmin formula
  (d) independent float64 minimization of K over the gauge orbit of a randomly-gauged start
"""
import sys

import mpmath as mp
import numpy as np
from scipy.optimize import minimize

mp.mp.dps = 50
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)


def closed_form(l1, l2, R1, R2):
    D = abs(l1 - l2) ** 2
    r1, r2 = abs(R1), abs(R2)
    theta = mp.arg(R1 * mp.conj(R2))
    P = r1 + r2
    Q = 2 * mp.sqrt(r1 * r2) * abs(mp.sin(theta / 2))
    h = abs(R1 + R2)
    beta = mp.atanh(Q / P)
    f = lambda t: D * mp.sinh(t) + P * mp.tanh(t) - Q
    tau = mp.mpf(0) if Q == 0 else mp.findroot(f, (mp.mpf(0), beta), solver="anderson")
    phase = -mp.conj(1 - mp.e ** (1j * theta))
    phase = phase / abs(phase) if abs(phase) > 0 else mp.mpf(1)
    gam = mp.sqrt(r1 * r2) * mp.sinh(tau) * phase
    G = mp.matrix([[r1 * mp.cosh(tau), gam], [mp.conj(gam), r2 * mp.cosh(tau)]])
    Kmin = abs(l1) ** 2 + abs(l2) ** 2 + D * mp.sinh(tau) ** 2 + 2 * h * mp.cosh(beta - tau)
    return G, Kmin, tau, beta


def herm_sqrt(G):
    E, V = mp.eighe(G)
    return V * mp.diag([mp.sqrt(e) for e in E]) * V.H


def K_of(A, B, C):
    fro = lambda M: sum(abs(M[i, j]) ** 2 for i in range(M.rows) for j in range(M.cols))
    return fro(A) + fro(B) + fro(C)


def numeric_min(A, B, C, starts=4):
    """Minimize K(P.(A,B,C)) over P = expm(Hermitian X) in float64, from several starts."""
    A, B, C = (np.array(M.tolist(), dtype=complex) for M in (A, B, C))

    def K(x):
        X = np.array([[x[0], x[2] + 1j * x[3]], [x[2] - 1j * x[3], x[1]]])
        w, V = np.linalg.eigh(X)
        Pm, Pi = V @ np.diag(np.exp(w)) @ V.conj().T, V @ np.diag(np.exp(-w)) @ V.conj().T
        return (np.linalg.norm(Pm @ A @ Pi) ** 2 + np.linalg.norm(Pm @ B) ** 2 + np.linalg.norm(C @ Pi) ** 2)

    best = np.inf
    for _ in range(starts):
        r = minimize(K, rng.normal(size=4), method="BFGS", options=dict(gtol=1e-12, maxiter=5000))
        best = min(best, r.fun)
    return best


def one(trial):
    c = lambda: mp.mpc(*rng.normal(size=2))
    l1, l2, R1, R2 = c(), c(), c(), c()
    if trial % 4 == 1:  # nearly-normal regime: residues almost in phase
        R2 = R2 / abs(R2) * abs(R1) * mp.e ** (1j * mp.arg(R1) + 1j * 0.01) * (0.5 + rng.random())
    if trial % 4 == 2:  # close poles
        l2 = l1 + mp.mpc(*rng.normal(size=2)) * 0.05
    if trial % 4 == 3:  # far poles
        l2 = l1 + mp.mpc(*rng.normal(size=2)) * 10
    G, Kmin, tau, beta = closed_form(l1, l2, R1, R2)
    S = herm_sqrt(G)
    Si = S ** -1
    A = S * mp.diag([l1, l2]) * Si
    B = S * mp.matrix([[1], [1]])
    C = mp.matrix([[R1, R2]]) * Si
    mu = A * A.H - A.H * A + B * B.H - C.H * C
    mu_err = mp.mnorm(mu, 1)
    mk_err = max(abs((C * A ** k * B)[0, 0] - (R1 * l1 ** k + R2 * l2 ** k)) for k in range(6))
    K_err = abs(K_of(A, B, C) - Kmin)
    # random gauge of the balanced point, then numerical minimization
    M = mp.matrix(np.eye(2) + 0.7 * rng.normal(size=(2, 2)) + 0.7j * rng.normal(size=(2, 2)))
    Mi = M ** -1
    Kn = numeric_min(M * A * Mi, M * B, C * Mi)
    return float(mu_err), float(mk_err), float(K_err), float((Kn - Kmin) / Kmin), float(tau), float(beta)


if __name__ == "__main__":
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    rows = np.array([one(i) for i in range(N)])
    print(f"N={N}")
    print(f"max |mu| (50-digit)          : {rows[:,0].max():.3e}")
    print(f"max Markov-parameter error   : {rows[:,1].max():.3e}")
    print(f"max |K - Kmin formula|       : {rows[:,2].max():.3e}")
    print(f"(K_numeric - Kmin)/Kmin  min : {rows[:,3].min():.3e}   max: {rows[:,3].max():.3e}")
    print(f"tau range [{rows[:,4].min():.3g}, {rows[:,4].max():.3g}],  tau/beta range "
          f"[{(rows[:,4]/np.maximum(rows[:,5],1e-300)).min():.3g}, {(rows[:,4]/np.maximum(rows[:,5],1e-300)).max():.3g}]")
