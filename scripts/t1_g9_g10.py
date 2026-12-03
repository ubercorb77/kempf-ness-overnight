"""G9: J = Gamma* diag(R)^-1 is coninvolutory.  G10: Gamma* = diag(sqrt conj R) expm(iA) diag(sqrt R), A real skew,
and minimizing the reduced energy over so(n) reproduces Kmin."""
import sys, numpy as np
from scipy.linalg import expm, logm
from scipy.optimize import minimize
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
rng = np.random.default_rng(21); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)

def skew(x, n):
    A = np.zeros((n, n)); A[np.triu_indices(n, 1)] = x; return A - A.T

def reduced_K(x, lams, psi):
    n = len(lams); E = expm(1j * skew(x, n))
    V = np.real(lams.conj() @ (E * E - np.eye(n)) @ lams)
    return np.sum(abs(lams) ** 2) + V + 2 * np.real(psi.conj() @ E @ psi)

e9, e10a, e10b = 0, 0, 0
for n in range(2, 9):
    for spread in (3, 1, 0.3):
        for _ in range(6):
            lams, R = spread * cn(n), cn(n)
            A, B, C = kn.realization(lams, R)
            A, B, C, _ = kn.newton_balance(A, B, C)
            lam, G = kn.gamma_of(A, B)
            order = [int(np.argmin(abs(lam - l))) for l in lams]; G = G[np.ix_(order, order)]
            J = G @ np.diag(1 / R)
            e9 = max(e9, np.linalg.norm(J @ J.conj() - np.eye(n)))
            psi = np.sqrt(R.astype(complex))
            G0 = np.diag(1 / psi.conj()) @ G @ np.diag(1 / psi)
            L = logm(G0)  # should be i * real antisymmetric
            e10a = max(e10a, np.linalg.norm(np.real(L)) + np.linalg.norm(np.imag(L) + np.imag(L).T)) / max(1, np.linalg.norm(L))
            Kmin = kn.K(A, B, C)
            m = n * (n - 1) // 2
            best = min((minimize(reduced_K, rng.normal(size=m) * 0.1, args=(lams, psi), method="BFGS",
                                 options=dict(gtol=1e-11)) for _ in range(2)), key=lambda r: r.fun)
            e10b = max(e10b, abs(best.fun - Kmin) / Kmin)
print(f"G9  max |J conj(J) - I|                       : {e9:.2e}")
print(f"G10a max |Re log G0| + |skew-violation of Im| : {e10a:.2e}")
print(f"G10b max |reduced min - Newton Kmin| / Kmin   : {e10b:.2e}")
