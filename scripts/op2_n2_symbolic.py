"""Exact det_C(T*T | gl(2,C)) = det_R(T*T | u(2)) at the n = 2 balanced point, via the reduced Hermitian form

  Q(eta) = tr(E^-1 M(eta)* E M(eta)) + psi* eta* E eta psi + psi^T eta conj(E) eta* conj(psi),
  E = exp(iA) = [[C, i S], [-i S, C]],  M(eta)_{mu nu} = eta_{mu nu} (lam_nu - lam_mu).

Gauge choices: global phase of psi removed (psi1 = p > 0, psi2 = q e^{i chi}); C^2 - S^2 = 1.
Prints the factored determinant, then checks it numerically against the T*T Gram at polished balanced points.
"""
import sys

import numpy as np
import sympy as sp

sys.path.insert(0, __file__.rsplit("/", 1)[0])

p, q, C, S, d = sp.symbols("p q C S d", positive=True)  # d = |lam1 - lam2|, WLOG lam2 - lam1 = d (rotation of lam plane)
w = sp.symbols("w")  # w = e^{i chi}, conj(w) = 1/w
e = sp.symbols("e0:4")          # eta entries
eb = sp.symbols("eb0:4")        # their conjugates (independent symbols)
eta = sp.Matrix([[e[0], e[1]], [e[2], e[3]]])
etab = sp.Matrix([[eb[0], eb[1]], [eb[2], eb[3]]])
etaH = etab.T

psi = sp.Matrix([p, q * w])
psib = sp.Matrix([p, q / w])
E = sp.Matrix([[C, sp.I * S], [-sp.I * S, C]])
Eb = sp.Matrix([[C, -sp.I * S], [sp.I * S, C]])
Einv = Eb  # E^-1 = conj(E) for E = exp(iA), A real skew (check below)
assert sp.simplify((E * Einv - sp.eye(2)).subs(C, sp.sqrt(1 + S**2))) == sp.zeros(2)

lam = [0, d]
Mm = sp.Matrix(2, 2, lambda i, j: eta[i, j] * (lam[j] - lam[i]))
Mb = sp.Matrix(2, 2, lambda i, j: etab[i, j] * (lam[j] - lam[i]))  # conj(M), lam real here
Q = (Einv * Mb.T * E * Mm).trace() + (psib.T * etaH * E * eta * psi)[0, 0] + (psi.T * eta * Eb * etaH * psib)[0, 0]
Q = sp.expand(Q)
H = sp.Matrix(4, 4, lambda j, k: sp.diff(Q, eb[j], e[k]))
raw = sp.expand(H.det(method="berkowitz") * w**4)
red = sp.rem(sp.Poly(raw, C), sp.Poly(C**2 - 1 - S**2, C)).as_expr()
det = sp.factor(sp.expand(red / w**4))
print("det_C Q =", det)

if __name__ == "__main__" and len(sys.argv) > 1:
    import kn
    from op2_entropy import symmetric_balanced, polish, bases, gram
    f = sp.lambdify((p, q, w, C, S, d), det, "numpy")
    rng = np.random.default_rng(5); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
    worst = 0
    for _ in range(20):
        lams, R = cn(2) * rng.choice([0.3, 1, 3]), cn(2)
        v = polish(symmetric_balanced(lams, R, rng)[0], 2)
        o, s_ = bases(2)
        det_num = np.linalg.det(gram(o + s_, v))
        D = abs(lams[0] - lams[1]) ** 2; r1, r2 = abs(R)
        tau, beta = kn.n2_tau(D, r1, r2, np.angle(R[0] * np.conj(R[1])))
        ps = np.sqrt(R.astype(complex)); ph = np.angle(ps[1] / ps[0])
        vals = [np.real(f(abs(ps[0]), abs(ps[1]), np.exp(1j * ph), np.cosh(sg * tau), sg * np.sinh(tau), np.sqrt(D))) for sg in (1, -1)]
        worst = max(worst, min(abs(vv - det_num) / det_num for vv in vals))
    print(f"symbolic det vs numeric det(T*T|u(2)) at 20 balanced points: worst rel err {worst:.2e}")
