"""G24: closed-form quotient metric h at n = 2 (pole/residue coordinates), via the symmetric balanced realization."""
import sys, numpy as np, sympy as sp
sys.path.insert(0, __file__.rsplit("/", 1)[0])
l1, l2, p1, p2 = sp.symbols("l1 l2 p1 p2")                  # holomorphic data: poles and psi = sqrt(R)
L1, L2, P1, P2 = sp.symbols("L1 L2 P1 P2")                  # their conjugates (independent symbols)
c, s = sp.symbols("c s", real=True)                          # cosh a, sinh a
E = sp.Matrix([[c, sp.I * s], [-sp.I * s, c]])               # exp(iA), A = a [[0,1],[-1,0]]
# S = exp(iA/2): Hermitian with S^2 = E; use half-angle: ch = cosh(a/2), sh = sinh(a/2)
ch, sh = sp.symbols("ch sh", real=True)
S = sp.Matrix([[ch, sp.I * sh], [-sp.I * sh, ch]]); Si = sp.Matrix([[ch, -sp.I * sh], [sp.I * sh, ch]])
Sc = sp.Matrix([[ch, -sp.I * sh], [sp.I * sh, ch]]); Sic = S        # conjugates of S, S^-1
Lam, Lamc = sp.diag(l1, l2), sp.diag(L1, L2)
psi, psic = sp.Matrix([p1, p2]), sp.Matrix([P1, P2])
A, B, C = S * Lam * Si, S * psi, psi.T * Si
Ac, Bc, Cc = Sc * Lamc * Sic, Sc * psic, psic.T * Sic
def vec(a, b, cc): return list(a) + list(b) + list(cc)
basis = []
for i in range(2):
    for j in range(2):
        Eij = sp.zeros(2, 2); Eij[i, j] = 1; basis.append(Eij)
Tcols = [vec(X * A - A * X, X * B, -C * X) for X in basis]
Tconj = [vec(X * Ac - Ac * X, X * Bc, -Cc * X) for X in basis]   # entrywise conjugates (X real basis)
# holomorphic lifts in coordinates (l1, l2, R1, R2): d psi_j / d R_j = 1/(2 psi_j)
lifts, liftsc = [], []
for j in range(4):
    dl = sp.zeros(2, 2); dp = sp.zeros(2, 1); dlc = sp.zeros(2, 2); dpc = sp.zeros(2, 1)
    if j < 2: dl[j, j] = 1; dlc[j, j] = 1
    else: dp[j - 2] = 1 / (2 * psi[j - 2]); dpc[j - 2] = 1 / (2 * psic[j - 2])
    lifts.append(vec(S * dl * Si, S * dp, dp.T * Si)); liftsc.append(vec(Sc * dlc * Sic, Sc * dpc, dpc.T * Sic))
ip = lambda uc, v: sum(a * b for a, b in zip(uc, v))         # <u, v> = sum conj(u) v
TT = sp.Matrix(4, 4, lambda a, b: ip(Tconj[a], Tcols[b]))
TV = sp.Matrix(4, 4, lambda a, j: ip(Tconj[a], lifts[j]))
VV = sp.Matrix(4, 4, lambda i, j: ip(liftsc[i], lifts[j]))
VT = sp.Matrix(4, 4, lambda i, a: ip(liftsc[i], Tcols[a]))
rel = {ch**2: 1 + sh**2}
simp = lambda e: sp.expand(e).subs(rel)
TT = TT.applyfunc(simp)
detTT = sp.factor(simp(TT.det(method="berkowitz")))
print("det T*T =", detTT, flush=True)
h = VV - VT * TT.adjugate() * TV / detTT
f = sp.lambdify((l1, l2, p1, p2, L1, L2, P1, P2, ch, sh), h, "numpy")
import kn
from op2_entropy import symmetric_balanced, polish
from op3_n2 import F_parts
rng = np.random.default_rng(4); worst = 0
for _ in range(10):
    lam = rng.normal(size=2) + 1j * rng.normal(size=2); R = rng.normal(size=2) + 1j * rng.normal(size=2)
    psi_ = np.sqrt(R.astype(complex))
    tau, beta = kn.n2_tau(abs(lam[0] - lam[1]) ** 2, abs(R[0]), abs(R[1]), np.angle(R[0] * np.conj(R[1])))
    best = None
    for sg in (1, -1):
        H = np.array(f(*lam, *psi_, *lam.conj(), *psi_.conj(), np.cosh(sg * tau / 2), np.sinh(sg * tau / 2)), complex)
        # numeric reference: horizontal lifts at the generic balanced gauge (op3_n2), same coordinates
        ref = np.exp(F_parts(np.concatenate([lam, R]))[0])
        d = abs(np.real(np.linalg.det(H)) - ref) / ref
        best = d if best is None else min(best, d)
    worst = max(worst, best)
print(f"symbolic det h vs numeric det h at 10 balanced points: worst rel err {worst:.2e}")
