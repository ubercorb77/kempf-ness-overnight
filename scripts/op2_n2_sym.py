import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
from op2_entropy import symmetric_balanced, polish, bases, gram
rng = np.random.default_rng(2); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
rows = []
for _ in range(40):
    lams, R = cn(2) * rng.choice([0.3, 1, 3]), cn(2)
    v = polish(symmetric_balanced(lams, R, rng)[0], 2)
    o, s = bases(2); Go, Gs = gram(o, v), gram(s, v)
    D = abs(lams[0] - lams[1]) ** 2; r1, r2 = abs(R); h = abs(R.sum())
    tau, beta = kn.n2_tau(D, r1, r2, np.angle(R[0] * np.conj(R[1])))
    Om = D * np.cosh(2 * tau) + h * np.cosh(beta - tau)
    rows.append([np.linalg.det(Gs), Om, D, r1, r2, h, tau, beta, np.trace(Gs)])
rows = np.array(rows)
dS, Om, D, r1, r2, h, tau, beta, trS = rows.T
cands = {
  "det/(r1 r2 Om)": dS / (r1 * r2 * Om),
  "det/(r1 r2 (D + h cosh(b-t)))": dS / (r1 * r2 * (D + h * np.cosh(beta - tau))),
  "det/(r1 r2 (D cosh2t + h cosh(b-t)) cosh^2 t)": dS / (r1 * r2 * Om * np.cosh(tau) ** 2),
  "det/(r1 r2 (D + r1 + r2))": dS / (r1 * r2 * (D + r1 + r2)),
  "det/(r1 r2 h cosh(b-t))": dS / (r1 * r2 * h * np.cosh(beta - tau)),
  "det/(r1 r2 (D cosh2t + h cosh(b-t)))*... check trace: (tr - Om)/(r1+r2)": (trS - Om) / (r1 + r2),
}
for k, v in cands.items():
    print(f"{k:55s} min {v.min():.6f} max {v.max():.6f}")
