"""G15 at n = 2: closed forms for the o(2) block and the i sym(2) block of T*T at the balanced point."""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import kn
from op2_entropy import symmetric_balanced, polish, bases, gram

rng = np.random.default_rng(1); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
print(" tau    beta    D      r1     r2    |mu|      o-block   f''(tau)  ratio    sym-block eigenvalues")
for _ in range(8):
    lams, R = cn(2) * rng.choice([0.5, 1, 2]), cn(2)
    v, A, psi = symmetric_balanced(lams, R, rng)
    v = polish(v, 2)
    o, s = bases(2)
    Go, Gs = gram(o, v), gram(s, v)
    D = abs(lams[0] - lams[1]) ** 2; r1, r2 = abs(R)
    theta = np.angle(R[0] * np.conj(R[1])); tau, beta = kn.n2_tau(D, r1, r2, theta); h = abs(R.sum())
    fpp = 2 * D * np.cosh(2 * tau) + 2 * h * np.cosh(beta - tau)
    print(f"{tau:6.3f} {beta:6.3f} {D:6.3f} {r1:6.3f} {r2:6.3f} {np.linalg.norm(kn.mu(*v)):.1e}  {Go[0,0]:9.5f} {fpp:9.5f} {Go[0,0]/fpp:8.5f}   "
          + " ".join(f"{e:8.5f}" for e in np.linalg.eigvalsh(Gs)))
