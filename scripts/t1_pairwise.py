"""G6: compare the exact balanced normalized shear for n = 3..6 to the pairwise n = 2 prediction."""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import kn

rng = np.random.default_rng(11)
cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)

def exact_g(lams, R):
    A, B, C = kn.realization(lams, R)
    A, B, C, _ = kn.newton_balance(A, B, C)
    lam, G = kn.gamma_of(A, B)
    # match eigenvalue order to lams
    order = [int(np.argmin(abs(lam - l))) for l in lams]
    G = G[np.ix_(order, order)]
    return kn.normalized(G)

print("n  spread  median|g|  median rel err(pairwise)  max rel err")
for n in (3, 4, 6):
    for spread in (10.0, 3.0, 1.0, 0.3):
        errs, gs = [], []
        for _ in range(30):
            lams = spread * cn(n)
            R = cn(n)
            Ge = exact_g(lams, R)
            Gp = kn.pairwise_g(lams, R)
            iu = np.triu_indices(n, 1)
            errs.append(np.linalg.norm(Ge[iu] - Gp[iu]) / np.linalg.norm(Ge[iu]))
            gs.append(np.median(abs(Ge[iu])))
        print(f"{n}  {spread:5.1f}   {np.median(gs):.3f}      {np.median(errs):.3e}              {np.max(errs):.3e}")
