"""G16: det(T*T | i sym(n)) / (prod|R| |V(lam)|^2) at balanced points and at random points of the symmetric slice."""
import sys, numpy as np
from scipy.linalg import expm
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
from op2_entropy import symmetric_balanced, polish, bases, gram, skew
rng = np.random.default_rng(8); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
def V2(l):
    n = len(l); return np.prod([abs(l[i] - l[j]) ** 2 for i in range(n) for j in range(i + 1, n)])
for n in range(2, 7):
    bal, rand, obal = [], [], []
    for _ in range(12):
        lams, R = cn(n) * rng.choice([0.3, 1, 3]), cn(n)
        v = polish(symmetric_balanced(lams, R, rng)[0], n)
        o, s = bases(n)
        bal.append(np.linalg.det(gram(s, v)) / (np.prod(abs(R)) * V2(lams)))
        # random (non-balanced) point of the symmetric slice
        psi = np.sqrt(R.astype(complex)); A = skew(rng.normal(size=n * (n - 1) // 2) * 0.7, n)
        w = kn.act(expm(0.5j * A), np.diag(lams).astype(complex), psi.reshape(n, 1), psi.reshape(1, n))
        rand.append(np.linalg.det(gram(s, w)) / (np.prod(abs(R)) * V2(lams)))
    bal, rand = np.array(bal), np.array(rand)
    print(f"n={n}: balanced ratio in [{bal.min():.10g}, {bal.max():.10g}] (log2 {np.log2(bal.mean()):.6f});  "
          f"non-balanced slice ratio in [{rand.min():.4g}, {rand.max():.4g}]")
