import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
from op2_entropy import symmetric_balanced, polish
rng = np.random.default_rng(31); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
for n in range(2, 7):
    worst, ranks = 0, set()
    for _ in range(6):
        v = polish(symmetric_balanced(cn(n), cn(n), rng)[0], n)
        A, B = v[0], v[1][:, 0]
        X, Y, u, w = A.real, A.imag, B.real, B.imag
        Cm = X @ Y - Y @ X
        worst = max(worst, np.linalg.norm(Cm - (np.outer(w, u) - np.outer(u, w))) / np.linalg.norm(Cm))
        sv = np.linalg.svd(Cm, compute_uv=False); ranks.add(int(np.sum(sv > 1e-9 * sv[0])))
    print(f"n={n}: |[X,Y] - (v u^T - u v^T)| / |[X,Y]| <= {worst:.1e}; rank of [X,Y] in {sorted(ranks)}")
