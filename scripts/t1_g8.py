import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
rng = np.random.default_rng(5); cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
worst = 0; rows = []
for n in range(2, 9):
    for spread in (10, 1, 0.1, 0.01):
        for _ in range(8):
            lams, R = spread * cn(n), cn(n)
            A, B, C = kn.realization(lams, R)
            A, B, C, _ = kn.newton_balance(A, B, C)
            lam, G = kn.gamma_of(A, B)
            r = np.real(np.linalg.det(G)) / np.prod(np.abs(R))
            worst = max(worst, abs(r - 1)); rows.append(r)
print(f"SISO n=2..8: det Gamma*/prod|R| in [{min(rows):.12f}, {max(rows):.12f}], worst |ratio-1| = {worst:.2e}")
