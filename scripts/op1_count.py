"""Count complex critical points of the reduced energy (Cayley coords) by Newton from random complex starts."""
import sys, re, numpy as np, sympy as sp
src = open(__file__.rsplit("/", 1)[0] + "/op1_galois.py").read().split("primes = [")[0]
sys.argv = ["x", sys.argv[1], sys.argv[2]]
exec(src)
J = sp.Matrix(eqs).jacobian(ks)
F = sp.lambdify(ks, eqs, "numpy"); JF = sp.lambdify(ks, J, "numpy"); D = sp.lambdify(ks, den, "numpy")
rng = np.random.default_rng(0)
sols = []
for trial in range(int(sys.argv[3]) if len(sys.argv) > 3 else 3000):
    z = (rng.normal(size=m) + 1j * rng.normal(size=m)) * rng.choice([0.3, 1, 3])
    for it in range(80):
        f = np.array(F(*z), complex)
        if np.linalg.norm(f) < 1e-11 * (1 + np.linalg.norm(z) ** 8): break
        try: z = z - np.linalg.solve(np.array(JF(*z), complex), f)
        except np.linalg.LinAlgError: break
    f = np.array(F(*z), complex)
    if np.linalg.norm(f) < 1e-9 * (1 + np.linalg.norm(z) ** 8) and abs(D(*z)) > 1e-6 and np.linalg.norm(z) < 1e6:
        if not any(np.linalg.norm(z - s) < 1e-6 * (1 + np.linalg.norm(s)) for s in sols): sols.append(z)
real = [s for s in sols if np.linalg.norm(s.imag) < 1e-8]
print(f"n={n}: distinct complex critical points found {len(sols)}; real ones {len(real)}: {[np.round(s.real, 6) for s in real]}")
