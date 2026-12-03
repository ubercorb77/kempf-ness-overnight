"""G32: critical count of f(E) = sum a_ij E_ij^2 + b_ij E_ij on the Cayley chart of SO(n,C) with GENERIC integer a, b
(or rank-one a = u v^T, b = p q^T with mode 'rank1'), via msolve mod one prime. Usage: op1_generic.py n seed [rank1]"""
import sys, subprocess, re, random
import sympy as sp
n, seed = int(sys.argv[1]), int(sys.argv[2]); mode = sys.argv[3] if len(sys.argv) > 3 else "generic"
random.seed(seed); r = lambda: random.choice([i for i in range(-30, 31) if i])
if mode == "rank1":
    u, v, p_, q = ([r() for _ in range(n)] for _ in range(4)); a = [[u[i] * v[j] for j in range(n)] for i in range(n)]; b = [[p_[i] * q[j] for j in range(n)] for i in range(n)]
elif mode in ("qrank1", "lrank1"):
    u, v, p_, q = ([r() for _ in range(n)] for _ in range(4))
    a = [[u[i] * v[j] if mode == "qrank1" else r() for j in range(n)] for i in range(n)]
    b = [[p_[i] * q[j] if mode == "lrank1" else r() for j in range(n)] for i in range(n)]
elif mode == "qonly":   # rank-one quadratic, NO linear term ... sanity
    u, v = ([r() for _ in range(n)] for _ in range(2)); a = [[u[i] * v[j] for j in range(n)] for i in range(n)]; b = [[r() for j in range(n)] for i in range(n)]
else:
    a = [[r() for _ in range(n)] for _ in range(n)]; b = [[r() for _ in range(n)] for _ in range(n)]
m = n * (n - 1) // 2; xs = sp.symbols(f"x1:{m + 1}"); X = sp.zeros(n, n); k = 0
for i in range(n):
    for j in range(i + 1, n): X[i, j] = xs[k]; X[j, i] = -xs[k]; k += 1
I = sp.eye(n); den = sp.expand((I - X).det()); P = ((I + X) * (I - X).adjugate()).applyfunc(sp.expand)
N = sp.expand(sum(a[i][j] * P[i, j] ** 2 for i in range(n) for j in range(n)) + den * sum(b[i][j] * P[i, j] for i in range(n) for j in range(n)))
eqs = [sp.expand(den * sp.diff(N, x) - 2 * N * sp.diff(den, x)) for x in xs]
t = sp.Symbol("t"); gens = (t,) + xs
lines = [str(e).replace("**", "^") for e in eqs] + [str(sp.expand(t * den - 1)).replace("**", "^")]
pr = 1048589
fn = f"results/msolve_generic_{mode}_n{n}_s{seed}.ms"
open(fn, "w").write(",".join(map(str, gens)) + f"\n{pr}\n" + ",\n".join(lines) + "\n")
subprocess.run(["msolve", "-t", "8", "-f", fn, "-o", fn + ".out"], check=True, capture_output=True)
txt = open(fn + ".out").read().replace("\n", "")
nums = [s for s in re.findall(r"\[([0-9, \-]+)\]", txt) if s.count(",") >= 3]
print(f"n={n} mode={mode} seed={seed}: eliminant degree {len(max(nums, key=lambda s: s.count(','))).__class__ and max(s.count(',') for s in nums)}", flush=True)
