"""G17 via msolve: write the n-th critical system (saturated by t*den - 1) with rational coefficients, solve mod primes,
read the eliminating polynomial, factor it mod p (cycle types => Galois group information)."""
import sys, subprocess, re, collections
import sympy as sp
n = int(sys.argv[1]); seed = int(sys.argv[2]); nprimes = int(sys.argv[3])
src = open(__file__.rsplit("/", 1)[0] + "/op1_galois.py").read().split("primes = [")[0]
sys.argv = ["x", str(n), str(seed)]
exec(src)  # defines ks, eqs, den (rational coefficients)
t = sp.Symbol("t")
polys = [sp.Poly(sp.expand(e), *ks) for e in eqs] + [sp.Poly(sp.expand(t * den - 1), t, *ks)]
gens = (t,) + tuple(ks)
def to_int_line(e):
    P = sp.Poly(sp.expand(e), *gens)
    den_l = sp.ilcm(*[sp.fraction(c)[1] for c in P.coeffs()])
    return str(sp.expand(e * den_l)).replace("**", "^")
lines = [to_int_line(p.as_expr()) for p in polys]
def run(char, extra=()):
    fn = f"/tmp/msolve_in_{n}_{seed}.ms" if False else f"results/msolve_n{n}.ms"
    open(fn, "w").write(",".join(str(g) for g in gens) + "\n" + str(char) + "\n" + ",\n".join(lines) + "\n")
    out = subprocess.run(["msolve", "-t", "8", "-f", fn, "-o", fn + f".out{char}", *extra], capture_output=True, text=True, timeout=36000)
    return open(fn + f".out{char}").read()
import itertools
primes = list(itertools.islice((p for p in sp.primerange(1 << 20, 1 << 30) if p % 4 == 1), nprimes))
pats = collections.Counter(); degs = set()
for p in primes[int(__import__("os").environ.get("SKIP", "0")):int(__import__("os").environ.get("NPRIMES", "30"))]:
    txt = run(p)
    # parametrization: [dim, [char, nvars, deg, vars, linear form, [ [elim poly coeffs], ... ]]]
    nums = re.findall(r"\[([0-9, \-]+)\]", txt.replace("\n", ""))
    coeff_lists = [list(map(int, s.split(","))) for s in nums if s.count(",") >= 3]
    elim = max(coeff_lists, key=len)   # eliminating polynomial = longest coefficient list (low -> high degree)
    x = sp.Symbol("x"); f = sp.Poly(list(reversed(elim)), x, modulus=p)
    facs = f.factor_list()[1]
    pat = tuple(sorted((g.degree() for g, m in facs for _ in range(m)), reverse=True))
    degs.add(f.degree()); pats[pat] += 1
    print(f"p={p}: eliminant degree {f.degree()}, factor degrees {pat}", flush=True)
print("degrees seen:", degs); print("patterns:", dict(pats))
