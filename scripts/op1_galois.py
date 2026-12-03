"""G17: algebraic degree and Galois group of the balanced point (reduced so(n) problem), via Groebner bases mod p.

Reduced energy (G10): f(K) = lam*(E o E - I) lam + 2 psi* E psi, E = exp(iK) for K real skew.
Cayley coordinates: E = (I + X)(I - X)^-1, X = i K  (same set: Hermitian, complex orthogonal, positive definite).
f = N(k) / det(I - X)^2,  critical points: grad f = 0, saturated by det(I - X).
N has rational coefficients when the data enter with their true conjugates (f is real on real k).

Usage: op1_galois.py n seed nprimes
"""
import sys
import time

import sympy as sp

n = int(sys.argv[1]) if len(sys.argv) > 1 else 2
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
nprimes = int(sys.argv[3]) if len(sys.argv) > 3 else 30

import random
random.seed(seed)
gi = lambda: sp.Integer(random.randint(-9, 9)) + sp.I * sp.Integer(random.randint(-9, 9))
lam = [gi() for _ in range(n)]
psi = [gi() for _ in range(n)]
while any(p == 0 for p in psi) or len(set(lam)) < n:
    lam = [gi() for _ in range(n)]; psi = [gi() for _ in range(n)]

m = n * (n - 1) // 2
ks = sp.symbols(f"k1:{m + 1}")
K = sp.zeros(n, n)
idx = 0
for i in range(n):
    for j in range(i + 1, n):
        K[i, j] = ks[idx]; K[j, i] = -ks[idx]; idx += 1
X = sp.I * K
Id = sp.eye(n)
den = sp.expand((Id - X).det())
P = (Id + X) * (Id - X).adjugate()
lamc = sp.Matrix([sp.conjugate(l) for l in lam]).T
psic = sp.Matrix([sp.conjugate(p) for p in psi]).T
lamv, psiv = sp.Matrix(lam), sp.Matrix(psi)
PP = P.applyfunc(lambda x: x)  # Hadamard square below
PoP = sp.Matrix(n, n, lambda i, j: P[i, j] ** 2)
N = (lamc * PoP * lamv)[0, 0] - den**2 * sum(sp.Abs(l) ** 2 for l in lam) + 2 * den * (psic * P * psiv)[0, 0]
N = sp.expand(N)
assert sp.simplify(sp.im(N.subs({k: 0 for k in ks}))) == 0
N = sp.nsimplify(sp.expand(sp.re(sp.expand(N, complex=True)).subs({sp.re(k): k for k in ks}).subs({sp.im(k): 0 for k in ks})))
# critical points of N / den^2 :  den * dN - 2 N d(den) = 0
eqs = [sp.expand(den * sp.diff(N, k) - 2 * N * sp.diff(den, k)) for k in ks]
t = sp.Symbol("t")
gens = (t,) + tuple(ks)
print(f"n={n} seed={seed} lam={lam} psi={psi}; deg N = {sp.Poly(N, *ks).total_degree()}, eq degrees "
      f"{[sp.Poly(e, *ks).total_degree() for e in eqs]}", flush=True)

primes = [p for p in sp.primerange(10007, 10**6) if p % 4 == 1][: nprimes]
patterns = {}
deg = None
for p in primes:
    t0 = time.time()
    F = [sp.Poly(e, *gens, modulus=p) for e in eqs] + [sp.Poly(t * den - 1, *gens, modulus=p)]
    G = sp.groebner([f.as_expr() for f in F], *gens, order="lex", modulus=p)
    elim = [g for g in G.exprs if g.free_symbols <= {ks[-1]}]
    if not elim:
        print(f"p={p}: no univariate eliminant (positive-dimensional?)", flush=True); continue
    g = sp.Poly(elim[0], ks[-1], modulus=p)
    facs = g.factor_list()[1]
    pat = tuple(sorted((f.degree() for f, mult in facs for _ in range(mult)), reverse=True))
    deg = g.degree() if deg is None else deg
    patterns[pat] = patterns.get(pat, 0) + 1
    print(f"p={p}: eliminant degree {g.degree()}, factor degrees {pat}  ({time.time() - t0:.1f}s)", flush=True)
print("patterns:", patterns)
