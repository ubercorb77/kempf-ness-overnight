"""G17 via numerical monodromy: Galois group of the critical points of the reduced energy (Cayley coordinates).

Parameters pi = (lam, lam', psi, psi') with the conjugates lam', psi' treated as INDEPENDENT complex parameters
(the complexified family; real data lam' = conj(lam) is Zariski dense in it, so the generic Galois group is the
monodromy group of this family). Usage: op1_monodromy.py n nloops seed
"""
import sys
import time

import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
nloops = int(sys.argv[2]) if len(sys.argv) > 2 else 12
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 0)
m = n * (n - 1) // 2
ks = sp.symbols(f"k1:{m + 1}")
la, lb, pa, pb = (sp.symbols(f"{s}0:{n}") for s in ("la", "lb", "pa", "pb"))
params = la + lb + pa + pb
K = sp.zeros(n, n); idx = 0
for i in range(n):
    for j in range(i + 1, n):
        K[i, j] = ks[idx]; K[j, i] = -ks[idx]; idx += 1
X = sp.I * K; Id = sp.eye(n)
den = sp.expand((Id - X).det())
P = (Id + X) * (Id - X).adjugate()
PoP = sp.Matrix(n, n, lambda i, j: P[i, j] ** 2)
N = (sp.Matrix(lb).T * PoP * sp.Matrix(la))[0, 0] - den**2 * sum(a * b for a, b in zip(la, lb)) \
    + 2 * den * (sp.Matrix(pb).T * P * sp.Matrix(pa))[0, 0]
eqs_aff = [sp.expand(den * sp.diff(N, k) - 2 * N * sp.diff(den, k)) for k in ks]
y = sp.symbols(f"y0:{m + 1}")
degs = [sp.Poly(e, *ks).total_degree() for e in eqs_aff]
hom = [sp.expand(y[0] ** dg * e.subs({k: y[i + 1] / y[0] for i, k in enumerate(ks)})) for e, dg in zip(eqs_aff, degs)]
cplx = lambda k: rng.normal(size=k) + 1j * rng.normal(size=k)
apatch = cplx(m + 1)
asym = sp.symbols(f"a0:{m + 1}")
eqs = hom + [sum(ai * yi for ai, yi in zip(asym, y)) - 1]
ks = y   # unknowns are now the homogeneous coordinates
F0 = sp.lambdify((y, params, asym), eqs, "numpy")
Jk0 = sp.lambdify((y, params, asym), sp.Matrix(eqs).jacobian(y), "numpy")
Jp0 = sp.lambdify((y, params, asym), sp.Matrix(eqs).jacobian(params), "numpy")
F = lambda z, p: F0(z, p, apatch); Jk = lambda z, p: Jk0(z, p, apatch); Jp = lambda z, p: Jp0(z, p, apatch)
den_h = sp.lambdify((y,), sp.expand(y[0] ** 2 * den.subs({k: y[i + 1] / y[0] for i, k in enumerate(sp.symbols(f"k1:{m + 1}"))})), "numpy")
D = lambda z, p: den_h(z) / z[0] ** 2 if abs(z[0]) > 1e-12 else 0.0
m = m + 1


def newton(z, p, iters=60, tol=1e-12):
    for _ in range(iters):
        f = np.array(F(z, p), complex)
        if np.linalg.norm(f) < tol:
            return z, True
        try:
            z = z - np.linalg.solve(np.array(Jk(z, p), complex), f)
        except np.linalg.LinAlgError:
            return z, False
    f = np.array(F(z, p), complex)
    return z, np.linalg.norm(f) < 1e-9


def same(a, b):
    return np.linalg.norm(a - b) < 1e-6 * (1 + np.linalg.norm(b))


def solve_all(p, starts=20000):
    sols = []
    for _ in range(starts):
        z0 = cplx(m); z0 = z0 / (apatch @ z0); z, ok = newton(z0, p)
        if ok and abs(z[0]) > 1e-7 * np.linalg.norm(z) and abs(D(z, p)) > 1e-8 and not any(same(z, s) for s in sols):
            sols.append(z)
    return sols


def track(z, p0, p1):
    """Follow a solution along the straight segment p0 -> p1 (predictor-corrector, adaptive step)."""
    s, h = 0.0, 0.02
    dp = p1 - p0
    while s < 1:
        h = min(h, 1 - s)
        p = p0 + s * dp
        try:
            dz = -np.linalg.solve(np.array(Jk(z, p), complex), np.array(Jp(z, p), complex) @ dp)
        except np.linalg.LinAlgError:
            return None
        zp = z + h * dz
        pn = p0 + (s + h) * dp
        zc = zp
        ok = False
        for _ in range(6):
            f = np.array(F(zc, pn), complex)
            step = np.linalg.solve(np.array(Jk(zc, pn), complex), f)
            zc = zc - step
            if np.linalg.norm(step) < 1e-11 * (1 + np.linalg.norm(zc)):
                ok = True
                break
        if ok and np.linalg.norm(zc - zp) < 0.1 * (1 + np.linalg.norm(zp)):
            z, s = zc, s + h
            h = min(h * 1.5, 0.05)
        else:
            h /= 2
            if h < 1e-9:
                return None
    return z


p0 = cplx(4 * n)
t0 = time.time()
base = solve_all(p0)
print(f"n={n}: {len(base)} solutions at the base point ({time.time() - t0:.0f}s)", flush=True)
perms = []
for L in range(nloops):
    pa_, pb_ = cplx(4 * n), cplx(4 * n)
    images = []
    for z in list(base):
        w = z
        for q0, q1 in ((p0, pa_), (pa_, pb_), (pb_, p0)):
            w = track(w, q0, q1)
            if w is None:
                break
        if w is None:
            images.append(None); continue
        w, _ = newton(w, p0)
        j = next((i for i, b in enumerate(base) if same(w, b)), None)
        if j is None:
            base.append(w); j = len(base) - 1
            print(f"  loop {L}: discovered a NEW solution (now {len(base)})", flush=True)
        images.append(j)
    if None in images or len(set(images)) != len(images) or len(images) != len(base):
        print(f"  loop {L}: incomplete or non-bijective ({images.count(None)} failed tracks), skipped", flush=True)
        continue
    perms.append(Permutation(images))
    cyc = sorted((len(c) for c in perms[-1].full_cyclic_form), reverse=True)
    print(f"  loop {L}: cycle type {cyc}", flush=True)
if perms:
    d = len(base)
    perms = [Permutation(list(p.array_form) + list(range(len(p.array_form), d))) for p in perms]
    G = PermutationGroup(perms)
    import math
    print(f"degree {d}; group order {G.order()} (|S_d| = {math.factorial(d)}); transitive {G.is_transitive()}; "
          f"symmetric {G.order() == math.factorial(d)}; solvable {G.is_solvable}")
