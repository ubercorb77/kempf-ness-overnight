"""Exact symbolic check that the n = 2 closed form is a critical point of the reduced energy.

Reduced energy in gauge b = (1,1), c = (R1, R2), Gamma = [[x, a+ib],[a-ib, y]], d = xy - a^2 - b^2:
  f = D (a^2+b^2)/d + x + y + 2a + (y |R1|^2 + x |R2|^2 - 2 Re((a+ib) R1 conj R2)) / d
(the constant sum |lam|^2 dropped). Write |R1| = p^2, |R2| = q^2, R1 conj R2 = p^2 q^2 e^{i theta},
with e^{i theta/2} = w + i v (w^2 + v^2 = 1, v = sin(theta/2) > 0).

Closed form: x = p^2 C, y = q^2 C, a + ib = -p q S (v + i w), with C = cosh tau, S = sinh tau,
and D eliminated through the tau-equation  D S + (p^2+q^2) S/C = 2 p q v.
Claim: all four partial derivatives of f vanish identically (using C^2 = 1 + S^2, w^2 + v^2 = 1).
"""
import sympy as sp

x, y, a, b, D = sp.symbols("x y a b D", real=True)
p, q, C, S, v, w = sp.symbols("p q C S v w", positive=True)

rho = p**2 * q**2 * ((w + sp.I * v) ** 2)  # R1 conj R2
d = x * y - a**2 - b**2
f = D * (a**2 + b**2) / d + x + y + 2 * a + (y * p**4 + x * q**4 - 2 * sp.re(sp.expand((a + sp.I * b) * rho))) / d

point = {x: p**2 * C, y: q**2 * C, a: -p * q * S * v, b: -p * q * S * w}
D_sol = (2 * p * q * v - (p**2 + q**2) * S / C) / S

ok = True
for var in (x, y, a, b):
    g = sp.diff(f, var).subs(point).subs(D, D_sol)
    g = sp.together(g)
    num = sp.numer(g)
    num = sp.expand(num)
    # impose C^2 = 1 + S^2 and w^2 = 1 - v^2 by polynomial reduction
    G = sp.groebner([C**2 - 1 - S**2, w**2 + v**2 - 1], C, w, S, v, p, q, order="lex")
    r = G.reduce(num)[1]
    r = sp.simplify(r)
    print(f"d f / d {var}  ->  remainder {r}")
    ok &= (r == 0)
print("ALL PARTIALS VANISH EXACTLY" if ok else "NOT VERIFIED")
