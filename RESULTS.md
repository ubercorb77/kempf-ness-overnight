# Kempf–Ness balancing for linear systems: overnight results (Dec 3, 2026)

Notation follows *Kempf–Ness Norm-Balancing for Linear Systems: A Reference Note (v6)* ("the notes").
A SISO system of order n has transfer function H(z) = Σ_μ R_μ/(z − λ_μ) with distinct poles λ_μ and nonzero
residues R_μ. Gauge b̂ = 1 means B̂ = S⁻¹B = (1,…,1)ᵀ, so Ĉ = CS = (R_1,…,R_n), and Γ = S\*S where A = SΛS⁻¹.
The balanced point is the unique minimizer of K = ‖A‖² + ‖B‖² + ‖C‖² on the fiber (Cor. 3.10).

Check levels: **proof**, **symbolic** (exact computer algebra), **numeric** (float64; tolerances stated).
Scripts are in `scripts/`; the timestamped record is `NOTEBOOK.md`, `AUDIT.log` and the git history.

## Morning summary (read this first)

**The three strongest results of the night** (all for SISO systems; proofs unless marked):

1. **Open Problem 1 reduced to one explicit algebraic problem, and that problem is now understood.** The balanced point has
   explicit complex-symmetric / Calogero–Moser form for every n (Thms 2–2‴), a closed form at n = 2 (Thm 1), and **no radical
   formula** at n = 3, 4 (Galois groups S₂₄, S₂₂₄; exact modular computation). Its algebraic degree counts the critical points
   of a **Brockett function plus a linear term** on SO(n, ℂ) (Thm 2⁵). Degenerating the linear term gives
   **d_n = 2ⁿ⁻¹·n! + e_n**, where e_n counts critical points born at infinity. These escapes must kill three weighted moments
   (Lemma 7) and grow at least like ε^(−(n−1)/(n−3)) (Thm 8), so **e₂ = e₃ = 0 and d₂ = 4, d₃ = 24 are proved**. Counts:
   4, 24, 224 (= 192 + 32), 3,200 (= 1,920 + 1,024 + 256), and **d₆ ≥ 73,440** (numerical lower bound: two independent monodromy runs stopped at 73,382 and 73,440, so neither saturated reliably; uncertified).
2. **Open Problem 2 (entropy):** T\*T splits along o(n) ⊕ i·sym(n) and the i·sym half is exactly 2ⁿ·∏|R|·|V(λ)|² (Thms 3, 4);
   exact at n = 2 (Thm 5). The remaining o(n) factor is the Hessian of the same reduced problem, so it inherits #1's structure.
3. **Open Problem 3 resolved:** det_ℂ(T\*T)·det h = |V(λ)|⁴ exactly (Thm 6), so Ric(g) = 2i∂∂̄S off the discriminant.

**Scaling (A.4):** iteration growth with n is real for plain gradient descent on banded systems but vanishes with matrix-free
Gauss–Newton (flat ~200 gradient-equivalents to n = 1,600). Ho–Kalman with a noise-floor order is still faster and more
accurate on these low-effective-order benchmarks (to n = 3,200).

**Falsified tonight (kept on record):** generic-weight invariance of the degree (G32), two OEIS-suggested closed forms (A321526 at
n = 5, A224800 at n = 6), my power-of-two guess for the generic full counts (G39), banded GD flatness (G25), and others in
NOTEBOOK.md. **The degree formula d_n = 2^(2n−3)((n−1)! + 1) is a fit to four terms and is probably wrong** (d₆ ≥ 73,440 vs 103,424 predicted; not excluded).

**Best next steps:** (a) certify d₆ (trace test); (b) prove an upper bound on the escape exponent and count the branches over
each admissible direction, which would give e_n and a formula for d_n; (c) the o(n) entropy factor via the same degeneration.

## Summary (what changed tonight)

The notes list five open problems (§10). Tonight's status, for SISO systems (and reciprocal MIMO where stated):

| § 10 problem | before | after tonight |
|---|---|---|
| #1 closed form for Γ off the diagonal | open; n = 2 named as the smallest target | **n = 2 solved in closed form** (Thm 1). **For all n**: Γ\* = diag(√R̄)·exp(iA)·diag(√R) with A real antisymmetric (Thm 2), balance ⇔ a rank-two commutator [X, Y] = vuᵀ − uvᵀ (Thm 2′), and **explicit Calogero–Moser coordinates** on the balanced locus (Thm 2″). The quotient metric is explicit in these terms (Thm 2‴), and fully explicit at n = 2. What remains is the inverse spectral map (λ, R) → (x, y, u, v), and **it has no formula in radicals at n = 3**: degree 24, Galois group S₂₄ (Thm 2⁗). So 'closed form' beyond n = 2 must mean 'root of one explicit polynomial', not radicals (also S₂₂₄ at n = 4). **What the degree counts** (Thm 2⁵): critical points of a Brockett function tr(D_u E D_v Eᵀ) plus a linear term on SO(n, ℂ): 2ⁿ⁻¹·n! near signed permutations plus solutions born at infinity along rank-one isotropic directions (4, 24, 224 = 192 + 32, 3,200 = 1,920 + 1,024 + 256). |
| #2 entropy at a general point | open | T\*T splits along o(n) ⊕ i·sym(n) (Thm 3); the i·sym half is **exactly 2ⁿ·∏\|R\|·\|V(λ)\|²** (Thm 4, proved); the n = 2 entropy is exact (Thm 5). The rest is explicit in CM coordinates; in pole coordinates it reduces to #1's inverse map. |
| #3 pluriharmonicity away from Δ | open; leading order only | **resolved**: det_ℂ(T\*T)·det h = \|V(λ)\|⁴ exactly (Thm 6), so Ric(g) = 2i∂∂̄S off the discriminant. |
| #4 MIMO version of Thm 6.2 | open | not worked on (lowest importance rank). The symmetry results extend exactly to reciprocal MIMO and **provably not** beyond (G26). |
| #5 geodesics and d_g | open | not worked on directly; the metric it needs is now explicit (Thm 2‴). |

Other outcomes:
- **Integrability:** no hidden polynomial conservation law of the learning flow up to degree 4 (negative). But Thm 2′ identifies the
  balanced locus as a Kazhdan–Kostant–Sternberg (Calogero–Moser-type) reduction, which is a sharper version of the §7.2 hint.
- **Scaling, bottom line:** A.4's iteration growth is real for plain gradient descent but disappears with Gauss–Newton; even so, Ho–Kalman with a noise-floor order is faster and more accurate on these low-effective-order systems up to n = 3,200 (G31).
- **Scaling (A.4):** dense systems: iterations flat in n (n ≤ 128); banded systems: iterations grow with n (n = 800, 1,600 fail to reach 1e-2 within 30k iterations) with plain gradient descent, but **matrix-free Gauss–Newton/LM + CG has flat cost** (median 160–250 gradient-equivalents, n = 100–1,600, 18/18 runs), so the growth is an optimizer artifact, not intrinsic (G30). In the complex-symmetric parametrization the backward pass is free, but training is 1.6–2.4× slower overall (G18).
  Fitting in CM coordinates fails at chart walls (G22). Plain gradient descent *is* already the natural gradient for the quotient metric,
  so A.4's untried item (b) is moot. The controlled iterations-vs-n study is below.

---

## Result 1. Exact balanced point at n = 2 (Open Problem 1, "smallest analytic target")

Let Δ = λ₁ − λ₂, θ = arg(R₁R̄₂), P = |R₁| + |R₂|, Q = 2√(|R₁||R₂|)·|sin(θ/2)|, h = |R₁ + R₂| = |h₁|,
and define β ≥ 0 by tanh β = Q/P (equivalently cosh β = (|R₁| + |R₂|)/|R₁ + R₂|).

**Theorem 1.** The balanced Gram matrix (gauge b̂ = 1) is

  Γ\* = [[ |R₁| cosh τ , γ ], [ γ̄ , |R₂| cosh τ ]],  |γ| = √(|R₁||R₂|) sinh τ,  arg γ = arg(−conj(1 − e^{iθ})),

where τ ∈ [0, β] is the unique root of

  |Δ|² sinh τ + (|R₁| + |R₂|) tanh τ = 2√(|R₁||R₂|) |sin(θ/2)|

(a quartic in e^τ, so solvable by radicals). The normalized shear is |g\*| = tanh τ, and

  K_min(H) = |λ₁|² + |λ₂|² + |Δ|² sinh² τ + 2|R₁ + R₂| cosh(β − τ).

*Check:* symbolic (all four partial derivatives of the reduced energy vanish identically; `t1_n2_symbolic.py`)
plus numeric (600 random systems: µ = 0 to 1e-48 at 50 digits; brute-force minimization never beats the formula).

*Limits.* |Δ| → ∞ gives τ → 0 and K_min → Σ|λ|² + 2(|R₁| + |R₂|) (the conformal value, Prop. 7.2).
|Δ| → 0 gives K_min → Σ|λ|² + 2|R₁ + R₂| (the Cauchy–Schwarz floor). Linearizing reproduces Thm 6.2's Ω₁₂ = |Δ|² + |R₁| + |R₂|.
θ = 0 gives τ = 0 (the conformality criterion, Thm 7.1).

**Geometric form (Theorem 1′).** In hyperbolic 3-space Pos(2)/scale there are two geodesics: ℓ, the normal
(diagonal) Gram matrices, and m = {Γ : Γb ∥ c\*}, where the B, C energy is smallest. After optimizing the scale, the
B, C energy is exactly 2|h₁| cosh dist(Γ, m), and dist(ℓ, m) = β. The balanced point lies **on the common
perpendicular of ℓ and m**, at distance τ from ℓ and β − τ from m, where the pole repulsion |Δ|² sinh²(dist to ℓ)
balances the horofunction pull: |Δ|² sinh 2τ = 2|h₁| sinh(β − τ). (*numeric*, 4e-14 and 3e-13.)

## Result 2. Symmetric structure of the balanced point, any n (reduces Open Problem 1)

**Theorem 2 (complex-symmetric balanced realization).** If Hᵀ = H (every SISO system; reciprocal MIMO systems
with m = p), the balanced realization v satisfies Aᵀ = UAU\*, Cᵀ = UB, Bᵀ = CU\* for a unique **symmetric** unitary U.
Hence H has a complex-symmetric balanced realization (A = Aᵀ, C = Bᵀ), unique up to real orthogonal O(n).

*Proof.* The map τ(A,B,C) = (Aᵀ, Cᵀ, Bᵀ) preserves the fiber when Hᵀ = H, preserves K, and satisfies
µ(τv) = −conj(µ(v)), so it maps the balanced U(n)-orbit to itself: τv = U·v with U unitary. Applying τ twice
gives v = (ŪU)·v, so ŪU = I by freeness, so U = Uᵀ. Takagi gives U = W̄W\* with W unitary, and W\*·v is
complex-symmetric. ∎ (*numeric* for MIMO m = p ≤ 3, n ≤ 6: 3e-13.)

**Corollary 2.1 (SISO, gauge b̂ = 1).** Γ\* = diag(√R̄) · exp(iA) · diag(√R) with A **real antisymmetric**.
Equivalently J = Γ\* diag(R)⁻¹ is coninvolutory (J J̄ = I). In particular **det Γ\* = ∏_μ |R_μ|**, independent of the poles,
and the B and C energies are equal. (*proof* via Thm 2, or directly: f_{λ,c}(D\*Γ′⁻¹D) = f_{λ̄,c̄}(Γ′) with D = diag(R),
plus conjugation symmetry and uniqueness. *Numeric* n ≤ 8: 3e-12, det ratio 1 ± 1e-10.)

**Corollary 2.2 (reduction of Open Problem 1).** The balanced point is the minimizer over A ∈ so(n, ℝ), which has
n(n−1)/2 unknowns instead of the n² of the (Γ, T) system, of

  𝒦(A) = Σ|λ|² + λ\*(E ∘ E − I)λ + 2ψ\*Eψ,  E = exp(iA), ψ = √R (∘ = Hadamard product).

The whole torus/T part of the master system (†) is solved in closed form. At n = 2 this is exactly
|Δ|² sinh² τ + 2(P cosh τ − Q sinh τ). The slice diag(√R̄) exp(i·so(n)) diag(√R) is a totally geodesic copy of
SO(n,ℂ)/SO(n) in Pos(n), which is the principled reduced basis Remark 3.12 asked for. (*numeric* n ≤ 8: 2e-13.)

**Corollary 2.3 (training).** For SISO data-fit losses, τ is a Frobenius isometry preserving the loss, so
{A = Aᵀ, C = Bᵀ} is invariant under gradient descent.

**Fiedler form of the pole energy (all n).** tr(Γ⁻¹Λ\*ΓΛ) − Σ|λ|² = λ\*(Γ ∘ Γ⁻ᵀ − I)λ. Fiedler's inequality
Γ ∘ Γ⁻ᵀ ⪰ I is then exactly the Schur inequality (Prop. 3.1). (*proof*, two lines.)

**General-n geometry.** For every n, √(b\*Γb · cΓ⁻¹c\*)/|cb| = cosh dist(Γ, m) with m ≅ ℝ × Pos(n−1) totally geodesic
(*numeric* n = 3, 4: 1.5e-12), and dist(normal flat, m) = arccosh(Σ|R_μ|/|ΣR_μ|). But the balanced point does **not**
travel along a geodesic as the poles are scaled when n ≥ 3 (falsified; 6–30% deviation).

**Theorem 2′ (rank-two commutator form).** Write a complex-symmetric realization as A = X + iY, B = u + iv
(X, Y real symmetric, u, v real, C = Bᵀ). Then µ = 2i([Y, X] + vuᵀ − uvᵀ), so it is balanced **iff [X, Y] = vuᵀ − uvᵀ**.
Thus balanced SISO systems form the zero-level symplectic reduction T\*(Sym(n,ℝ) × ℝⁿ) //₀ O(n) (moment map
[X, Y] + u∧v), a Kazhdan–Kostant–Sternberg-type reduction of the kind that produces Calogero–Moser systems.
(*proof*, two lines; *numeric* n ≤ 6: rank exactly 2, residual 1e-14.)

**Theorem 2″ (explicit Calogero–Moser coordinates on the balanced locus).** For real x (distinct), y, u, v ∈ ℝⁿ,

  A = diag(x) + i( diag(y) + [ (v_i u_j − u_i v_j)/(x_i − x_j) ]_{i≠j} ),  B = u + iv,  C = Bᵀ

is balanced, and every balanced SISO realization (with the Hermitian part of A having distinct eigenvalues) is
unitarily equivalent to exactly one such triple, up to permutations and sign flips of (x, y, u, v). So Σₙ has explicit
generic real coordinates (x, y, u, v) ∈ ℝ⁴ⁿ in which Γ, the quotient metric, the flows and the entropy are explicit
algebraic expressions. **The only non-explicit step left in Open Problem 1 is the inverse spectral map
(λ, R) ↦ (x, y, u, v)**: diagonalizing the Hermitian part of the balanced A. (*numeric* n ≤ 6: balanced to 1e-13,
converse to 6e-15, Jacobian full rank.)

**Theorem 2‴ (explicit quotient metric).** In the symmetric gauge every holomorphic coordinate lift ∂v/∂(λ, R) is even
under τ, while T(sym(n,ℂ)) is odd. So the horizontal projection only removes the o(n,ℂ) directions:

  h = G_V − W (T_o\*T_o)⁻¹ W\*,  G_V = diag( E ∘ E⁻ᵀ , (E + E⁻ᵀ) / (4 ψ̄ψᵀ) ),  E = exp(iA), ψ = √R,

where W collects the inner products of the lifts with T(o(n,ℂ)). At n = 2, o(2,ℂ) is one-dimensional, so h is the explicit
lift Gram matrix minus a **rank-one** correction, all elementary in τ, λ, √R. That gives an explicit metric at a generic
(non-normal) point, the stated purpose of Open Problem 1. (*proof* of the structure; *numeric* n = 3, 4: o(n,ℂ)-only projection equals the full one to 3e-16; n = 2: 7.6e-15 against the
directly computed quotient metric.)

**Theorem 2⁗ (no formula in radicals at n = 3 and n = 4).** At n = 3 the critical points of the reduced energy 𝒦 (Cayley
coordinates, saturated by det(I − X) ≠ 0) are the 24 roots of an irreducible eliminant over ℚ(data), whose Galois group
is the full symmetric group S₂₄. So the balanced point is algebraic of degree 24 but **not expressible in radicals**. (The degree 24 is now also proved by hand: Theorem 8.)
At n = 2 the same computation gives degree 4 and S₄, matching Theorem 1's quartic. **At n = 4 the degree is 224 and the Galois group is S₂₂₄** (30 primes: the patterns leave no rational factor; 139- and 131-cycles plus odd patterns). **At n = 5 the degree is 3200** (one prime; Galois group not computed). Degree sequence 4, 24, 224, 3200, which fits d_n = 2^(2n−3)·((n−1)! + 1) exactly (a fit to four points, predicting 103,424 at n = 6). **At n = 6, two independent monodromy runs (HomotopyContinuation.jl, ~105 min each) stop heuristically at 73,382 and 73,440 critical points, so d₆ ≥ 73,440 and the true value is not yet known.** This rules out OEIS A224800 (which matches 4, 24, 224, 3200 and continues 70,144); it does not rule out 103,424, but the run levelled off far below it. The second run finding more shows these heuristic stops undercount; a trace test (solutions saved in `results/op1_sols_n6_b.jls`) or longer monodromy is needed (G44).
*Method:* msolve (exact Gröbner bases / rational parametrization over 𝔽_p) for 30 primes and two data sets; the
eliminant's degree is 24 at every prime. Its factorization patterns are Frobenius cycle types: a pattern (24) gives
irreducibility and an odd permutation; (13, 7, 2, 1, 1) (seed 1) and (17, 4, 1, 1, 1) (seed 2) give a 13- or 17-cycle
after powering; p > 12 forces primitivity, and Jordan's theorem (p ≤ 21) gives A₂₄ ⊆ G, so G = S₂₄.
(*exact modular computation + standard Galois theory*; assumes good reduction at the primes used, and the degree never dropped.)
Earlier numerical counts (19 by Newton, 62–64 by unreliable path tracking) were wrong; the exact count is 24.

**Theorem 2⁵ (what the degree counts: a Brockett function plus a linear term).** Write E = exp(iK) ∈ SO(n, ℂ). The reduced
energy is λ\*(E∘E)λ + 2ψ\*Eψ − const, and Σ λ̄ᵢλⱼ Eᵢⱼ² = tr(D_λ̄ E D_λ Eᵀ). So d_n is the number of critical points on
SO(n, ℂ) of

  f(E) = tr(D_u E D_v Eᵀ) + tr(bᵀE),

a **Brockett function plus a linear term**. Exact counts (msolve mod p) show what matters:

| weights at n = 3 (n = 4) | count |
|---|---|
| rank-one quadratic u vᵀ, rank-one linear p qᵀ (the balancing problem) | 24 (224) |
| rank-one quadratic, **generic** linear b | 24 (224) |
| generic quadratic, rank-one linear | 40 |
| generic quadratic, generic linear (weighted Procrustes) | 40 (960) |
| rank-one quadratic with a repeated weight (v₁ = v₂) | 16 |

So the drop below the generic weighted-Procrustes count comes entirely from the rank-one (Brockett) quadratic part, and
d_n is the number of critical points of a generic linear perturbation of a Brockett function. *(Exact modular counts; G32.)*

**Degeneration (G33).** As b → 0 the Brockett function's critical points on SO(n, ℂ) are exactly the 2ⁿ⁻¹·n! signed
permutation matrices, all nondegenerate (Eᵀ D_u E must commute with D_v, so it is diagonal, so E is a signed permutation).
Hence d_n = 2ⁿ⁻¹·n! + e_n, where e_n solutions escape to infinity. Homotopy continuation (HomotopyContinuation.jl,
monodromy, which reproduces 24, 224 and 3,200 exactly) confirms the split: n = 3: 24 + 0; **n = 4: 192 at signed permutations + 32 at
infinity**; n = 5: 1,882 tracked to signed permutations (of 1,920; the rest are path failures of a one-step track) + the rest at infinity.
So the 'extra' critical points are born at infinity in the complex group, which is why no real-geometry count (Morse
theory on compact SO(n)) sees them. *(Numerical homotopy; G33.)*

**Anatomy of the points at infinity (G36, G37).** Tracking b → εb with all paths alive (ε = 0.3 … 0.02) and reading the
growth exponent |E| ~ ε^(−g):

| n | finite (g = 0): 2ⁿ⁻¹·n! | g = 3 | g = 2 | total |
|---|---|---|---|---|
| 3 | 24 | 0 | 0 | 24 |
| 4 | 192 | **32 = 2⁵** | 0 | 224 |
| 5 | 1,920 | **1,024 = 2¹⁰** | **256 = 2⁸** | 3,200 |

(n = 5 raw counts 1,909 / 1,034 / 255 with 36 paths lost near ε = 0.02; the decomposition shown is the only one consistent
with the exact totals.) Every escaping solution approaches the boundary of SO(n, ℂ) along a **rank-one isotropic direction**
E ≈ λ·x yᵀ (xᵀx = yᵀy = 0), and x, y lie on the **Vandermonde base locus** xᵀD_uᵏx = yᵀD_vᵏy = 0 for k = 0, 1, 2. In
z = x∘x these are linear equations Σ u_iᵏ z_i = 0; at n = 4 they force z_i ∝ 1/∏_{j≠i}(u_i − u_j) (Lagrange interpolation),
so x has 2ⁿ⁻¹ = 8 sign choices, likewise y, and the 32 = 8·8/2 escapes are exactly the pairs with ∏(signs of x)·∏(signs of y) = +1, each used once (checked pair by pair, G42). The g = 2 stratum
at n = 5 is where x or y also kills the fourth moment (the unique Vandermonde point). *Status:* numerical; a proof would
compute the critical points of the boundary ('initial') system on each stratum of the wonderful compactification of SO(n).

**Lemma 7 (moment conditions at infinity; proof).** Let E be critical for f_ε(E) = tr(D_u E D_v Eᵀ) + ε·tr(bᵀE) on
SO(n, ℂ), with u, v having distinct entries. If ε → 0 and ‖E‖ → ∞, every limit direction E∞ = lim E/‖E‖ satisfies

  E∞ᵀ D_uᵏ E∞ = 0  and  E∞ D_vᵏ E∞ᵀ = 0  for k = 0, 1, 2.

More precisely, if ‖E‖ ~ ε^(−g) then Eᵀ D_uᵏ E / ‖E‖² = O(ε^(k − g(k−2))), so the k-th moment vanishes in the limit whenever
k < 2g/(g − 1).
*Proof.* Criticality means EᵀG is symmetric for G = 2D_uED_v + εb, i.e. [Y, D_v] = −(ε/2)(Eᵀb − bᵀE) with Y = EᵀD_uE.
Hence Y_ij(v_j − v_i) = O(ε‖E‖), so the off-diagonal part of Y is O(ε‖E‖). Y has the fixed spectrum {u_i} (Eᵀ = E⁻¹), so by
Gershgorin (each connected union of m discs holds m eigenvalues) every diagonal entry lies within O(nε‖E‖) of some u_i, and
‖Y‖ = O(ε‖E‖ + 1). Since EEᵀ = I, Yᵏ = EᵀD_uᵏE, so EᵀD_uᵏE = O((ε‖E‖ + 1)ᵏ); dividing by ‖E‖² gives the bound, and k = 0 is
exact (EᵀE = I). The second family follows from the equivalent condition 'GEᵀ symmetric' with Z = ED_vEᵀ. ∎

This is what the numerics show: the ε⁻³ stratum kills moments k = 0, 1, 2 (2g/(g−1) = 3), the ε⁻² stratum also k = 3
(2g/(g−1) = 4), and for a rank-one direction E∞ = x yᵀ the conditions read xᵀD_uᵏx = yᵀD_vᵏy = 0. At n = 4 three such
conditions pin x to the 2ⁿ⁻¹ Vandermonde sign classes, which is why e₄ is a pure count of sign pairs. A general formula for
e_n still needs (i) why g ≤ 3 and (ii) how many critical points sit over each admissible direction.

**Theorem 8 (escape rate; d₂ and d₃ proved).** In the setting of Lemma 7, any family of critical points with ε → 0 and
‖E‖ → ∞ obeys

  ‖E‖^(n−3) ≥ c·ε^(−(n−1))  (c > 0 depending on u, v, b),

so escapes are impossible for n ≤ 3, and for n ≥ 4 they grow at least like ε^(−(n−1)/(n−3)) (ε⁻³ at n = 4, ε⁻² at n = 5).
Consequently **d_n = 2ⁿ⁻¹·n! + e_n with e_n = 0 for n ≤ 3: d₂ = 4 and d₃ = 24 are now proved**, not just computed.
*Proof.* Lagrange interpolation in the distinct u_i gives e_ie_iᵀ = Σ_{k<n} c_{ik} D_uᵏ, so for the i-th row r_i of E,
r_i r_iᵀ = Eᵀe_ie_iᵀE = Σ_k c_{ik} Yᵏ, and by Lemma 7 ‖r_i‖² = ‖r_i r_iᵀ‖ ≤ C(ε‖E‖ + 1)^(n−1). Summing over i,
‖E‖² ≤ C′(ε‖E‖ + 1)^(n−1). If ε‖E‖ stayed bounded so would ‖E‖; hence ε‖E‖ → ∞ and ‖E‖² ≤ C″(ε‖E‖)^(n−1). For the count:
for generic b and all but finitely many ε the system has d_n nondegenerate solutions; as ε → 0 each path either converges to
a critical point of the Brockett function f₀ or escapes. f₀'s critical points on SO(n, ℂ) are the 2ⁿ⁻¹·n! signed permutations
([Y, D_v] = 0 forces Y diagonal, so the columns of E are ±e_σ(j)), and they are nondegenerate (Hessian entries
∝ (u_σ(i) − u_σ(j))(v_i − v_j) ≠ 0), so each attracts exactly one path (implicit function theorem). ∎

**Corollary 8.1 (n = 4 escape directions; proof).** At n = 4 every escape direction is E∞ = x yᵀ with
x_i = ±√z_i, z_i = 1/∏_{j≠i}(u_i − u_j), and y_j = ±√w_j likewise for v: at most 8·8 = 64 directions.
*Proof.* E∞ᵀE∞ = 0 makes the column space W of E∞ totally isotropic, and Lemma 7 makes it isotropic for D_u and D_u² too.
For x ∈ W, x∘x lies in the kernel of the 3×4 Vandermonde matrix, which is spanned by z, so x is one of finitely many
directions (±√z_i up to scale). A subspace of dimension ≥ 2 has infinitely many directions, so dim W = 1 and E∞ = x yᵀ; the
same argument on rows gives y. ∎ Numerically every one of the 64 directions carries exactly one escaping branch in O(4, ℂ): the 32 with ∏(signs of x)·∏(signs of y) = +1 on SO(4) (G42) and the other 32 on the det = −1 component (G46), so e₄ = 32. A local lemma, 'one branch per admissible direction, with sign det E = parity', would make d₄ = 224 a theorem.

The bound matches the numerics: at n = 4 every escape has exponent exactly 3 = (n−1)/(n−3); at n = 5 the exponents are 2 = (n−1)/(n−3)
and 3. Still open: an upper bound on the exponent and the number of branches per stratum, which together would give e_n.

**Roadmap to a formula for d_n (what is proved, what is missing).**

| step | status |
|---|---|
| d_n = #critical points of tr(D_uED_vEᵀ) + tr(bᵀE) on SO(n, ℂ) (rank-one weights; linear term may be generic) | exact modular evidence n ≤ 4 (G32); the reduction itself is algebra (Thm 2⁵) |
| d_n = 2ⁿ⁻¹·n! + e_n, e_n = number of branches escaping as b → 0 | **proved** (Thm 8) |
| escape directions kill moments k < 2g/(g−1); growth exponent g ≥ (n−1)/(n−3) | **proved** (Lemma 7, Thm 8) |
| e₂ = e₃ = 0, so d₂ = 4, d₃ = 24 | **proved** |
| n = 4: escape directions are the 64 rank-one Vandermonde sign pairs in O(4) | **proved** (Cor 8.1) |
| n = 4: exactly one branch per direction, sign det E = parity, so e₄ = 32 | numerical (G42, G46); needs a local lemma |
| upper bound g ≤ 3 for all n | numerical (n = 4, 5); open |
| strata for n ≥ 5 (n = 5: 1,024 at g = 3, 256 at g = 2) | numerical; directions not yet resolved (needs ε ≪ 0.02) |
| d₆ | ≥ 73,440 (two heuristic-stop monodromy runs: 73,382 and 73,440); uncertified |

A natural tool for the missing steps is the wonderful (De Concini–Procesi) compactification of SO(n), whose boundary strata
are indexed by subsets of simple roots. My unverified expectation: the rank-one isotropic escapes lie over one boundary
stratum, and the branch count over each admissible direction is a local intersection multiplicity there.

**Contrast: generic weights keep everything finite (G38).** For the generic weighted problem Σ aᵢⱼEᵢⱼ² + tr(bᵀE) the same
degeneration b → 0 loses nothing (every path has exponent 0 at n = 3 and 4). The limits are block-structured: rows and
columns split into matched blocks, each block a 'full' critical point (no zero entries) on O(k). Blocks of size 2 never
occur: on O(2), Σ aᵢⱼEᵢⱼ² depends only on c², so its critical points have cs = 0. With C_k the number of full critical points
on O(k):

  2·g_n = Σ over set partitions {B₁,…,B_r} of the rows of (n! / ∏|B_i|!)·∏ C_{|B_i|},  C₁ = 2, C₂ = 0, C₃ = 32, C₄ = 512,

which gives g₃ = (48 + 32)/2 = 40 and g₄ = (384 + 1024 + 512)/2 = 960, exactly the msolve counts. At n = 5 monodromy finds
g₅ = 57,216, all finite as b → 0, splitting (after extrapolation to ε = 0) as 1,920 diagonal + ≈12,800 of type 3+1+1 + ≈12,800 of type
4+1 + ≈29,700 full, with no 2-blocks: the formula holds and gives C₅ = 59,392 = 2¹¹·29. (Two OEIS-suggested closed forms, Bell(n)·2^C(n,2)
and my own power-of-two guess for C₅, both failed on this term: four-term fits are weak evidence.) In the Brockett (rank-one) case full
blocks cannot exist at b = 0 (only signed permutations are critical), and those critical points go to infinity instead:
that is where the gap between 4, 40, 960 and 4, 24, 224 comes from. *(Numerical homotopy, n = 3, 4; the C₂ = 0 step is proved.)*

## Result 3. The entropy (Open Problem 2)

**Theorem 3 (splitting).** At every complex-symmetric realization (balanced or not), T\*T restricted to u(n) is
block-diagonal for u(n) = o(n) ⊕ i·sym(n, ℝ). *Proof:* σ(ξ) = −ξᵀ satisfies T(σξ) = τ(Tξ), and τ is an isometry. ∎
(*numeric* ≤ 1e-16.)

**Theorem 4 (Vandermonde rigidity of the symmetric half).** At the balanced point of any SISO system,

  det_ℝ(T\*T | i·sym(n)) = 2ⁿ ∏_μ |R_μ| ∏_{μ<ν} |λ_μ − λ_ν|² = 2ⁿ |det 𝓗ₙ|,

where 𝓗ₙ is the n×n Hankel matrix of Markov parameters. This holds for any non-normality.

*Proof.* At a symmetric point, T\*T on sym(n,ℂ) is L\*L for the **square** map L: sym(n,ℂ) → so(n,ℂ) ⊕ ℂⁿ,
L(ξ) = ([ξ, A], √2 ξB). Then:
1. det L is O(n,ℂ)-invariant up to sign.
2. Symmetric realizations of H form a single O(n,ℂ)-orbit.
3. At the diagonal realization (Λ, √R, √Rᵀ), L is block-triangular with diagonal blocks diag(λ_j − λ_i) and √2·diag(√R).
4. On M (µ = 0), T\*T commutes with the real structure ξ ↦ −ξ\* (Thm 4.2), which turns det_ℂ on sym(n,ℂ) into det_ℝ on i·sym(n). ∎

(*numeric*, n = 2…6: ratio exactly 2ⁿ to 1e-10, and **not** constant off balance, consistent with step 4.)

**Corollary 3.1 (entropy).**

  S(H) = log vol U(n) + (n/2) log 2 + ½ log|det 𝓗ₙ| + ½ log det(T\*T | o(n)).

The third term is pluriharmonic away from the discriminant and from zero residues; it is exactly the
Vandermonde factor seen to leading order in Prop. 4.4. The last term is the Hessian of the reduced energy 𝒦 of
Cor. 2.2, so **Open Problem 2 reduces to Open Problem 1**.

**Theorem 5 (n = 2, exact entropy).** At n = 2 the o(2) block is Ω(τ) := |Δ|² cosh 2τ + |h₁| cosh(β − τ), the exact
non-normal deformation of the notes' Ω₁₂ (equal to it at τ = 0), and

  S(H) = log vol U(2) + ½ log[ 4 |Δ|² |R₁||R₂| · (|Δ|² cosh 2τ + |h₁| cosh(β − τ)) ].

(*symbolic* on the whole slice: det = 4|Δ|²|R₁||R₂|(|Δ|² cosh 2a + P cosh a − Q sinh a); matches numeric Gram to 2e-14.)

## Result 4. Open Problem 3 resolved (pluriharmonicity away from Δ)

**Theorem 6.** For SISO systems (and MIMO with m = p), in pole/residue coordinates z = (λ, R),

  det_ℂ(T\*T | gl(n,ℂ)) · det h(z) = |V(λ)|⁴  (V = Vandermonde),

where h is the quotient Kähler metric in these coordinates. *Proof.* The complexified orbit vectors T(E_ab) and the
holomorphic coordinate lifts ∂v/∂z_j (taken at fixed balanced gauge S) form a square frame of V. Its Gram determinant
is det(T\*T)·det h (Schur complement, since h is the Gram matrix of the lifts projected orthogonally to the complexified
orbit). At v = S·v₀ the frame is (S acting on V) ∘ [frame at v₀] ∘ Ad_{S⁻¹}, with determinants det(S)^{m−p} = 1 and 1.
At the diagonal realization v₀ = (Λ, 1, R) the frame is block-triangular with determinant ±∏_{a≠b}(λ_b − λ_a). ∎
(*numeric*: ratio 1 to 1e-11 for n = 2…5.)

**Corollary 6.1.** Ric(g) = −i∂∂̄ log det h = 2i∂∂̄S on the locus of distinct poles: **the Ricci potential is exactly
twice the entropy**. Theorem 4.3's Gram factor is exactly |V|⁴, not just to leading order (Prop. 4.4).
The volume form of the quotient metric is explicit up to OP1's reduced Hessian:
det h = |V(λ)|² / (2ⁿ ∏|R_μ| · det(T\*T | o(n))). At n = 2: det h = |Δ|² / (4|R₁||R₂| Ω(τ)), fully explicit.

## Result 5. Scaling: iterations vs n (A.4's open item (a))

Dense random stable SISO systems, plain gradient descent with backtracking, recovery 1e-2 against noiseless Markov parameters,
8 seeds per size: median iterations 712, 925, 1088, 1062, 1050 for n = 8, 16, 32, 64, 128 (all 40 runs converged;
log-log slope 0.13, flat beyond n = 32). The spread between seeds is very large (125 to 6000 iterations at a single n), so
single-seed measurements are not reliable evidence of a trend.

**Banded systems behave differently (G25, falsified guess).** Tridiagonal non-normal (Hatano–Nelson-type) truth with
transient growth bounded by e³, adjoint (costate) gradient restricted to the band, plain gradient descent, a cap of 30,000 iterations:
1e-2 is reached at n = 100 (4/4, 1,100–6,000 iterations), 200 (4/4, 5,450–27,350), 400 (4/4, 3,675–13,525), but **not at
n = 800 (0/4, stuck at 0.013–0.020) or n = 1,600 (0/2, 0.016–0.017)**. Iterations to fixed accuracy grow with n, roughly 10× from
100 to 800, so A.4's n = 1,800 reversal looks like a real trend for structured systems rather than a single-seed fluke. A
wall-clock crossover with Ho–Kalman would need a better optimizer than plain gradient descent (a loss-aware preconditioner,
since the T\*T 'natural gradient' is already what plain GD does; see the scaling note in NOTEBOOK.md). Caveat: the truth,
initialization and noise differ from A.4's unpublished setup.

**The growth is the optimizer's, not the problem's (G30, confirmed).** Same data, same seeds, same 1e-2 target, with a
matrix-free Levenberg–Marquardt step: (JᴴJ + λI)x = −g solved by ≤ 25 conjugate-gradient steps, Jv by forward-mode
recursion and Jᴴu by the same costate pass as the gradient (Jv checked against finite differences to 6e-11, adjoint
identity to 3e-16). Cost is counted in gradient-equivalents (one forward plus one adjoint pass; a CG step is one unit):

| n | GN reached | GN cost (median, range) | GN outer steps | plain GD iterations |
|---|---|---|---|---|
| 100 | 2/2 | ~200 (121–272) | 11–21 | 2,950–3,325 |
| 200 | 4/4 | 208 (166–250) | 14–22 | 5,450–27,350 |
| 400 | 4/4 | 189 (121–262) | 11–19 | 3,675–13,525 |
| 800 | 4/4 | 248 (182–343) | 15–23 | fails at 30,000 (0/4) |
| 1,600 | 4/4 | 161 (114–204) | 11–17 | fails at 30,000 (0/2) |

Cost is flat in n, 15–100× below plain GD where GD converges at all; wall-clock at n = 1,600 is 16–29 s against
~79 min for a failed GD run. So A.4's iteration growth on structured systems is a conditioning effect that a
second-order, still O(n)-per-pass, optimizer removes. Total work is O(n·K) = O(n²) per pass for K = 2n Markov parameters.

**But subspace identification still wins on this benchmark (G31).** Ho–Kalman (dense n×n Hankel SVD) with a noise-floor
order rule (r = 6–7, no oracle) recovers the response to 6e-4 to 1.7e-3, 3–10× more accurately than Gauss–Newton's 1e-2
target, in 0.05 s (n = 400), 0.34 s (800), 3.7 s (1,600), 45 s (3,200) against GN's 1.9, 10, 23, 167 s. Dense SVD grows
about 12× per doubling and GN 3–7×, so a dense crossover near n ≈ 10⁴ is plausible (extrapolated, not measured; the n = 3,200
timings shared the CPU with other jobs). The comparison is moot anyway: with r ≈ 7 a truncated SVD costs O(n²r). These banded
systems have low effective Hankel rank, so gradient fitting would only pay off on systems whose Hankel rank stays high.

## Negative results (honest outcomes)

- **Symmetric parametrization for training (G18).** Exact and invariant under gradient descent, but 1.8–2.6× more
  iterations than the full parametrization (n = 8, 16, 32; 6 seeds each) and only 7–11% cheaper per step, so net
  1.6–2.4× slower to 1e-2 recovery.
- **Fitting in CM coordinates (G22).** 4n parameters, no gauge redundancy, every iterate balanced, but plain gradient
  descent reaches 1e-2 in 0 of 8 runs (vs about 1,000 iterations for the full parametrization). Diagnosed obstacle: the locus
  where Re A has a repeated eigenvalue is codimension 2 in Σ but appears as the codimension-1 wall x_i = x_j in the chart.
  Iterates are driven into the wall (gap 1e-3 → 1e-5) and the step size collapses (1e-7 to 1e-10). CM coordinates are good
  for formulas and bad for optimization.

- **Integrability (G12).** The gradient flow of the SISO Markov-fit loss (n = 2) has no polynomial conserved quantity
  of degree ≤ 4 beyond polynomials in µ (exhaustive null-space search; dimensions 4, 4, 14 exactly). Parked.
- **Pairwise approximation (G6).** Assembling Γ from n = 2 pair solutions is right to first order only; it fails for close poles.
- **Geodesic path (G7).** The balanced point moves along a geodesic under pole scaling only at n = 2.

## In progress at the time of writing


