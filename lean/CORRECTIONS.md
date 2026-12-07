# Checked corrections and outstanding source issues

## Conformal quotient metric: unequal residues refute the printed Laplacian

Source: PDF p5 Theorem 3.4, `N.metric.normal`. The page was text-extracted and
rendered to verify the exact square root and normalization in Phi and Lhat.

Lean checks A=diag(0,1), B=(1,2)^T, C=(1,2). It is minimal, balanced and
normal, has simple poles and positive residue norms (1,4), and uses the
identity eigenframe with Gram I. The actual quotient metric on the tangent
delta-lambda=(0,0), delta-R=(1,0) equals 1/6. The printed expression
D^(-1/2) Lhat^(-1) D^(-1/2), with Lhat=2(I+L_Phi), equals 3/10 on that tangent.

The proof uses an actual complex variation with fixed poles and transfer
(1+z/2)^2/X + 4/(X-1). Its residue derivatives are exactly (1,0); its ambient
and quotient derivatives are the tangent used above. It stays minimal for
z != -2. Thus the mismatch is about the source coordinates and native metric,
not an unrelated matrix or a change of normalization.

The already proved general quotient Schur formula and elliptic generator
norms remain valid. The source-defined regular-polygon Laplacian has now been
independently diagonalized in `CirculantSource`, proving `N.circulant` in its
full stated matrix scope. That proof uses the displayed Phi/Lhat definitions;
it does not assume the refuted general native-metric identification.
The claims `N.discriminant.metric`, `N.flow.conformal` and
`N.dictionary.elastic` remain unproved and require independent arguments or
a proved corrected metric.
`NormalMetricCounterexample` and `NormalMetricSource` contain all 41 declarations.

## Pole collision: the real orbit determinant also vanishes

Source: PDF p8 Proposition 4.4, `N.discriminant.orbit`. For every nonzero real
t, A=diag(0,t), B=(1,1)^T, C=(1,1) is a minimal balanced normal SISO realization.
Its two modal residues and squared port sizes are 1 and its exact transfer is
1/X + 1/(X-t). Its native real determinant of T*T restricted to u(2) is
4*t^2*(t^2+2), positive for each nonzero t. The poles coalesce and the
determinant tends to zero, with ratio to t^2 tending to 8. Lean directly
refutes the claimed nonzero limit 1+1=2.

The value at t=0 is only an extension for the limit; every approaching point
is proved minimal. This corrected asymptotic is specific to this family.
The notes' claimed adapted-Gram asymptotic cannot be justified by its asserted
nonzero orbit limit. The metric asymptotic and Ricci claims need separate
arguments. `CollidingOrbit` and `CollidingOrbitLimit` contain all 19 declarations.
They use the checked determinant part of `R.entropy.n2`, not its remaining
orbit-volume interpretation.

All 60 combined declaration/axiom checks passed independently with only the
permitted foundational axioms. The two individual archives are preserved
verbatim. Original source assertions and dependency history are retained;
no research source or numerical output was changed.

Full integrated conformal-counterexample verification passed all twelve commands and all 4,597 axiom audits. All 414 frozen/reported/current input hashes and nine pinned dependency revisions matched.

## Banded truth generation: the asymmetry cap does not bound transient growth

**Integrated and globally verified as the corrected `A.transient` claim.**

Sources: `NOTEBOOK.md:174`, `RESULTS.md:343-345`, and
`scripts/scale_banded.py:56-67,80-81`. The truth sampler independently perturbs
its lower and upper diagonals and uses complex diagonal entries before
scaling by spectral radius. Controlling g*n does not make the remaining
matrix normal or bound its nonnormal amplification.

For n=2 the script uses g=2/5. Explicit real noise arrays in its exact-arithmetic
formula produce

```text
A_raw = [[1,100],[1/10000,1]],
spectrum(A_raw) = {11/10,9/10},
A = (9/11) A_raw = [[9/11,900/11],[9/110000,9/11]],
spectrum(A) = {9/10,81/110},   spectralRadius(A) = 9/10.
```

Both off-diagonal entries are positive and the two spectral values are
distinct. The Euclidean unit input e_2 is amplified by at least 900/11, while
Lean proves exp(3)<27. The exact packed scaling is proved to decode to A.
An additional triangular witness directly refutes the universally quantified
exp(3) bound over the sampler's real input arrays. These are mathematical
counterexamples to the asserted uniform bound, not claims about a sampled
seed or its probability.

The proved replacement preserves the scalar inequality exp(g*n)<=exp(3).
Separately, the actual initialization computes the maximum absolute row sum
R and scales all three packed diagonals by 0.7/R. For R>0, Lean proves in
every positive finite dimension that each eigenvalue has modulus at most
0.7 and that ||A^k x||_infinity <= 0.7^k ||x||_infinity for every natural k.
The positive-divisor condition is explicit; no floating-point rounding
guarantee is claimed.

All 44 declarations (33 theorems and 11 definitions) passed the independent
axiom audit using only the permitted Lean/mathlib foundational axioms.
Archive: `/tmp/kempf-ness-banded-transient-checked-v1.lean`, SHA256
`cadb86b8e13d683cf2370ae288d2d567ba42e7470ebcb7b48f5ca03b5f075657`.
The completed 361-module Hessian audit passed before integration. The
three new modules are now default-imported and registered as the corrected
`A.transient` claim, with source history preserved. All three module builds
and full integrated verification passed: 4,112 axiom audits, twelve commands,
nine pinned revisions and all 368 frozen/reported/current input hashes.
The original statements, code, raw outputs and empirical measurements are
unchanged. `LEAN_FORMALIZATION_GOAL.md` now explicitly distinguishes the two
normalization procedures for future source audits.

## Nonreciprocal MIMO: the missing third intertwining equation

Source: `NOTEBOOK.md:78` (G26) and `scripts/t1_boundary.py`. The script tests
`A^T U=U A` and `U B=C^T`, then reports a unitarity defect. These two equations
alone do not rule out a unitary solution for every nonreciprocal minimal system.
Lean checks the exact two-state, two-port example

```text
J = [[0,-1],[1,0]],   A = 0,   B = I,   C = J^T,   U = J.
```

The realization is controllable, observable and moment-zero. Its actual rational
transfer matrix is nonreciprocal. The matrix U is unitary and satisfies both
tested equations, but `B^T = C U^H` is false. The example has repeated state
eigenvalues; the original universal inventory hypotheses did not exclude them.
This does not contradict the script's observations for its sampled systems.

The proved replacement is that a nonreciprocal rational transfer admits no full
transpose gauge by any invertible state transformation, in every state and
equal port dimension. In particular, no unitary matrix satisfies all three
realization equations. If U is also symmetric, the first two imply the third,
so that strengthened two-equation obstruction is valid as well. This preserves
the reciprocal boundary of the symmetric-realization theorem.

`NonreciprocalTransfer` proves these general statements;
`NonreciprocalCounterexample` proves every hypothesis and equation of the witness.
The corrected `E.nonreciprocal` record retains the original assertion, evidence,
source locator and dependency history. All 14 independent axiom audits and both
module builds passed. The full combined audit passed all 3,480 declaration checks and twelve commands. Research sources and
sampled numerical outputs are unchanged.

## Positive domain of the Cayley coordinates

Source: `scripts/op1_galois.py:3-5`. The comment identifies
`(I+iK)(I-iK)^-1`, for real skew `K`, with the positive-definite Hermitian
orthogonal locus. Invertibility of `I-iK` alone is insufficient. Lean checks

```text
K = [[0, 2], [-2, 0]],  det(I-iK) = -3,
(I+iK)(I-iK)^-1 = [[-5/3, -4i/3], [4i/3, -5/3]].
```

The resulting matrix is Hermitian, orthogonal and determinant one, but is not
positive definite. The checked corrected statement is: for complex skew `X`
with `det(I-X) != 0`, its Cayley transform is positive definite exactly when
`I-X` is positive definite. On this restricted domain the Cayley transform is
a bijection onto the whole positive-definite complex special-orthogonal locus.
Every inverse parameter there is `iK` for a real skew `K`.

The complex chart separately gives a bijection between skew matrices with
`det(I-X) != 0` and special-orthogonal matrices with `det(E+I) != 0`. These chart
restrictions must be retained in later critical-point and degree arguments.
This correction does not by itself refute a complex eliminant calculation.

`CayleyCounterexample` refutes the unrestricted positivity statement, and
`CayleyChart` proves the exact corrected domain and bijection. The inventory
records this as the corrected `R.cayley.positive_domain`, preserving the source
assertion. `R.cayley` proves the native criticality and polynomial-system
bridges, and `R.cayley.coefficients` proves that real-part extraction is exact
and that the script's Gaussian-integer inputs give integer coefficients.
The eight-module increment passes all 135 independent declaration axiom audits,
all module builds and inventory/provenance checks. Its archive is
`/tmp/kempf-ness-cayley-full-checked-v1.lean`, SHA256
`5f43d9b10d64f3252311edaccf365a51262f338b5cd49466e342f7db65ecca22`. Full integrated verification passed all 3,371 axiom audits and all twelve commands.
The final check matched all 287 frozen/reported/current inputs and nine pinned revisions.
The research script is unchanged.

## Inverse-Gram index in per-mode equipartition

Source: reference notes, printed page 6, Theorem 3.8 equation (I). With modal
input rows `b_i`, output columns `c_i` and eigenframe Gram `Gamma`, the printed
left side is `c_i^H sum_j (Gamma^-1)[i,j] c_j`. Its inverse-Gram indices must
instead be **`[j,i]`**. The adjacent master equation (dagger) already uses that
correct order.

`EquipartitionCounterexample` refutes the literal formula using

```text
A = [[1, 3/4], [0, 2]],  B = [[0], [5/4]],  C = [[3/4, 1]],
S = [[1, 3i/5], [0, 4i/5]],
Gamma = S^H S = [[1, 3i/5], [-3i/5, 1]].
```

Lean checks minimality, moment zero, distinct poles 1 and 2, diagonalization by
`S`, positive definiteness and unit diagonal of `Gamma`. For the actual modal
ports `S^-1 B` and `C S`, the printed mode-0 contraction is `225/128`, while
the input contraction is zero. The corrected output contraction is zero.
The printed contractions sum to `325/64`, whereas the input contractions sum
to `25/16`; the source's printed summation therefore fails too. The example
retains normalized eigenvectors and all source hypotheses.

`Equipartition` proves the corrected per-mode identity and its trace summation
in every finite state and port dimension. The corrected identity needs balance
and a diagonalizing eigenframe; it does not require minimality or distinct
poles. `N.equipartition.mode` preserves the original assertion and records both
the checked refutation and the correction.

The aggregate energy identity in Theorem 3.8 remains valid.
`ResidueMultiplier` constructs explicit multipliers from nonzero modal ports,
which follow from minimality, and proves both port stationarity equations.
`ResidueMultiplierCalculus` identifies their normalization through the actual
energy derivative `dK = 2 Re sum_i tr(Theta_i dR_i^H)` and proves the source
aggregate contraction equals both original realization port energies.
The aggregate identity also holds for any family satisfying the corresponding
port stationarity equation. `N.equipartition.aggregate` is proved. The research
source PDF is preserved unchanged.

## Normalized Gram entries retain eigenvector phases

Source: reference notes, printed page 4, section 3.1. The stated transformation
under `S -> S D` is correct: `Gamma -> D^H Gamma D`. The subsequent assertion
that normalized off-diagonal entries are gauge-invariant is false for complex
entries. With `z_ij = Gamma_ij / sqrt(Gamma_ii Gamma_jj)`, unit-modulus diagonal
entries act as `z_ij -> conj(d_i) z_ij d_j`.

`GramTorus` proves that transformation and the corrected invariance of `|z_ij|`
under every invertible diagonal rescaling. Its counterexample satisfies the
source's balanced, minimal, simple-spectrum hypotheses:

```text
A = [[1, 3/4], [0, 2]],  B = [[0], [5/4]],  C = [[3/4, 1]],
S = [[1, 3/5], [0, 4/5]],  D = diag(1, -1).
```

Both `S` and `S D` diagonalize the same `A` with eigenvalues 1 and 2. Their Gram
matrices are positive definite, yet their normalized (0,1) entries are 3/5 and
-3/5. Minimality, moment zero, both diagonalization identities and the unequal
entries are Lean-checked. `N.gram.torus` retains the original assertion and
records the magnitude-invariance correction. No completeness claim for a set
of residual-torus invariants is made.

The adjacent normality and dual-frame assertions are proved in `GramNormal`:
for distinct eigenvalues, `A` is normal exactly when `S^H S` is diagonal, and
`S (S^H S)^-1 = (S^-1)^H` gives the actual biorthogonal left-eigenvector frame.
`Schur` proves Proposition 3.1 for the actual positive matrix square root, with
the stated diagonal-Gram equality condition. The inequality itself holds for
repeated eigenvalues too; distinctness is retained for that equality condition.

## Finite beta fails for allowed order-two data

Source: `RESULTS.md:61-72`. With residues `R₁ = 1`, `R₂ = −1`, the source
definitions give `P = Q = 2`. Both residues are nonzero; distinct poles such as
`0` and `1` satisfy the remaining hypotheses. A finite real beta would satisfy
`tanh beta = 1`, which is impossible.

Lean checks the parameter values and the impossibility in
`OrderTwo.opposite_residues_total`, `OrderTwo.opposite_residues_shear`, and
`OrderTwo.opposite_residues_no_finite_beta`.

The replacement scalar equation remains valid:

```
D sinh(tau) + P tanh(tau) = Q.
```

For distinct poles, `OrderTwo.existsUnique_root_from_data` proves a unique
nonnegative root using exactly the source's definitions of `D`, `P`, and `Q`.
`OrderTwo.root_le_finite_beta` proves the interval bound when a finite,
nonnegative beta satisfying the defining equation exists. No opposite-residue
case is excluded. The realization-level identification is now checked in
`OrderTwoBalance`, `OrderTwoEnergy` and `OrderTwoContinuity`: the displayed Gram
matrix produces a minimal balanced realization of the exact transfer, with
globally minimum energy. The regular shear formula is
`cosh(t)/(D cosh(t)+P) * (conj(r1)*r2-|r1||r2|)` and has the source phase and
magnitude, without dividing by the shear or the total residue.

`OrderTwo.finiteBeta_cosh`, `finiteBeta_sinh`, `finiteBeta_tanh` and
`gram_energy_finiteBeta` justify the source auxiliary formula precisely when
`h=|r1+r2|>0`. At opposite residues the actual energy instead uses
`D sinh(t)^2 + 4|r| exp(-t)` above the pole norm squares. The selected root and
attained minimum energy are proved continuous through `h=0` and `Q=0` wherever
the poles remain distinct. No finite beta is asserted at `h=0`. `OrderTwoLimits`
now proves the infinite-separation and pole-collision limits for the actual
minimum-energy excess; the collision limit is through distinct poles and
includes opposite residues.

## Scope of the order-two radical expression

The source says the equation is quartic in **exp(tau)**. `OrderTwoRadicals`
constructs four explicit candidates, selects the unique real one at least one,
and proves its equality to exp(tau). Taking its real logarithm recovers tau;
the logarithm is not claimed to be a radical operation.

`OrderTwoRadicalGram` reconstructs the source Gram matrix rationally from that
candidate. Its entries are proved to lie in the radical extension of the field
generated by the complex poles, residues and their conjugates. Conjugates are
explicit because the balancing problem is real analytic. Norms and Q are
justified by squared identities, including the argument-based source definition
of Q. The selector uses exact classical comparisons and carries no claim about
floating-point implementation. This clarifies the source statement without
excluding zero shear or opposite residues.

## Conjugation in the quadratic shear expansion

Source: reference notes p6 §3.5 and pp10–11 Theorem 6.2. Visual inspection
confirms that Gamma's upper-right entry is g, while the displayed quadratic
term is `2 Re[g (Psi_b12-Psi_c12)]` without conjugating g.

`ShearCounterexample` checks the following minimal two-state SISO family:
the poles are 0 and 1, B=(1,1)^T, C=(1,r(t)), and

```
r(t) = (1-t^2+2it)/(1+t^2),
Gamma(t) = [[1,it],[-it,1]],  |t|<1.
```

The residue has norm one, the Gram matrix is positive definite, and t=0 is
conformal and balanced. The parameters tend to that baseline. A genuine gauge
with this Gram matrix has actual energy
`K(t)=2+1/(1-t^2)+2/(1+t^2)`. The source port entries are 1 and r(t), the
unperturbed-Gram energy is 5, and Omega=3. The displayed quadratic is therefore
`Q(t)=5+4t^2/(1+t^2)+3t^2`. Lean proves

```
(K(t)-Q(t))/|g(t)|^2 -> -8  as t -> 0, t != 0.
```

Thus it is not a second-order energy expansion on this source-valid family.
Conjugating g in the linear term gives, on this curve, the exact remainder
`t^4*(3t^2-1)/(1-t^4)`, whose normalized limit is zero.

`ShearGram`, `ShearQuadratic` and `ShearStress` prove the general repair for
arbitrary finite input/output dimensions. For diagonal A, put
`b=(BB*)12`, `c=(C*C)12`, `x=|g|^2`, and `Omega=|lambda1-lambda2|^2+tr(C*C)`.
The corrected quadratic and its exact remainder are

```
Q(g) = K(0) + 2 Re[conj(g)(b-c)] + Omega |g|^2,
K(g)-Q(g) = x*(Omega*x-2 Re[conj(g)c])/(1-x).
```

The normalized remainder tends to zero, including simultaneous perturbations
of the data and shear when Omega and c converge. A completed-square identity
proves the unique quadratic minimizer `(c-b)/Omega`. Source-normalized columns
`sqrt(sigma_i)*u_i`, with unit u_i, give `Omega=D+sigma1+sigma2`.

The shear stress is defined from the native real derivative of the actual Gram
energy in directions 1 and i, divided by two. Lean identifies it with
`b+(Omega*g-c-g^2*conj(c))/(1-|g|^2)^2`, and proves that its derivative at zero
is Omega times the identity. This gives the source's stated linearized optimum.
A Hermitian trace-pairing identity identifies this native stress with the 12
entry of a Hermitian energy gradient; a conformal balanced baseline has zero
shear stress. All positive normalized Gram matrices used here are realized by
actual gauges.

The interpretation follows the source's partial derivative in Gamma: residue
factors are fixed, with T=I for the normalized source data. This does not claim
the response of a joint optimizer after eliminating the diagonal scalings T.
The full profile-coordinate and full matrix-stress obligations remain separate.
`N.stress.linear` records the proved correction and counterexample, retaining
the original statement, evidence and previous dependencies in its history.

## Kirwan gradient normalization is incorrect

Source: reference notes §1.1 and Theorem 5.4. The metric is the real Frobenius
metric, and `J = (1/2) ‖mu‖²`. For the real scalar system `A = 0, B = b, C = 1`,

```
mu = b² − 1,
J(b) = (b² − 1)² / 2.
```

At `b = 2`, the actual derivative is `12`. The displayed field has B component
`−mu B = −6`. If that field were the negative gradient, its negative Frobenius
pairing with the unit B variation would instead give derivative `6`.

`Realization.kirwanField_frobenius_gradient_counterexample` proves that this
claimed derivative does not hold, using the checked `HasDerivAt` result and the
actual Frobenius pairing. The corrected real scalar derivative
`2b(b² − c²)` is also proved.

The replacement is now checked in all state and port dimensions:
`Realization.kirwanField_negative_gradient` proves that the negative gradient
is twice the displayed field. It proves differentiability on the full finite
product of matrix spaces and identifies the real Fréchet derivative in every
direction using the actual Frobenius pairing. Thus this conclusion includes
MIMO and is no longer limited to the scalar counterexample.

The displayed anticommutator formula for the evolution of the moment is valid
for the displayed field: `Realization.kirwan_moment_hasDerivAt_entry` connects
it to the actual derivative along every solution path. Correcting the field
by a factor of two also doubles that moment derivative.

## Nonminimal realizations can have closed orbits and critical representatives

Source: reference notes §1.1–1.2, printed page 3. The source asserts that
nonminimal realizations correspond exactly to nonclosed orbits, then identifies
existence of an energy-critical representative with minimality.

At `n = m = p = 1`, the zero realization is nonminimal. Every gauge fixes it,
so its orbit is the closed singleton `{0}` in the usual finite product topology.
Its nonnegative Frobenius energy is zero, so it is also a global minimum. Its
energy has zero actual derivative along every differentiable gauge curve.

Lean checks these facts in `Realization.nonminimal_closed_orbit_counterexample`
and `Realization.nonminimal_critical_counterexample`, and refutes the universal
equivalences in `Realization.not_nonminimal_iff_nonclosed` and
`Realization.not_critical_representative_iff_minimal`. This does not refute the
Kempf–Ness characterization using closed orbits.

The valid minimal-implies-closed direction is now checked in
`Realization.minimal_closed_orbit`: a minimal orbit equals the closed fiber of
its polynomial Markov data. `Realization.closed_orbit_exists_balanced_minimum`
and `Realization.closed_orbit_exists_critical_minimum` prove that every closed
orbit, minimal or not, contains a balanced, energy-critical global minimizer.
The converse closed-orbit implication remains unproved. Unitary uniqueness and
global minimality of every critical representative are now proved on minimal
fibers; their general nonminimal versions remain obligations.

## The displayed Lie-algebra pairing has the wrong sign

Source: reference notes Definition 2.2, printed page 4. The displayed
`−tr(XY*)` is negative on the one-by-one identity: its self-pairing is `−1`.
Every Frobenius energy is nonnegative, so no map can be an isometry for this
pairing. `KempfNess.no_negative_frobenius_isometry` proves the impossibility
for every candidate map, without assuming construction of the projector.

`KempfNess.frobenius_skewHermitian_eq_neg_trace` proves the correct restricted
formula: on skew-Hermitian matrices the Frobenius pairing is `−tr(XY)`, with
no adjoint on `Y`. Its real self-pairing is nonnegative. The normalized
projector with the positive Frobenius pairing is now constructed and proved
in `NormalizedFrame.lean` and `HorizontalProjection.lean`, including its
identification with the actual realization tangent and inverse orbit operator.
The projected energy formula and unitary invariance are also checked.
Identification with the actual smooth quotient metric is now checked, as are
the Riemannian submersion and the continuous-time quotient-gradient equation.

## The displayed Kirwan flow conserves transfer data

Source: the discussion following Theorem 5.4. In arbitrary dimensions, Lean
checks that the displayed field is exactly `T_v(−mu)`, a gauge direction.
The actual transfer derivative is now proved, including the differentiability
and derivative of the matrix inverse. Consequently,
`Realization.kirwan_transfer_hasDerivAt_zero` gives zero derivative for every
transfer entry whenever the spectral parameter is off the spectrum.
`Realization.kirwan_transfer_no_nonzero_derivative` explicitly rules out a
nonzero derivative under those same equations.

`Realization.kirwan_transfer_constant` proves equality of transfer values at any
two times in a convex time set where the fixed parameter remains off the
spectrum. Independently, `Realization.gauge_markov_constant` proves conservation
of every Markov coefficient for any gauge-direction flow, with no spectral
exclusion. Thus the source's claimed transfer motion is refuted, not just
challenged by a formal variation calculation.

The rational-transfer/Markov/minimal-orbit identification is now checked.
`Realization.gauge_rationalTransfer_constant` proves conservation of the full
rational transfer matrix on each convex time set, without requiring a common
off-spectrum domain. These statements still do not assert global existence
or convergence of solution paths.

## General-basepoint polar log-convexity is false

Source: reference notes Theorem 3.9, printed pages 6–7. The theorem claims
convexity of `t ↦ log K(P exp(tH))` for positive definite `P` and Hermitian `H`.
Its reduction to the identity basepoint reverses the order of the factors:
absorbing `P` into the realization gives `exp(tH) P`.

The checked counterexample is the minimal two-state SISO realization

```
A = diag(1, -1),  B = (2, -2)^T,  C = (1, -1),
P = [[2, 1], [1, 2]],  H = diag(1, -1).
```

Lean proves minimality, positive definiteness of `P`, Hermiticity of `H`,
invertibility of the entire gauge path, and positivity of its energy. The
explicit diagonal path is identified with the actual matrix exponential.
At three equally spaced times the exact energies are:

| Time | `K(P exp(tH))` |
| --- | ---: |
| `log 2` | `2353/36` |
| `2 log 2` | `44377/144` |
| `3 log 2` | `745273/576` |

The square of the middle energy is strictly greater than the product of the
endpoint energies. Monotonicity of the logarithm then gives the strict reverse
of the midpoint convexity inequality. The final statement is
`Nonconvexity.source_right_exponential_counterexample`, using the literal
source energy `||M A M⁻¹||² + ||M B||² + ||C M⁻¹||²`.

The displayed positive-congruence path formulation also fails. Put
`v' = P⁻¹ · v` and `Q(t) = P exp(tH) P`. Lean proves that `v'` is minimal,
every `Q(t)` is positive definite, and its energy on `v'` equals the same
counterexample energy. This is
`Nonconvexity.source_polar_congruence_counterexample`. This theorem checks the
displayed matrix-path formulation; a full Riemannian manifold construction
is not assumed or supplied by it.

The valid identity-basepoint result is proved in all state and port dimensions.
`Realization.exponential_energy_positive_sum` supplies the actual finite sum
of exponentials with nonnegative coefficients and at least one positive
coefficient for every nonzero realization. A checked derivative computation
and weighted Cauchy–Schwarz inequality prove logarithmic convexity.
`Realization.convexOn_log_left_exponential_energy` then proves the corrected
general-basepoint statement `t ↦ log K(exp(tH) g)` for every invertible `g`.
`Realization.left_exponential_gram` identifies its Gram matrix as
`gᴴ exp(2tH) g`, distinguishing the Gram coordinate from the positive polar
factor used in the refuted statement.

The existence proof for balanced global minima is unaffected: it uses
closedness and compactness. Unitary uniqueness on minimal fibers is now proved
independently by the defect identity described below. The source's native
Helmke–Moore global flow convergence is now independently proved in
`HelmkeBalancing`: global existence and uniqueness, compact orbit-energy
confinement and integrable velocity give a balanced global-minimum limit in
all state and port dimensions. This retains unitary ambiguity and does not
use the refuted convexity assertion. Discrete Newton remains an obligation.

## Uniqueness requires a gauge convention

Source: reference notes Corollary 3.10, printed page 7. The text speaks both
about a transfer fiber and about the positive-definite gauge chart.
Literal uniqueness of realizations on a fiber is false: `(A,B,C)=(0,1,1)`
and `(0,-1,-1)` are distinct minimal one-state realizations with the same
rational transfer and zero moment. Both satisfy the actual gauge-energy
criticality condition. Lean checks this in
`Realization.distinct_balanced_minimal_same_transfer` and
`Realization.distinct_critical_minimal_same_transfer`.

The precise uniqueness theorem is now proved in all state and port dimensions.
`Realization.balanced_transfer_fiber_unique_unitary` constructs the unique
unitary gauge between any two balanced representatives on a minimal fiber.
The proof uses a Frobenius sum-of-squares identity for intertwining defects:
at zero moment an intertwiner's adjoint also intertwines. Controllability then
forces its Gram matrix to equal the identity. This argument does not use the
refuted convexity assertion.

Together with the previously constructed global minimizer, this proves that
every balanced minimal realization is a global energy minimizer on its entire
rational-transfer fiber. Actual gauge-energy criticality, moment vanishing,
and global minimizing behavior are equivalent there. The balanced fiber is
also proved compact and equal to a free unitary orbit.

With a starting realization fixed, literal uniqueness does hold for the
positive definite gauge. The positive polar factor is constructed from the
positive square root of `gᴴg`, and equality of positive squares gives uniqueness.
`PositiveGaugeCritical` quantifies actual differentiable curves inside the
positive cone. Positive congruence curves and a positive weighted Frobenius
pairing prove its equivalence to moment vanishing. Thus
`Realization.existsUnique_positive_chart_critical_gauge` and
`Realization.existsUnique_positive_chart_minimizer` establish the source's
critical-point and minimum claims in this chart, including the restriction
of the domain. Positive matrices are represented by matrix units; positive
definiteness itself supplies invertibility.

The subsequent local geometry proofs construct mutually smooth defining charts
for the balanced minimal locus, with common real model dimension
`n² + 2n(m+p)`, and identify its actual curve velocities with the moment kernel.
The positive-gauge and compactness arguments alone did not establish this;
the new proof also uses minimal-locus openness and the implicit function theorem.
These charts now form a bundled manifold on the actual subset with its inherited
topology. Its smooth inclusion has an injective manifold derivative identifying
the tangent space with the moment kernel. Actual unitary-orbit velocities and
the corresponding horizontal tangent spaces are also checked. The smooth
transfer quotient is now constructed. Its independent rational-transfer
stratum/topology identification, the nonminimal closed-orbit converse, and
global convergence of an algorithm remain unfinished.

## Continuous-time balance conservation does not extend to finite Euler steps

Sources: `NOTEBOOK.md:172`, `RESULTS.md:54,348-349`, and reference notes
Theorems 1.3 and 2.1. The notebook explicitly qualifies the gradient-flow
statement as continuous time. That statement is proved and remains valid.
The correction here concerns an extrapolation to preservation of balance
by a finite unprojected Euler step; it is not a refutation of the flow theorem.

For an actual Frobenius gradient `G` of a differentiable gauge-invariant loss,
Lean proves the exact all-dimension identity

```
mu(v - eta G) = mu(v) + eta^2 mu(G).
```

There is no omitted remainder. The linear term vanishes by gauge invariance.
Consequently, at a balanced point a nonzero real step stays balanced exactly
when `mu(G) = 0`. The declarations are
`Realization.invariant_gradient_eulerStep_moment` and
`Realization.invariant_gradient_eulerStep_balanced_iff`.

An explicit two-state SISO witness uses `A = diag(i,1)`, `B = (1,1)^T`,
`C = B^T`, and `L = Re(C A B)`. This loss is globally analytic, gauge invariant,
and is the pullback of a smooth quotient Markov loss. Its actual Frechet
Frobenius gradient is `GA = ones`, `GB = (-i,1)^T`, `GC = GB^T`.
The gradient moment is `[[0,-2i],[2i,0]]`, so every nonzero Euler step is
unbalanced. Every real step nevertheless remains transpose symmetric and
minimal: its finite reachability determinant has imaginary part
`-1 + 2 eta - 3 eta^2 < 0`, and transpose duality gives observability.
The exact loss after the step is `1 - 8 eta + 5 eta^2`, strictly below its
initial value `1` whenever `0 < eta <= 1`. Thus arbitrarily small
loss-decreasing steps can fail to preserve balance.

`EulerCounterexample.finite_step_balance_counterexample` and
`EulerCounterexample.arbitrarily_small_unbalanced_steps` check the full
witness, including the derivative, minimality, balance defect and loss decrease.
This upgrades the preceding exact-rational discovery calculation to a Lean
proof. It is recorded as the derived audit result `A.euler.momentdefect`;
no original source statement is silently replaced or marked false.

The gauge-only preconditioner observation is also checked: applying any
complex-linear map to `T*G` gives zero, as does applying the inverse orbit
operator, and horizontal projection fixes `G`. These are the three results
in `GradientVerticalCorrection.lean`. The stronger loss-dependence necessity
sentence is refuted by the fixed operator below. The band-restricted optimizer
and a fixed-base local quotient-step comparison are resolved below. The
interpretation of complete unrestricted finite training trajectories remains
in `A.naturalgradient`. Loss of balance alone does not compare all possible
quotient retractions.

## Loss dependence is not necessary to change quotient descent

Source: `NOTEBOOK.md:172`, final sentence, also motivating the optimizer
remarks in `RESULTS.md:348-349`. The source says a different method needs a
loss-dependent preconditioner. Here “different” is given a precise and stronger
comparison than unequal update vectors: the actual quotient descent direction
cannot be obtained by any real rescaling of the ordinary quotient gradient.
This addresses direction, not an empirical speed or convergence-rate claim.

For one-state SISO realizations, define the fixed real-linear ambient operator

```
P(dA,dB,dC) = (Re(dA) + 2 i Im(dA), dB, dC).
```

Its definition has no loss or base-point argument. Lean proves self-adjointness
and strict positivity for the real Frobenius pairing, and bijectivity. It
commutes with every one-state gauge change and leaves the orbit adjoint
unchanged at every one-state realization, so it preserves horizontal directions.

Take `v=(A,B,C)=(0,1,1)` and the nonnegative squared Markov-error loss
`L=|CAB+(1+i)/2|^2`. The realization is minimal and balanced. The loss is
globally analytic and gauge invariant and descends to a smooth loss on the
original quotient. Its actual real Frechet gradient is `G=(1+i,0,0)`, while
`PG=(1+2i,0,0)`. A general ambient-loss theorem identifies the projection of G
with the constructed quotient-metric gradient. Applying the actual quotient
Markov differential proves that `Dpi(PG)` is not a real scalar multiple of
that gradient. The universal rescaling assertion, even restricted to positive,
self-adjoint, bijective, gauge-compatible, horizontal-preserving operators,
is explicitly negated by `PreconditionerCounterexample.loss_independent_rescaling_claim_false`.

The preconditioned finite step is exactly `(-eta(1+2i),1,1)`. It remains
minimal and balanced for every real eta, and its loss is exactly
`1/2 - 3 eta + 5 eta^2`, strictly below its starting value `1/2` for every
`0 < eta <= 1/2`. Thus the changed direction supplies actual decreasing steps,
not just a distinct tangent vector.

The corrected distinction is that linear corrections applied to the zero
gauge coefficient `T*G` vanish, while fixed positive operators that act
nontrivially on horizontal directions can change quotient descent. The new
record `A.preconditioner.necessity` preserves the original sentence and documents
this interpretation and its checked refutation. At that milestone the broader
parent record `A.naturalgradient` remained partial because later unrestricted
iterates could have unbalanced representatives, outside the balanced
gradient-projection theorem. The following sections resolve the banded and
unrestricted finite-direction interpretations and supply the local-step correction.

## The banded source direction is not the quotient natural gradient

Source: `RESULTS.md:54,343-349` and
`scripts/scale_banded.py:37-53,74-76,85,92-98`. The universal interpretation of
the natural-gradient assertion in this banded-optimizer context is false.
This concerns exact mathematical directions, not the measured benchmark seeds
or convergence speed. Record `A.banded.naturalgradient` preserves that scope.

Take `A=diag(i/4,1/4,1/2)`, `B=(1,1,1)^T`, and `C=B^T`. Lean proves balance
and minimality, using a reachability determinant with real part `1/64`.
The fitting target matches all Markov data except at `k=1`, where it is
`(1+i)/4`. For every finite horizon `K>1`, the actual real Frobenius gradient
has state block equal to the all-ones matrix and port blocks
`(-i/4,1/4,1/2)`.

The orthogonal band projection deletes state entries `(0,2)` and `(2,0)`.
The checked packed reverse loop returns half this projected gradient, exactly
matching the source's stored arrays and Wirtinger convention. Both full and
band-projected gradients give zeroth Markov variation `3/2-i/2`, but their
first variations are respectively `39/4` and `31/4`. The actual quotient
Markov chain rule therefore rules out every real proportionality factor.
The source half-gradient also has moment-variation entry `(0,2)=-i/4`.

`BandedGradient.banded_natural_gradient_claim_false` negates the universal
source-direction assertion at its actual `K=2N` horizon using `N=3`, `K=6`.
The finite fitting loss is proved smooth on the actual quotient, and its
pullback and full-gradient projection are checked. The corrected statement
is that the source computes the restricted parameter derivative, as proved
in `BandedGradient.band_fitting_gradient`; this does not identify that
direction with the natural gradient of the original quotient metric.

## A valid fixed-base local quotient step

This is a derived correction to finite-step readings of `NOTEBOOK.md:172`
and `RESULTS.md:54,348-349`, recorded as `A.quotient.localstep`.

For a fixed minimal realization `v`, add the checked horizontal lift of a
quotient tangent vector to its ambient coordinates, then project through the
existing minimal-locus chart. The preimage of the chart target gives an open
domain containing zero. Lean proves that the resulting map `R_v` is smooth
on that domain, `R_v(0)=pi(v)`, and its actual real derivative at zero is the
identity on the quotient tangent space.

At a balanced representative, the horizontal lift of the actual quotient
gradient equals the ambient Frobenius gradient. Consequently every sufficiently
small unrestricted Euler step is still minimal and satisfies
`pi(v-eta G)=R_v(-eta grad_g E)`. The final theorem
`LocalQuotientStep.eventually_gradient_step_retraction` includes both
minimality and this quotient-point equality in all finite SISO/MIMO dimensions.

The construction is local at a fixed representative. It does not prove a
globally smooth family on the whole quotient tangent bundle, preservation
of balance by the updated realization, or equivalence of later unbalanced
training steps. Those distinctions retain the valid local statement without
asserting a complete discrete natural-gradient algorithm.

## The unrestricted finite-step extrapolation fails in MIMO

Record `A.euler.quotientdirection` isolates the all-dimension extrapolation of
`NOTEBOOK.md:172` and `RESULTS.md:54,337-349`. The source benchmark discussion is
SISO; this derived MIMO audit does not claim to reproduce or refute one of its
particular runs. The subsequent independent SISO refutation is described below.

Set `c=sqrt(60)` and start with `A=0`, `B=C=I` in two state, input and output
dimensions. The finite fitting target is `I` at index zero, `-(c+1)E01` at
index one, and zero afterwards. For every horizon greater than one, the
actual initial real gradient is `(2(c+1)E01,0,0)`. The positive step
`eta=c/(2(c+1))<1/2` reaches `A=-cE01`, with identity ports, and decreases
the full loss from `(c+1)^2` to `1`. Both realizations are minimal; the
start is balanced and the new representative is unbalanced.

The explicit gauge `diag(1/2,2)` gives a balanced representative of the same
actual quotient point. Lean checks both actual gradients and their Markov
variations. Equality of their projected directions up to a real scalar would
force the scalar to be four from the zeroth variation, whereas the first
variations are respectively 242 and 92. The actual quotient Markov chain rule
therefore rules out every real rescaling. The explicit universal proposition
`UnbalancedGradient.UnrestrictedEulerGradientClaim` is refuted at horizon four.

The continuous-time theorem and the fixed-base local step remain valid. The
new counterexample identifies the failure of the next gradient at the
unbalanced representative, which is a separate question from whether the
first projected finite step has a local retraction interpretation.

## The next unrestricted SISO source direction can also differ

Record `A.siso.naturalgradient` audits the unrestricted finite-step reading of
`RESULTS.md:54,337-349`. The continuous-time qualification in `NOTEBOOK.md:172`
is valid. The exact dense routine is `scripts/scale_sym.py:20-36` and accepts
an arbitrary horizon through `len(h)`. The witness below uses `N=2`, `K=4`.
The benchmark harness at line 60 chooses `K=4N`; this example does not claim
to reproduce its target distribution, backtracking choices or recorded seeds.

Start with `A=diag(1/2+7i/36,1/2-7i/36)` and `B=C^T=(1/4,1/4)^T`. The
four fitting targets are `1/8`, `-2047/16`, `275/10368` and `59/6912`.
The real gradient has all state entries 16 and port entries `32-112i/9`
and `32+112i/9`. A real-gradient step of `1/64`, equivalently a source
half-gradient step of `1/32`, reaches

```
A = [[1/4+7i/36, -1/4], [-1/4, 1/4-7i/36]],
B = C^T = (-1/4+7i/36, -1/4-7i/36)^T.
```

Both points are minimal. The start is balanced and the new point is not.
The full fitting loss decreases from `16384` to
`46175956643156069/2821109907456`. The checked invertible gauge
`[[5/4,3i/4],[-3i/4,5/4]]` balances the new representative without changing
its actual quotient point.

Explicit finite Krylov identities and the proved dense adjoint identify the
actual gradients at all three representatives. Their zeroth and first Markov
variations rule out every real proportionality factor between the next
unbalanced direction and the quotient gradient. The actual quotient chain
rule, balanced gradient-projection theorem and source half-gradient convention
are all used. `SISOTraining.siso_source_euler_gradient_claim_false` negates
the universal routine-level proposition with its horizon explicit.

The original continuous-time parent statement and its requested finite-step
audits are thereby resolved. The first-step local quotient interpretation
remains valid; it does not imply equality of subsequent unbalanced directions.
No optimizer-performance or convergence conclusion is inferred.

## The source CG loop needs a nonzero initial gradient

Source: `scripts/scale_gn.py:51-67`; record `A.gaussnewton`. The inventory's
original statement already qualifies the recurrence by nonzero denominators.
The checked source loop now proves why that qualification is necessary.

The loop sets `res=p=-g` and `rr=Re<p,p>`, then evaluates
`alpha=rr/Re<p,Hp>` before testing the new residual. If it is entered with
`g=0`, its first denominator is zero. Zero fitting residual gives `g=0`, as
proved by `GaussNewton.sourceAdjoint_zero` and
`GaussNewton.source_zero_residual_denominator`. This boundary is not an
assertion that any recorded benchmark actually reached that branch.

For positive damping and nonzero initial gradient, Lean proves that all
executed divisions are safe, the returned residual is exactly `-g-Hx`, the
step count respects the cap, and a reported stop satisfies the source's
strict threshold `1e-6*Re<g,g>`. Each running step minimizes the quadratic on
its search line; a nonempty run decreases the linearized fitting model.
Both source damping branches preserve positivity. These results do not imply
tolerance attainment within the cap, decrease of the original nonlinear loss
without its acceptance check, or the claimed operation costs. The source
implementation and its measurements are preserved.

## The symmetric routine uses the ordinary independent-parameter metric

Source: `scripts/scale_sym.py:39-52,79,103-105`. This clarifies the initial
inventory phrase “correct induced parameter metric” in `A.symmetric.gradient`;
the source gradient formula itself is correct with its documented pairing.
The original inventory wording and source evidence remain preserved.

For the embedding `(A,B) -> (A,B,B^T)`, Lean proves that the ambient complex
Frobenius pairing pulls back to

```
F_A(dA,eA) + 2 F_B(dB,eB).
```

The source instead checks the actual loss derivative using the unweighted
parameter pairing `F_A + F_B`. At a symmetric realization, if the full
realization Wirtinger half-gradient is `(G_A,G_B,G_B^T)`, the source parameter
half-gradient is `(G_A,2 G_B)`. For the ambient-induced metric it is
`(G_A,G_B)`. Both identities are checked against the actual real Frechet
derivative in `SymmetricGradient.fitLoss_fderiv_apply` and
`SymmetricGradient.fitLoss_fderiv_induced_metric`; neither metric is silently
substituted for the other. The usual extra factor two converting a Wirtinger
half-gradient to a real gradient is retained in both statements.

The backward-array identity, forward-only convolution, exact symmetrization,
and finite update are also proved. Symmetry of unrestricted gradients follows
from derivative uniqueness and the transpose isometry. Continuous-flow
invariance additionally uses a proved smooth gradient field and ODE uniqueness;
pointwise tangency alone is not used as a substitute for that argument.

## Diagonal Gamma does not annihilate the full master equation

Source: reference notes p6, Theorem 3.7; record `N.master.diagonal`.
The pole contribution vanishes for a diagonal positive Gamma, but the port
obstruction `Gamma*B*Bᴴ*Gamma-Cᴴ*C` remains. Lean proves this identity in
arbitrary finite state and port dimensions.

For a minimal normalized SISO example, take `A=diag(0,1)`, `B=(1,1)^T`,
`C=(1,-1)`, `T=I`, and `Gamma=I`. Both modal port magnitudes are one, both
residues are nonzero, and Gamma is positive definite. The full source matrix
is `[[0,2],[2,0]]`, so it does not vanish. The bundled theorem
`Master.Counterexample.diagonal_master_counterexample` verifies these
hypotheses together. No unproved variational interpretation is needed to
evaluate the displayed expression.

The same source sentence has a valid torus conclusion: at positive diagonal
`Gamma=diag(rho)`, the corrected indexed dagger equation is equivalent to
`|t_i|^2=rho_i`. It is retained and proved as `N.master.diagonal.torus`,
including the source's normalized row/column factors and all port dimensions.
This algebraic reduction is distinct from the general Wirtinger derivative.
That derivative is now proved separately in `ProfileStationarity`, using the
native real derivative and the source's corrected inverse-Gram indices.

The adjacent p6 equation-count and phase-gauge rank-deficiency assertion is
now separately recorded as unresolved `N.master.n2.rank`. Its proof requires
an actual real equation map and phase action, distinguishing redundant
equations from the kernel of the derivative. The proved two-state pole
matrix identity alone does not establish that rank assertion.

`ProfilePhaseAudit` now checks a further distinction. Starting from that same
normalized minimal opposite-residue example, take
`t(s)=((1-s^2+2is)/(1+s^2),1)` with `Gamma=I`. The profile energy and actual
rational transfer are constant, and dagger holds for every real `s`.
The upper-right master entry is twice the conjugate of the first phase;
its derivative at zero is `-4i`, not zero. The base point is not a master
solution. Thus phase invariance of energy does not justify treating every
master residual as constant along phase orbits away from solutions. This
does not determine the full eight-by-six real Jacobian rank or refute a
stationary-point version of the source assertion; that obligation remains open.

## The diagonal spectral profile does not cover repeated-pole fibers

Source: reference notes printed p4, section 3, and p5, Theorem 3.6. Section 3
introduces the coordinates for simple eigenvalues; Theorem 3.6 then describes
the profiled energy as exact at every point of the transfer space. The simple
eigenvalue restriction is necessary for the stated diagonal spectral profile.

An independently checked example has
`A=[[0,1],[0,0]]`, `B=(0,1)^T`, `C=(1,0)`. Its realization is minimal and its
actual rational transfer is `1/X^2`. Lean proves that no two-state realization
with the same transfer has diagonal A. The proof uses `A^2=0`, `A!=0`, and
the checked unique-gauge theorem on the entire minimal transfer fiber. A
diagonal matrix with square zero is zero, which contradicts similarity to A.
The checked balancing-existence theorem also produces a balanced minimal
representative of this transfer; it still has no diagonal spectral profile.

The unqualified extension of the displayed diagonal formula to the whole
transfer space is therefore refuted. Its simple-spectrum interpretation retains
the energy and quotient results already proved. The full minimal-fiber/positive-Gram
description in `ProfileFiber` does apply to this example, since it allows
arbitrary A. Normalized rank-one residue construction and the actual minimal
source realization are proved separately in `RankOneFactors`, `ModalMinimality`
and `ModalSource`. The five spectral modules now construct the local complex
chart and its smooth inverse on open domains. Polynomial/rational residue maps
are mutual inverses on nonzero-entry patches with the inherited matrix topology.
Distinct eigenvectors construct the diagonalizing gauge, so the chart covers
every minimal simple-spectrum realization in all finite state and port dimensions.
The corrected profile statement is now discharged as `N.profile`; the local
chart is discharged as `N.spectral.chart`.

The precise chart hypothesis is the source's simple-eigenvalue condition, expressed
by `n` distinct eigenvalues of A. Mere simple transfer poles need not give rank-one
residues for MIMO systems with repeated state eigenvalues. The original inventory
shorthand and statement remain preserved, with this interpretation explicit.
The source defines `Sigma` as the minimal-triple quotient on printed page 2;
the chart uses its already proved quotient topology. The old broad dimension
dependency is preserved in the history and refined to the proved quotient-manifold
component. The independently stated rational-function-stratum identification
remains unchanged and unresolved as `N.setup.dimension`.

The nine-declaration counterexample is archived as
`/tmp/kempf-ness-jordan-profile-checked-v1.lean` with matching metadata. Its two
printed axiom sets are permitted. All nine declarations are now integrated in
`ProfileScope`, mapped to the refuted `N.profile.global` interpretation, and
included in the completed 219-module audit and current counts. The original parent
statement, source evidence and hypothesis record remain preserved in the inventory.

## Torus stationarity does not force the balanced Gram determinant

Source: `NOTEBOOK.md:60` (G8) and `scripts/t1_g8_torus.py`. The source already
rejects this implication numerically. `TorusDeterminant` now proves that
negative claim with exact arithmetic; the full balanced determinant theorem
remains valid.

Take poles 1,2, residues 8/5,8/5 and eigenframe
`g=[[1,3/5],[0,4/5]]`. The canonical SISO realization is minimal, and its
actual rational transfer is `(8/5)/(X-1)+(8/5)/(X-2)`. Its Gram matrix is
`Gamma=g* g=[[1,3/5],[3/5,1]]`, positive definite with unit diagonal.
The literal source torus equations hold at `t=(1,1)`, and the actual real
profile derivative there is zero. Nevertheless `det(Gamma)=16/25`, whereas
`prod |R_i|=64/25`.

The example satisfies a stronger property than stationarity. The source
script's energy `W(t)=1* (T* Gamma T) 1 + R (T* Gamma T)^(-1) R*` is formally
identified with the actual port-only gauge energy and attains a global minimum
at `t=(1,1)` among all nonzero complex torus coordinates. A balanced port-only
realization proves this minimum without numerical optimization. The original
distinct-pole realization at this Gram is proved not to be fully balanced.

The bundled theorem `torus_minimum_counterexample` retains the original
minimality, distinct poles, nonzero residues, positive normalized Gram,
native derivative zero, global torus minimum and determinant mismatch.
The source record `E.torusinsufficient` is proved; the separately stated
universal `TorusDeterminantClaim` is refuted.

## MIMO residue coordinates require a specified Jacobian

Source: `RESULTS.md:320-328`, Theorem 6. The source states the same
Vandermonde-only determinant identity for SISO and equal-port MIMO, in
pole/residue coordinates, but its displayed diagonal-frame argument is SISO.
MIMO rank-one residue entries satisfy relations and need a choice of
independent coordinates. `R.frame.mimo` records the actual-entry interpretation.

`MIMOFrame` through `MIMOFrameJacobian` give a checked minimal balanced
one-state example with two inputs and outputs: A=0, B=[2,0], C=[2;0]. Its
single pole is simple and its residue matrix is [[4,0],[0,0]]. On R00 != 0,
use coordinates (lambda,a,b,c)=(lambda,R00,R01,R10). The remaining entry is
R11=cb/a. The actual realization family is A=[lambda], B=[2,2b/a],
C=[a/2;c/2], with rational transfer R/(X-lambda).

Lean proves minimality, balance, the native coordinate derivatives, a
bijective map onto the actual quotient tangent space, and a smooth local
quotient chart with smooth inverse. Its full horizontal Gram matrix is
diag(1,1/8,1/4,1/4). The actual quotient metric has this real pairing, and
its complex Gram determinant is 1/128. The native orbit Gram determinant
is 8, giving product 1/16, whereas the single-pole Vandermonde term is 1.
Thus the unqualified residue-entry version is false even in this dimension.

The coordinate dependence is also proved. The normalized-factor chart
(lambda,a,b/a,c) is another actual smooth quotient chart. At the same point
its native metric Gram is diag(1,1/8,4,1/4), its determinant is 1/8 and the
orbit/metric product is 1. The map back to residue entries is
(lambda,a,u,c) -> (lambda,a,au,c); its native derivative at (0,4,0,0) is
diag(1,1,4,1). Its determinant is 4 and the metric determinants differ by
the squared Jacobian norm 16, exactly as checked in Lean.

This refutes the coordinate-unspecified entry formula and identifies the
missing coordinate distinction. It does not refute every possible formula
in normalized factor coordinates, prove an all-dimensional replacement,
or refute the separate Ricci assertion. At that stage `R.frame.siso` and
`R.ricci.mimo` retained their unresolved status. The SISO determinant has
subsequently been proved in `SISOFrameComplete`, with its actual chart and
intrinsic metric; the MIMO Ricci assertion remains unresolved. The original
source and dependency history are preserved; no incorrect determinant
identity becomes an assumption.

## Other concerns remain obligations

MIMO curvature and coordinate consequences, Newton convergence, and numerical elimination/counting
arguments remain in the inventory. No unchecked correction to those claims
is used as an assumption in the current proofs.

The exact finite spring-energy content of PDF p11 Remark 6.3 is independently
proved in `ElasticFoundation`. The printed source Lhat is the actual Hessian
of the ground-and-pair spring energy and is positive definite. This resolves
`N.dictionary.elastic` without restoring the refuted identification with the
native quotient metric. The physical sheet analogy is not asserted as a PDE
model, and no uniform coefficient is inferred merely from freeness.

## Constant speed does not suffice for speed-bound equality

PDF p4 Proposition 2.4 omits a necessary equality condition. The loss drop
bounds squared path length divided by time, which in turn bounds squared
endpoint distance divided by time. Constant speed makes the first step
sharp. The second step also requires the path to minimize length.

`ConstantSpeedCounterexample` refutes the literal assertion on the actual
native quotient Sigma(1,1,1). The smooth quotient loss F(trace(A)), with
F(x+iy)=-y*tanh(x), has the unit-speed gradient trajectory represented by
A=[arsinh(t-1)+i*cosh(arsinh(t-1))], B=C=[1]. Its loss drops by two on [0,2],
while a straight chord in the same balanced minimal family has native length
2*arsinh(1)<2. The explicit quotient derivative, metric and gradient bridges
are proved, so this is a counterexample in the source geometry.

`SpeedEquality.gradient_equality_iff_constant_and_minimizing` proves the
replacement for all natural state and port dimensions: for the stated C1
native gradient trajectory, equality holds exactly when speed is constant
on the whole interval and its intrinsic pathELength equals the intrinsic
endpoint distance. No existence of minimizing geodesics or global completeness
is assumed. The source permits every smooth real loss; the counterexample
uses that scope. `N.speed.bound` remains proved. `N.speed.equality` is marked
corrected, with its original assertion, evidence and old obligation preserved.
