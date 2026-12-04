# Checked corrections and outstanding source issues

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
case is excluded. The beta-free reduced energy has the unique global scalar
minimum at this root; the realization-level identification remains unfinished.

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
independently by the defect identity described below. The source's global
flow/Newton convergence claims remain obligations; the corrected convexity
theorem does not by itself establish global Newton convergence.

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
in `GradientVerticalCorrection.lean`. They do not establish the stronger
notebook sentence that any different method must use a loss-dependent
preconditioner; a fixed positive operator on horizontal directions is a
separate possibility requiring audit. The band-restricted optimizer and
any precise discrete quotient update/retraction comparison also remain in
`A.naturalgradient`. Loss of balance alone does not compare all possible
quotient retractions.

## Other concerns remain obligations

MIMO determinant-frame dimensions, Newton convergence, and numerical elimination/counting
arguments remain in the inventory. No unchecked correction to those claims
is used as an assumption in the current proofs.
