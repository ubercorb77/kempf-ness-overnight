# Formalization status

Whole-project status: **incomplete; goal active**.

The default target imports all 131 current modules. The current proof tree has
1,045 explicit theorems and 242 other declarations (1,287 declarations). The
four-module dependent build, integrated build and full axiom audit passed
for this increment.
These counts do not measure completed
source claims: many declarations are definitions or intermediate lemmas.

The inventory has 189 records, retaining all 173 initial records and all 188
records from the preceding milestone. Added
records make explicit the finite-beta counterclaim, gradient correction,
orbit-operator invertibility, actual gauge criticality, and corrected transfer
conservation, exponential-path convexity, and the exact transfer-differential
kernel needed by the quotient construction, openness of the minimal locus,
balanced local geometry, actual balanced manifold tangent geometry, reachable-frame
normalization, complex frame-slice charts and transitions, and the actual
complex gauge-quotient manifold with smooth projection and local sections,
its actual differential and pointwise horizontal tangent geometry, and the real
balanced projection with smooth local balanced sections and a jointly smooth
native horizontal projector. The existing quotient-metric record now also
has checked smooth metrics, submersion properties and uniqueness. The existing
quotient-gradient record now also has constructed gradients and the exact
trajectory equation for every smooth real loss. A new derived audit record
proves the exact finite Euler moment defect and an arbitrarily-small-step
counterexample to preservation of balance.
All 46 historical guess-log rows and 216 research-source
fingerprints are preserved. The inventory may expand as proof development
exposes missing subclaims.

| Status | Records |
| --- | ---: |
| Proved | 45 |
| Original claim refuted | 7 |
| Corrected statement proved | 2 |
| Partially proved | 12 |
| Unproved | 110 |
| Explicitly open conjectures | 10 |
| Empirical records | 3 |

## Checked coverage

- The arbitrary-dimension moment/commutator identity, the reciprocal-port rank
  bound `2m`, and the forward Calogero–Moser construction. Its entries are unique
  within a fixed diagonal chart.
- The orbit-adjoint pairing, transpose intertwining, decomposition of the
  skew-Hermitian real form, and vanishing of both mixed Gram blocks.
- The moment commutator obstruction to preserving Hermitian/skew-Hermitian
  matrices, and preservation on the zero-moment locus.
- Controllability implies gauge freeness and tangent injectivity. The Gram form
  is positive definite and the orbit operator is bijective. Invertibility is
  proved, not assumed.
- The actual tangent, adjoint and orbit operators have finite matrix encodings
  preserving the Frobenius pairings. The positive Gram square root is constructed;
  the normalized frame has `P*P = I`. Its product `PP*` is self-adjoint and
  idempotent, with range exactly the tangent image, and agrees with `T L^-1 T*`
  for the native orbit operator. This uses the corrected positive pairing.
- The horizontal projection lies in `ker(T*)`, is idempotent, is unchanged by
  a tangent shift, and minimizes Frobenius energy in that linear class. Its
  energy is the source Pythagorean subtraction and the inverse-L pairing
  expression, is nonnegative, and vanishes exactly on the tangent image.
  Both projections commute with unitary gauge changes, and projected energy
  is unitary invariant in all minimal SISO/MIMO dimensions.
- At a minimal realization, vanishing of all Markov variations forces the
  reachable-state variation to descend to a unique state endomorphism. Its
  actual gauge tangent equals the original variation. Both controllability
  and observability are used; the generator is constructed, not assumed.
- The rational transfer variation has a proved formal Laurent expansion whose
  coefficients are precisely the Markov variations. Its common denominator
  is the square of the characteristic polynomial. Evaluation off spectrum
  equals the actual analytic transfer derivative, and vanishing at every
  off-spectrum parameter implies vanishing of the rational matrix. Thus the
  actual transfer-variation kernel is exactly the gauge-tangent image.
- Equality of two transfer variations is equivalent to a gauge-tangent shift.
  Every variation has a unique lift in the adjoint kernel. The projected energy
  is strictly positive exactly for nonzero transfer variation, and is independent
  of arbitrary lifts and of the balanced minimal representative. The actual
  quotient manifold differential is now connected to these variations below;
  the smooth metric and its submersion interpretation are now proved below.
- The actual moment map on the ambient product is smooth, and its full real
  Frechet derivative is the native moment variation. At every controllable
  point its range is exactly all Hermitian matrices, with a constructed
  preimage for each one. At balanced points the derivative kernel decomposes
  into `ker(T*)` and skew-Hermitian gauge directions. The adjoint kernel is
  exactly the part of the derivative kernel real-orthogonal to all such
  gauge directions.
- Transpose exchanges controllability and observability without a reciprocity
  assumption. A fixed finite combination of reachable columns gives an identity
  frame at every controllable point; its nonzero determinant persists nearby.
  Controllability, observability and minimality are therefore open conditions.
- Reachable frames are complex smooth and transform by left multiplication under
  a gauge change. On an invertible-frame domain, normalization by the inverse
  frame is an actual complex smooth gauge change preserving minimality and the
  rational transfer. Equal normalized representatives are equivalent to equal
  transfers, so the identity-frame slice has an injective transfer map.
- The actual complex frame derivative sends a gauge tangent generated by `X` to
  `X F`. It is surjective at an identity frame, and its kernel has complex
  dimension `n(m+p)`. Complex defining charts and their inverses are constructed
  within the minimal invertible-frame domain. Restriction to first coordinate
  one gives a bundled complex manifold on each identity-frame slice, with
  inherited topology, smooth inclusion and that common model dimension.
- Normalization between two frame choices gives inverse homeomorphisms on their
  open overlaps. Both directions are complex smooth as maps into the slice
  manifolds.
- The actual general linear gauge action on the inherited minimal locus is
  bundled, and its orbit quotient carries the canonical quotient topology.
  The projection is open; the quotient is second countable. The continuous
  Markov map separates points, proving Hausdorffness. Normalization proves
  that each frame-slice projection is an open embedding, and their images
  cover the entire quotient.
- The complex frame charts descend through those open embeddings. Their
  transition maps are the actual complex smooth normalizations. They give
  a bundled complex manifold on the original quotient topology, with complex
  tangent dimension `n(m+p)` in arbitrary state and port dimensions.
- The projection from the open minimal manifold is complex smooth. The open
  frame-slice homeomorphisms have complex smooth inverses, providing local
  realization sections that preserve rational transfer. The quotient is
  equivalent to the realized rational-transfer range as a set, and each
  point-separating Markov coefficient is complex smooth. Identification with
  the separately specified rational-transfer stratum and its topology remains;
  continuous injectivity is not being counted as a topological embedding.
- The quotient differential is the actual complex manifold derivative of the
  original projection. Its Markov chain rule gives the native transfer
  variations. Its kernel is exactly the gauge-tangent image, with dimension
  `n²`; differentiating the local realization sections proves surjectivity
  at every minimal representative. The quotient Markov differentials jointly
  separate actual tangent vectors.
- Every actual quotient tangent has a unique lift in `ker(T*)`. The lift is
  complex linear and continuous, giving a pointwise continuous linear
  equivalence with that horizontal space of dimension `n(m+p)`. Equality of
  quotient tangents at a common base, including across different minimal
  representatives, is equivalent to equality of rational transfer variations.
- The horizontal energy on actual quotient tangents is positive exactly on
  nonzero vectors, satisfies the source projection and inverse-operator
  formulas, and is independent of the balanced minimal representative.
  Smooth dependence in actual tangent-bundle charts and the bundled metric
  are now proved using the local balanced sections below.
- The original complex quotient charts also give its underlying real manifold.
  The actual real quotient derivative is the complex derivative restricted to
  real scalars. The balanced projection is surjective and real smooth, and its
  actual derivative is that restricted map composed with the balanced inclusion
  derivative. It is onto, with real kernel dimension `n²`.
- The balanced projection's kernel is precisely the actual unitary-orbit
  velocities. Its real Frobenius orthogonal complement is `ker(T*)`; every
  quotient tangent has a unique horizontal balanced-manifold lift. On these
  horizontal vectors, ambient energy equals the checked quotient energy.
- The horizontal projector is jointly real smooth in the controllable base
  realization and the ambient variation. The proof uses the explicit
  `I - T(T* T)^(-1)T*` formula and smooth determinant/adjugate inversion, and
  proves that this expression equals the native horizontal projection.
- The inverse function theorem supplies a smooth balanced section on an open
  quotient neighborhood through every balanced representative. Its derivative
  is a right inverse to the actual balanced projection derivative; horizontal
  projection of this derivative gives the unique lift. These sections also
  prove that the balanced projection is an open quotient map to the original
  quotient topology. Their actual tangent maps now give smooth horizontal
  lifting over each open quotient neighborhood.
- The real Frobenius pairing is realized through a continuous linear equivalence
  to a separate Euclidean space, preserving the existing ambient norm and
  topology. Polarization proves independence of the full bilinear form from
  the chosen balanced representative. Smooth local lifts and actual tangent
  trivializations prove smoothness of the global bilinear section.
- Both the balanced manifold and the original quotient now have bundled smooth
  Riemannian metrics. Positivity and bounded metric unit balls are proved in
  their existing fiber topologies. The balanced metric is induced by the
  actual inclusion derivative. The quotient metric satisfies both source
  projection and inverse-operator formulas in all SISO/MIMO dimensions.
- The balanced projection is a Riemannian submersion: it is smooth and onto,
  its actual differential is onto, and the differential preserves the two
  metrics on the orthogonal complement of its exact unitary kernel. Horizontal
  lifts prove uniqueness among arbitrary bilinear-form fields satisfying the
  horizontal-isometry property, without an analyticity assumption. This completes
  `N.quotient.metric`; the independent transfer-stratum identification and
  the separately bundled global horizontal distribution remain obligations.
- Positive finite-dimensional metric duality constructs the quotient, ambient
  Frobenius and induced balanced gradients from actual differentials. Invertibility
  is proved, with no replacement of existing norms. The loss is defined on the
  open minimal locus; its local ambient-coordinate expression is differentiable
  and has exactly the constructed Frobenius gradient, without requiring a global
  extension to nonminimal realizations.
- The ambient loss gradient is horizontal and its actual quotient projection
  equals the quotient Riemannian gradient; horizontal lifting recovers it.
  The induced balanced-manifold gradient has the same native vector. Along a
  differentiable learning trajectory in the minimal locus the moment is constant
  on each convex time interval. A balanced initial point stays balanced, and the
  projected trajectory satisfies the exact negative-gradient equation for every
  smooth real quotient loss, in all finite SISO/MIMO dimensions. This completes
  `N.quotient.gradient`. Finite steps, band restrictions and preconditioner
  extrapolations remain in `A.naturalgradient`.
- The exact finite Euler moment formula is checked in all SISO/MIMO dimensions:
  for an actual Frobenius gradient of a differentiable gauge-invariant loss,
  `mu(v - eta G) = mu(v) + eta^2 mu(G)`. From a balanced point, a nonzero step
  stays balanced exactly when `mu(G) = 0`.
- An analytic Markov loss on a balanced minimal two-state SISO realization has
  an actual Frobenius gradient whose every nonzero Euler step is unbalanced.
  Every real step remains minimal and transpose symmetric; every positive
  step at most one strictly decreases the loss. Arbitrarily small such steps
  are constructed. The loss is the pullback of a smooth quotient loss. This
  proves `A.euler.momentdefect` and limits finite-step extrapolation; it does
  not refute the checked continuous-time theorem.
- Every complex-linear correction applied to the gauge coefficient `T*G`
  vanishes for an invariant-loss gradient. In particular the inverse orbit
  correction vanishes and horizontal projection fixes the gradient. This
  establishes the gauge-only preconditioner observation, while other
  preconditioners acting on horizontal directions remain a separate audit.
- The moment map takes values in the actual real Hermitian submodule and has a
  surjective derivative there. The implicit function theorem constructs local
  coordinates with moment as first component. Restriction to an open neighborhood
  where the coordinate derivative remains invertible gives a smooth inverse,
  and the source is restricted to minimal realizations. Balance is exactly
  first coordinate zero.
- Hermitian and skew-Hermitian matrices both have real dimension `n²`. The actual
  moment kernel has dimension `n² + 2n(m+p)`, and every local chart uses a common
  real model of that dimension. Every vector in that kernel is the velocity of
  a curve locally remaining balanced and minimal; conversely, every balanced
  curve velocity lies in the kernel.
- The charts now form a bundled smooth manifold on the actual balanced minimal
  subset with its inherited topology. Its inclusion is smooth, with injective
  manifold derivative whose image is exactly the moment kernel. A continuous
  linear equivalence identifies each manifold tangent space with that kernel.
  A map into this manifold is smooth exactly when its ambient inclusion is
  smooth; every fixed unitary gauge map is smooth.
- Matrix exponentiation realizes every skew-Hermitian generator as an actual
  unitary curve through the identity; differentiating the unitary identity
  proves the converse. On the actual balanced manifold tangent space, zero
  transfer variation is exactly being a unitary-orbit velocity, and the adjoint
  kernel is its real Frobenius orthogonal complement. Every rational transfer
  variation has a unique horizontal manifold tangent lift. The actual complex
  quotient differential now has the same native transfer-variation kernel.
  The balanced projection derivative is now identified with its real
  restriction. Smooth local balanced sections and a jointly smooth native
  horizontal projector are constructed. Their bundle-level identification
  remains an obligation; the smooth metric tensor and submersion are now proved.
- Equal Markov data determines a unique gauge transformation between minimal
  realizations. The state map is constructed from reachable states and
  observability. The Hankel map has rank equal to the minimal state dimension,
  which forces any same-dimension realization of those data to be minimal.
- The source transfer formula is defined over the rational-function field.
  Its equality is equivalent to equality of all Markov coefficients, proved
  through an injective Laurent expansion at infinity and an actual formal
  matrix geometric-series identity. Evaluation off spectrum agrees with the
  existing resolvent formula and every two-sided resolvent witness. Thus equal
  minimal rational transfers determine a unique gauge transformation.
- Every minimal gauge orbit is exactly its Markov fiber, hence is closed in the
  full ambient complex matrix product. This includes arbitrary input and output
  dimensions and does not assume the rational-transfer identification.
- Frobenius-energy sublevels are compact. Every closed gauge orbit has an actual
  global energy minimizer with zero moment and zero energy derivative along all
  differentiable gauge curves. Every minimal realization therefore has a minimal
  balanced global minimizer, minimizing over its entire rational-transfer fiber
  as well as its Markov fiber.
- A Frobenius defect identity shows that the adjoint of an intertwiner between
  balanced realizations also intertwines. Controllability forces its Gram matrix
  to be the identity. Balanced minimal realizations with the same rational
  transfer therefore differ by a unique unitary gauge, and every balanced
  minimal representative is a global energy minimizer on its whole fiber.
- The positive polar factor is constructed from a proved positive square root.
  For each minimal starting realization there is exactly one positive balancing
  gauge. Criticality defined by actual differentiable positive-definite paths
  is proved equivalent to zero moment, and the positive chart has a unique
  critical point and global minimizer. The distinct minimal scalar systems
  `(0,1,1)` and `(0,-1,-1)` refute literal uniqueness of representatives.
- The entire balanced minimal transfer fiber is compact and equals one orbit
  of the actual matrix unitary group. The unitary parametrization is injective,
  proving freeness. Together with the constructed manifold this proves the
  full smooth-locus and compact-free-fiber assertion in PDF Definition 1.2.
- Transpose sends the actual rational transfer to its transpose and preserves
  the reciprocal minimal fiber. For a balanced minimal reciprocal realization,
  the unique transpose intertwiner is both symmetric and unitary. SISO
  reciprocity follows automatically; all equal MIMO port dimensions are included.
- The required symmetric-unitary factorization is constructed from a common
  real orthonormal eigenbasis of the commuting real and imaginary parts and
  proved unit-norm scalar square roots. Its unitary gauge gives an actual
  complex-symmetric balanced minimal representative, with the original rational
  transfer and globally minimum energy over the entire transfer fiber.
- Any two symmetric balanced minimal representatives of the same transfer differ
  by a unique element of the actual real orthogonal group. Every symmetric
  representative is reconstructed from its real and imaginary parts, connecting
  it to the source real commutator equation in arbitrary equal port dimensions.
- Every balanced minimal SISO realization with simple Hermitian spectrum is
  unitarily equivalent to the explicit Calogero–Moser normal form. The spectrum
  hypothesis is imposed on the original `(A + Aᴴ)/2` and is proved equivalent
  to distinctness of its actual Hermitian eigenvalue list. The constructed
  normal form retains minimality and the original rational transfer.
- Two minimal simple-spectrum CM triples have equal rational transfers exactly
  when their coordinates differ by a signed permutation. The permutation
  reorders `x,y`; each sign acts simultaneously on the corresponding `u,v`.
  The proof constructs the permutation from an orthogonal gauge and proves
  that every allowed coordinate change is itself an actual orthogonal gauge.
  Smooth local coordinates, dimension and spectral-map rank remain separate.
- Taking the moment trace proves equality of the B and C Frobenius energies at
  every balanced realization. Its source residue-multiplier interpretation
  remains to be established.
- Frobenius-energy definiteness and unitary invariance; conjugate-linear duality,
  gauge equivariance, tangent norm equality, and equality of dual orbit operators
  at zero moment.
- The actual energy along `exp(tH)` for Hermitian `H` is a finite exponential
  sum with nonnegative coefficients. A nonzero realization gives at least one
  positive coefficient; checked derivatives and Cauchy–Schwarz prove logarithmic
  convexity. Unitary diagonalization makes this valid in arbitrary SISO/MIMO
  dimensions. The corrected general-basepoint path is `exp(tH) g`, and its
  Gram matrix is `gᴴ exp(2tH) g`.
- Exact minimal two-state SISO counterexamples refute the source's
  `P exp(tH)` convexity claim and its displayed positive-congruence path
  formulation. Positivity, minimality, the actual exponential bridge, and the
  strict reverse midpoint inequality are all checked.
- The corrected order-two scalar root, exact quartic equation, and unique global
  minimum of the reduced scalar energy. The root theorem uses the source pole
  and residue definitions and includes opposite residues.
- Actual gauge-action differentiation, the Hermitian-gauge energy derivative,
  and equivalence between zero moment and energy-criticality along all
  differentiable gauge curves. Curves realizing every matrix velocity are
  constructed; criticality is not defined by moment vanishing.
- Matrix-inverse differentiability from the adjugate formula, and the actual
  transfer derivative in all dimensions. The displayed Kirwan field has zero
  transfer derivative off spectrum; values are constant on convex time sets
  where the fixed parameter stays off spectrum.
- The actual Markov-parameter derivative, including its finite power-variation
  sum. Every gauge-direction flow conserves all Markov coefficients and its
  full rational transfer matrix on convex time sets, without a common
  off-spectrum restriction.
- The full real Frechet derivative of moment energy and its corrected negative
  gradient: twice the displayed Kirwan field. The source anticommutator moment
  evolution is proved for its displayed field.
- The Helmke generator equation, actual moment derivative `-2mu`, and both
  Gramian evolution equations. Gauge-invariant gradient learning has actual
  zero moment derivative and conserves the moment on every convex time set.
- Exact-arithmetic forward-state and output recurrences, and the forward tangent
  recurrence used by the scripts' Jacobian-vector product. Packed-band storage,
  the reverse adjoint, and floating-point behavior are not inferred from these
  mathematical recurrence proofs.
- Seven refuted source claims: the unrestricted finite-beta formula, gradient
  normalization, nonminimal/nonclosed equivalence, critical/minimal equivalence,
  negative Lie-algebra pairing, claimed Kirwan transfer motion, and general-polar
  log-convexity. See
  `CORRECTIONS.md` for exact counterexamples and corrections.

The Calogero–Moser constructor proves moment-map vanishing, not minimality of
arbitrary port data. The reduced scalar minimum has not been identified with
the global minimum over all realization gauges. The quotient metric proof
additionally uses the actual quotient, local balanced sections and tangent-bundle
calculus. Kinematic flow identities do not prove global flow existence or
convergence. These obligations remain visible.

## Remaining work

There are 122 unresolved asserted results or proposed corrections. The full
register is `REGISTER.md`; exact source locators, hypotheses, dependencies,
proof references and obligations are in `claims.json`. The ten source-designated
open conjectures still need precise Lean propositions; they are not axioms or
completed proofs. Empirical records retain their evidence limits.

The rational-transfer/Markov/orbit identification, existence of a balanced
global minimum on each minimal transfer fiber, and correctly ordered exponential
log-convexity are now proved. Unitary uniqueness, actual criticality in the
positive chart, compact free balanced fibers, the full reciprocal symmetric
realization theorem, and CM normal-form coverage with signed-permutation
uniqueness are also checked. The normalized projector and its actual projected
energy, tangent-shift and unitary invariance are now checked as well. The transfer
variation now has exactly the gauge-tangent kernel, with unique horizontal
lifts and energy independent of the balanced minimal representative. Minimality
is open, balanced defining charts are mutually smooth with a common model,
and the moment kernel is identified with actual balanced curve velocities.
The bundled balanced manifold and its actual horizontal and vertical tangent
spaces are now checked. Their frame slices descend to the actual Hausdorff,
second-countable complex gauge quotient of dimension `n(m+p)`, with smooth
projection and local realization sections. Its actual complex differential is
now proved surjective with exactly the gauge-tangent kernel; unique horizontal
lifts give a continuous linear equivalence at each quotient tangent space,
with positive energy independent of the balanced representative. The real
balanced projection derivative, its exact unitary kernel and smooth local
balanced sections are now checked, as is joint smoothness of the native
horizontal projector. The smooth Riemannian metrics, submersion and uniqueness
are now checked, as is the exact quotient-gradient evolution for every smooth
loss along balanced-start learning trajectories. The next dependencies include the independent rational-transfer
stratum/topology identification, the global smooth horizontal tangent-bundle
identification, the local smooth CM chart,
generic spectral-map rank, and the
geometric interpretation in Gram coordinates. The converse from a critical representative to a closed orbit,
and unitary uniqueness for nonminimal realizations, remain unproved.
Further dependencies include the symplectic/
Hamiltonian moment-map interpretation and the connection from the order-two
scalar minimum to the matrix realization problem. The reverse costate proof and packed-band algorithm
bridges remain unfinished.
Determinants, entropy, Ricci geometry, asymptotics,
degeneration, exact solution counts, Galois certificates and algorithmic
guarantees remain in scope. MIMO determinant-frame dimensions, global Newton convergence,
and numerical rank/count certificates remain unresolved audit concerns.

## Verification

`lake build KempfNess.EulerCounterexample KempfNess.GradientVerticalCorrection`
passed for all four new modules. The full `python3 scripts/verify.py` run is
in progress for 131 modules and 1,287 declarations. The preceding full audit
passed 127 modules and 1,247 declarations. All 131 previous report hashes matched
before integration, and all 127 earlier proof modules remain unchanged.
The 189-record dependency graph is acyclic, all modules are imported by the
default root, and all claim references exist. Every earlier source statement,
hypothesis, evidence level and historical notebook record is retained.
`A.naturalgradient` remains partial with its completed finite-step and gauge-only
correction subclaims recorded; one proved derived audit record,
`A.euler.momentdefect`, is added. No research file or raw output changed.
See `VERIFICATION.md`.
