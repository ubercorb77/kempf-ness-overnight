# Kempf–Ness formalization

This project targets all mathematical assertions in the reference notes and the
overnight research project. **The whole-project formalization is incomplete.**

`claims.json` is the initial source-to-proof inventory and dependency graph. It
also preserves every historical guess and source fingerprints. A record is an
obligation, not evidence that its statement is true. Ambiguities and corrections
remain visible; empirical observations and source-designated open conjectures
have separate statuses. Dependencies may expand as proofs expose missing steps.

The implementation uses Lean 4.22.0 and mathlib commit
`79e94a093aff4a60fb1b1f92d9681e407124c2ca`. The manifest pins transitive revisions.
The initial dependencies were copied from an existing matching local cache;
there were no downloads or modifications to that installation.

From this directory, run:

```sh
python3 scripts/verify.py
```

The runner checks source fingerprints and dependency revisions, builds every
module, and generates and checks an axiom audit for every explicit theorem and
definition, including the realization structure and proposition definitions.
It writes `reports/verification.json`. Its underlying Lean commands are:

```sh
lake build
lake env lean Audit.lean
```

On a machine without the pinned dependencies, obtaining them and their compiled
cache requires network access. Follow the applicable approval rules first.
After approval, use `lake exe cache get`, then the commands above. Preserve the
committed manifest instead of updating to different revisions.

`KempfNess.lean` imports every proof module. `Audit.lean` prints the axioms of all
explicit project declarations. Neither build success nor the number of
declarations establishes completion of the 189 inventory records. See
`STATUS.md` for coverage, `VERIFICATION.md` for command outcomes, and
`CORRECTIONS.md` for checked refutations and statement repairs.
`REGISTER.md` separately
lists open conjectures, empirical records, and unresolved mathematical claims.

The checked realization theory identifies equality of rational transfers with
equality of Markov data and constructs the unique gauge transformation on a
minimal fiber. It proves minimal orbits closed and produces a balanced global
energy minimizer on each entire minimal rational-transfer fiber. Rational
evaluation is connected to the resolvent formula off spectrum. Balanced
representatives are now proved unique up to a unitary gauge, and every balanced
minimal representative is a global minimum. The positive gauge chart has a
unique actual critical point and global minimizer. Balanced minimal fibers
are compact free unitary orbits. The actual balanced minimal subset now has a
bundled smooth manifold structure with its inherited topology and smooth ambient
inclusion. The complex quotient differential is now connected to native
transfer variations, and its real restriction is now identified with the
balanced projection derivative. The smooth quotient metric, submersion and
quotient-gradient equation are now proved below.

The reciprocal symmetric-realization theorem is also checked for all state
dimensions and all equal input/output dimensions. The proof constructs the
symmetric unitary factorization and produces a complex-symmetric balanced
minimal representative with globally minimum energy on its rational-transfer
fiber. Such representatives differ by a unique real orthogonal gauge. SISO is
included automatically.

The Calogero–Moser converse and signed-permutation uniqueness are now checked
for minimal balanced SISO systems in every state dimension. The simple-spectrum
condition concerns the original Hermitian part and is connected to its actual
eigenvalues. The normal form preserves minimality and rational transfer; two CM
triples give the same transfer exactly when they differ by the proved residual
action. Local smooth coordinates, dimension and generic spectral-map rank
remain unproved.

The normalized orbit projector is now constructed and connected to the native
tangent, adjoint and inverse orbit operator, using the corrected positive
Frobenius pairing. Its horizontal component minimizes energy over tangent
shifts; the source energy formulas, nonnegativity and unitary invariance are
checked in every state and port dimension. The moment map is smooth and its
actual real derivative maps onto all Hermitian matrices at controllable points.
The transfer-variation kernel is now proved to be exactly the tangent image:
zero Markov variations produce a unique state generator, and an injective
Laurent expansion connects them to the rational transfer variation. A squared
characteristic-polynomial denominator identifies the rational expression with
actual analytic transfer derivatives off spectrum. Horizontal lifts are unique,
and their energy is strictly positive for nonzero variations and independent
of the lift and balanced minimal representative.

Minimality is now proved open using finite reachability certificates and
transpose duality, in every state and port dimension. The Hermitian-valued
moment map has a surjective real derivative. Its local defining charts and
their inverses are smooth on open neighborhoods within the minimal locus,
and balance is exactly first coordinate zero. The common balanced model has
real dimension `n² + 2n(m+p)`. The manifold derivative of the inclusion is
injective and identifies the actual tangent space with the moment kernel.
Skew-Hermitian matrices are exactly the generators of actual unitary gauge
curves. In the balanced manifold tangent space, their velocities are exactly
the kernel of transfer variation, and their real Frobenius orthogonal complement
is the adjoint kernel. Every transfer variation has a unique horizontal manifold
tangent lift. Fixed unitary gauge maps are smooth. The actual complex quotient
differential now has the same native transfer-variation kernel. Its real
restriction gives the balanced projection derivative, which is onto and has
exactly the unitary-orbit velocities as its kernel. The smooth metrics and
submersion are now constructed below; the explicit global horizontal
subbundle identification remains unfinished.

The complex local pieces of that quotient are now constructed using reachable
frames. A frame transforms by left multiplication under gauge. Normalizing by
its inverse is a complex smooth gauge change on the invertibility domain and
separates minimal transfer fibers. The actual complex frame derivative is
surjective at an identity frame; its kernel has dimension `n(m+p)`. Complex
implicit-function charts give each identity-frame slice a bundled manifold
structure with that common model, its inherited topology, smooth inclusion and
injective transfer map. Changes of frame are inverse homeomorphisms on open
overlaps and are complex smooth into the corresponding slices.

The actual minimal gauge quotient is now a Hausdorff, second-countable complex
manifold of dimension `n(m+p)` with its canonical quotient topology. Its
projection is open, and the identity-frame slices embed openly and cover it.
Their compatible complex charts descend to the quotient. The projection from
minimal realizations is complex smooth; the inverse slice homeomorphisms give
complex smooth local realization sections preserving rational transfer.
Rational transfer identifies the quotient with the realized transfer range as
a set, and every point-separating Markov coefficient is complex smooth. The
independent rational-transfer stratum, its topology and the source's open-subset
identification remain obligations. A continuous injective Markov map alone
does not prove that topological identification.

The actual quotient projection derivative is now proved surjective with kernel
exactly the native gauge-tangent image. The Markov manifold chain rule connects
it to rational transfer variations, and differentiating local sections supplies
right inverses. Every actual quotient tangent has a unique horizontal lift,
giving a pointwise continuous complex linear equivalence with `ker(T*)` of
dimension `n(m+p)`. The horizontal energy satisfies both source formulas,
is strictly positive on nonzero tangents, and is independent of the balanced
representative. Smooth variation is now proved on the actual quotient tangent
bundle by differentiating local balanced sections and applying the native
horizontal projector.

The balanced projection is now a smooth surjective open quotient map to the
same original quotient topology. Its derivative is the real restriction of
the complex quotient differential composed with the actual balanced inclusion
derivative. The kernel has real dimension `n²`, and its real Frobenius
orthogonal complement is the adjoint kernel. Horizontal balanced tangent
vectors have exactly the checked quotient energy. The native horizontal
projector is jointly real smooth in the base and the variation, proved from
the inverse Gram-matrix formula. The inverse function theorem constructs
smooth local balanced sections through every balanced representative; their
derivatives are right inverses and horizontal projection gives the unique
lifts. These tangent maps now prove smooth local horizontal lifting.

The quotient bilinear form is defined using any balanced representative; its
full representative independence follows by polarization. Actual tangent
trivializations and smooth local vector fields prove that it is a smooth section
of the bilinear-form bundle. Both the quotient and the balanced manifold now
have mathlib `ContMDiffRiemannianMetric` values, with strict positivity and
bounded metric unit balls proved in the existing topology. The ambient
entrywise norm is preserved; a separate Euclidean realization supplies the
Frobenius pairing. The actual balanced projection is a Riemannian submersion,
and horizontal lifts prove uniqueness even among arbitrary bilinear-form
fields with the same horizontal-isometry property. Uniqueness does not require
analyticity or smoothness of the competing field. Its energy is
exactly both source projection formulas. The explicit global horizontal
subbundle and the independent rational-transfer stratum/topology remain open
formalization obligations.

The exact quotient-gradient evolution is now checked for every smooth real
loss and all finite SISO/MIMO dimensions. Positive metric duality constructs
the gradients from the actual differential; it does not assume their existence
or change the ambient norm. The loss lives on the open minimal locus, and its
local ambient-coordinate expression has exactly the stated Frobenius gradient.
The gradient is horizontal, projects to the quotient metric gradient, and agrees
with the induced balanced-manifold gradient. On each interval of a learning
trajectory, the moment is constant; a balanced start stays balanced and the
projected derivative is exactly minus the quotient gradient. This does not
assert global flow existence, convergence, or equality of finite optimization
steps. Those obligations remain separate.

Finite Euler steps are now separated from that continuous-time theorem by a
checked exact formula: their moment defect is `eta^2 mu(G)`. At a balanced
point a nonzero step stays balanced exactly when the gradient itself has
zero moment. An analytic two-state SISO Markov loss supplies a counterexample
with arbitrarily small positive loss-decreasing steps. Every real step remains
minimal and transpose symmetric, but every nonzero step is unbalanced.
The actual Frechet-gradient identity, reachability certificate, observability
and loss polynomial are all Lean-checked. Gauge-only linear corrections of
`T*G`, including the inverse orbit operator, vanish; the horizontal projector
fixes the gradient. These facts leave the broader discrete quotient algorithm,
band restriction and general preconditioner claims explicit in the register.

The actual exponential energy is now proved logarithmically convex along
`exp(tH) g` for Hermitian `H`, in all state and port dimensions. Exact minimal
two-state examples refute the source's reversed factor order and its displayed
positive-polar congruence-path claim. The corrections document records the
counterexamples and distinguishes polar factors from gauge Gram matrices.
