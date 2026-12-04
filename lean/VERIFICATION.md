# Verification report

Run commands from `lean/` unless otherwise stated.

| Command or check | Outcome |
| --- | --- |
| `python3 scripts/verify.py` | Passed for 131 modules, 1,287 declarations and 189 claims |
| `lake build` | Passed for all 131 modules |
| `lake env lean Audit.lean` | Passed for 1,045 explicit theorems and 242 other declarations |
| `lake build KempfNess.RealMarkovLoss` | Initial new projection composition needed explicit real continuous-linear-map types; the corrected module passed in the dependent build |
| `lake build KempfNess.RealMarkovLoss KempfNess.EulerMoment` | Passed; an unused simplification argument was removed from the Euler coordinate identity |
| `lake build KempfNess.EulerCounterexample KempfNess.GradientVerticalCorrection` | Passed for all four new modules. Initial new example proofs needed explicit vector-matrix multiplication reduction, a qualified transpose name and two final ring identities; no increased elaboration limits remain |
| Python Euler inventory/source/dependency preflight | Passed: 131 modules, 1,287 declarations, all imports and references, acyclic 189-record graph; all 188 earlier source statements and evidence levels preserved, all 127 earlier proof modules and 216 research-source hashes unchanged |
| Read-only inspection of `../scripts/scale_banded.py` and exact Gaussian-rational band-mask discovery check | The script stores and updates only three state-matrix diagonals and documents the Wirtinger-gradient convention. The rational candidate calculation passed; its derivative and band-projection claims remain unproved in Lean and are excluded from accepted results |
| `lake env lean /tmp/kempf-ness-fixed-preconditioner-probe.lean` | Passed after replacing two unavailable numeric real/imaginary lemma names with checked normalization. This scratch helper is excluded from the default-target counts; the realization/quotient connection remains unproved |
| `lake build KempfNess.MetricDual` | Initial new proof needed an explicit outer linear map in the subtraction rewrite; corrected module passed in the dependent build |
| `lake build KempfNess.LossGradients` | Initial new proof needed explicit finite-dimensional model types for metric duality; corrected module passed, with no change to tangent or ambient norms |
| `lake build KempfNess.QuotientGradient KempfNess.MinimalLossCoordinates` | Initial new proofs needed explicit bilinear-form equality and reduction of the inherited coordinates; both corrected modules passed |
| `lake build KempfNess.QuotientGradientFlow` | Passed, including all five new modules. New trajectory proofs needed real-typed unit tangents, the smoothness notation scope, explicit inclusion derivative, and function reduction before the chain-rule rewrite. A comment was reworded so the declaration scanner would not mistake prose for a theorem; the final dependent build passed again |
| Python quotient-gradient inventory/source/dependency preflight | Passed: 127 default imports, 1,247 declarations, all references valid, graph acyclic, all 188 records and original statements retained, 216 research-source hashes unchanged, all 122 previously audited modules unchanged. Only the two gradient records changed |
| Python exact Gaussian-rational finite-step discovery check (`fractions.Fraction`) | Passed arithmetic assertions for the candidate below; this is discovery evidence only and is excluded from accepted Lean results |
| `lake build KempfNess.LocalHorizontalBundle` | Passed after an explicit coordinate rewrite; the actual local tangent bundle is the domain |
| `lake build KempfNess.TangentBundleLocalCalculus KempfNess.FrobeniusMetric` | Initial attempts needed explicit bundle arguments, the finite-product smoothness API, and real/complex inner-product reductions; both corrected modules passed in the final dependent build |
| `lake build KempfNess.QuotientLocalLift KempfNess.QuotientMetricForm` | Initial attempts needed explicit fiber/model types and rewriting the diagonal as energy; corrected modules passed in the final dependent build, including positivity, representative independence and bounded unit balls |
| `lake build KempfNess.SmoothBilinearField` | Passed after specifying the constant frame vector and selecting mathlib's existing nested Hom-bundle topology explicitly |
| `lake build KempfNess.QuotientRiemannianMetric KempfNess.BalancedRiemannianMetric` | Quotient metric passed. Balanced metric initially exhausted elaboration heartbeats; even a temporary 800,000 diagnostic limit failed. Explicit composition arguments fixed it, and the increased limit was removed |
| `lake build KempfNess.RiemannianSubmersion` | Passed, including all nine new modules, after the balanced smoothness repair and an explicit structure-field equality. Passed again after strengthening uniqueness to arbitrary bilinear-form fields |
| `lake env lean /tmp/kempf-ness-metric-uniqueness.lean` | Passed; this checked scratch proof was then integrated into the default target |
| `lake env lean /tmp/kempf-ness-metric-probe.lean` and `/tmp/kempf-ness-metric-instances.lean` | Scratch diagnostics reproduced nested Hom-bundle instance inference failure; explicit selection of the existing library topology elaborated. The second scratch example also needed a noncomputable annotation; no executable computation was required or retained |
| `lake env lean /tmp/kempf-ness-balanced-metric-diagnostic.lean` | Reproduced the timeout at the final composition step; explicit intermediate linear-map types fixed the final proof |
| Python inventory/source/dependency preflight | Initial bookkeeping assertions used an incorrect relative source root and then an incorrect ASCII-serialization assumption. Corrected checks passed: all 188 original claims and research provenance retained, all 113 earlier proof modules unchanged, graph acyclic, names/references/default imports complete. Only `N.quotient.metric` advances to proved |
| `lake build KempfNess.QuotientRealGeometry` and `lake build KempfNess.BalancedProjection` | Initial attempts needed explicit scalar-restriction domain/codomain types, reduction from derivatives within the universe, and the finite-dimensional complex import. Corrected modules passed in the dependent build |
| `lake build KempfNess.BalancedQuotientTangents KempfNess.SmoothMatrixInverse` | Matrix inversion and scalar restriction passed; the real quotient dimension needed an explicit finite-dimensional complex import, fixed in the following build |
| `lake build KempfNess.BalancedQuotientTangents KempfNess.HorizontalSmoothness` | Passed after explicit realization identification and rank-nullity normalization. An intermediate lift-identification proof exhausted default heartbeats; explicit map arguments fixed it without raising limits. The smoothness proof needed coordinate reductions and an explicit intermediate product map |
| `lake build KempfNess.SmoothLocalSections` | Initial attempt needed an explicit continuity consequence and function reduction in a neighborhood expression; the corrected inverse-function construction passed in the final dependent build |
| `lake build KempfNess.BalancedSections` | Passed, including all eight new modules. One intermediate step rewrote both sides of a lift identity; an explicit equality chain fixed the new proof |
| `lake build KempfNess.OpenManifoldCalculus` | Initial attempts needed explicit function reduction and the argument-free identity derivative lemma; corrected build passed |
| `lake build KempfNess.QuotientSubmersion` | Passed after explicit gauge-coordinate types and pointwise continuous-linear-map extensionality in the Markov chain rule; includes the actual quotient differential and exact kernel |
| `lake build KempfNess.QuotientHorizontalEquiv` | Passed, including all seven new modules. Intermediate attempts corrected the same-base versus cross-base transfer-variation lemma, Laurent notation scope and function reduction before rewriting |
| `ps -axo pid,ppid,etime,comm` with a process-name filter | Optional diagnostic denied by the sandbox; the existing audit command session remained live and was monitored directly |
| `lake build KempfNess.MinimalQuotient` and `lake build KempfNess.QuotientSlices` | Initial attempts needed the root open-quotient-map namespace, an explicit subtype second-countability proof, explicit arguments for slice injectivity, and the open-subset API. Both final modules passed |
| `lake env lean /tmp/kempf-ness-quotient-topology.lean` | Concrete topology instance checks passed; the generic subtype instance failed to infer. The final proof transfers second countability through the subtype embedding explicitly |
| `lake build KempfNess.QuotientManifold` | Passed, including the quotient topology, open slices and compatible complex charts |
| `lake build KempfNess.QuotientProjection` | Passed after specifying the ambient intermediate map in smooth composition |
| `lake build KempfNess.QuotientSections` and `lake build KempfNess.QuotientObservables` | Initial attempts needed the maximal-atlas namespace, an explicit open-domain type and an explicit equality argument. The final dependent build passed all seven new modules |
| `lake env lean KempfNess/ReachFrameGauge.lean` and `lake build KempfNess.ReachFrameGauge` | Initial automation exhausted heartbeats and needed explicit finite-sum proofs, generalized matrix indices and the typed projection API; corrected build passed |
| `lake build KempfNess.ReachFrameDerivative` | Initial attempts needed explicit reduction of the gauge-coordinate path before derivative uniqueness and normalization of dimension arithmetic; corrected build passed |
| `lake build KempfNess.FrameNormalization` and `lake build KempfNess.ReachFrameDerivative KempfNess.FrameNormalization` | Normalization initially failed in new smoothness proofs; one `fun_prop` search terminated with interpreter recursion, exit 134. Explicit finite-sum composition and an explicit adjugate row-update reduction fixed it; the final dependent build passed |
| `lake build KempfNess.FrameCharts` | Corrected the open-preimage API and an unused simplification argument in its dependency; passed in the following build |
| `lake build KempfNess.FramedManifold` | Passed, including normalization, complex defining charts and all their dependencies |
| `lake build KempfNess.FrameTransitions` | Passed after specifying the output dimension and the intermediate functions and model spaces in compositions; includes all six new modules |
| `lake build KempfNess.BalancedAtlas` and `lake build KempfNess.BalancedManifold` | Passed; atlas construction and smooth chart transitions use the inherited subtype topology |
| `lake env lean KempfNess/BalancedEmbedding.lean` and `lake build KempfNess.BalancedEmbedding` | Initial draft failed on derivative-within reduction, field-notation syntax, an unavailable congruence lemma and linear-map coercions; corrected build passed |
| `lake env lean KempfNess/UnitaryTangent.lean` and `lake build KempfNess.UnitaryTangent` | Initial attempts needed the global exponential derivative theorem, explicit matrix coercions and direct function reduction; corrected build passed |
| `lake env lean KempfNess/BalancedGauge.lean` and `lake build KempfNess.BalancedGauge` | Local proofs passed; the cross-module declaration preflight then found two duplicate moment-covariance declarations. The final module imports and reuses the existing proofs |
| `lake env lean KempfNess/BalancedGeometry.lean` and `lake build KempfNess.BalancedGeometry` | Corrected a dependent realization argument and propositional simplification; passed |
| `lake build KempfNess.BalancedGauge KempfNess.BalancedGeometry` | Passed after declaration reuse and removal of an unused simp argument; includes all six new modules |
| `lake env lean KempfNess/MinimalDuality.lean` and `lake build KempfNess.MinimalDuality` | Initial elaboration needed explicit vector types and direct linear-map extensionality; final build passed |
| `lake build KempfNess.MinimalOpen` | Passed after correcting a matrix-vector rewrite direction and specifying the point of continuity |
| `lake env lean KempfNess/MomentSubmersion.lean` and `lake build KempfNess.MomentSubmersion` | Passed after choosing the Hermitian submodule's normed-space instance explicitly |
| `lake env lean KempfNess/MomentCharts.lean` and `lake build KempfNess.MomentCharts` | Passed after a field-notation line-break correction |
| `lake env lean KempfNess/BalancedDimension.lean` and `lake build KempfNess.BalancedDimension` | Initial attempts needed explicit conjugate-transpose equalities, the correct global finrank lemma and normalization of linear-map coercions; passed in the final dependent build |
| `lake env lean KempfNess/BalancedTangent.lean` and `lake build KempfNess.BalancedDimension KempfNess.BalancedTangent` | BalancedTangent passed after correcting derivative-composition orientation and filter expressions; BalancedDimension was repaired subsequently |
| `lake build KempfNess.BalancedChartModel KempfNess.BalancedTangent` | Passed, including all seven new modules; the model equivalence needed an explicit named scalar argument |
| `lake build KempfNess.ReachVariation` | Initial attempt exposed unexpanded column and function applications; fixed in the dependent builds |
| `lake build KempfNess.InfinitesimalRealization` | Passed; a deprecated column-zero spelling was subsequently replaced |
| `lake build KempfNess.VariationSeries KempfNess.InfinitesimalRealization` | InfinitesimalRealization passed; new series statements initially needed explicit coefficient-field annotations |
| `lake build KempfNess.RationalVariation` | Passed after a rectangular matrix-scalar mapping lemma and explicit function reduction |
| `lake build KempfNess.VariationEvaluation` | Initial attempts exposed evaluation-map rewriting and rational-function scalar-instance search problems; fixed in the final dependent build |
| `lake build KempfNess.TransferLifts` | Passed; includes all six new modules |
| `lake env lean /tmp/kempf-ness-variation-instance.lean` | Scratch diagnostic reproduced scalar-instance search timeouts; two guessed instance names were unavailable |
| `lake env lean /tmp/kempf-ness-matrix-smul.lean` | Explicit multiplicative matrix action elaborated; the executable scratch example failed because rational-function multiplication is noncomputable. The final theorem uses that action without executable-code assumptions |
| `lake build KempfNess.ProjectedEnergy` | Initial attempts exposed an unresolved proof argument in NormalizedFrame and incorrectly qualified dot-product lemmas; fixed and passed in the dependent build below |
| `lake build KempfNess.HorizontalProjection` | Passed, including OrbitMatrix, NormalizedFrame and ProjectedEnergy |
| `lake build KempfNess.ProjectionGauge` | Passed; an unused simplification argument was subsequently removed |
| `lake build KempfNess.ProjectionGauge KempfNess.MomentRegularity` | ProjectionGauge passed; MomentRegularity initially failed during new smoothness and sign-lemma proofs |
| `lake build KempfNess.MomentRegularity` | Passed after entrywise smoothness, explicit real-linear conjugation, and sign-lemma corrections |
| `lake build KempfNess.HermitianSpectrum` | Initial attempt exposed an inverse-coercion simplification error; subsequently passed in the dependency build below |
| `lake build KempfNess.RealCoordinates` | Initial attempt exposed an unexpanded local matrix definition; subsequently passed in the dependency build below |
| `lake build KempfNess.CMNormalForm` | Passed after a one-column function-reduction correction |
| `lake build KempfNess.SignedPermutation` | Initial attempts exposed entrywise beta/identity reduction errors; subsequently passed in the dependency build below |
| `lake build KempfNess.CMUniqueness` | Passed; includes the spectrum, normal-form and signed-permutation dependencies |
| `lean --version` | Lean 4.22.0, matching `lean-toolchain` |
| `git -C .lake/packages/<package> rev-parse HEAD` for all nine dependencies | Passed; every revision matches `lake-manifest.json` |
| SHA-256 comparison against the 216 research-source inventory entries | Passed; source files and raw outputs unchanged |
| Source scan for placeholders and unchecked proof mechanisms | Passed; no `sorry`, `admit`, added axioms, opaque declarations or `native_decide` |
| Dependency-graph traversal and declaration preflight of `claims.json` | Passed; all 187 earlier records retained, one balanced-projection prerequisite added, and the 188-record graph is acyclic; all declaration references exist and names are unique |
| SHA-256 comparison of the 105 previously audited proof modules | Passed; every earlier module unchanged; all 109 hashes in the preceding report also matched before integration |
| SHA-256 comparison against baseline and final `reports/verification.json` | Passed; all 131 baseline hashes matched before the Euler increment, all 127 earlier proof modules are unchanged, and all 135 final input hashes match the checked files |
| Whitespace and final-newline checks | Passed for the five new gradient modules and all updated documentation; the preceding nine-module check also passed |
| `git diff --check` | Passed; the new formalization remains untracked, so its whitespace was also checked directly |
| Scope and single-heading check of `../LEAN_FORMALIZATION_GOAL.md` | Passed; the full-project prompt covers SISO/MIMO, geometry, computational algebra, checked corrections and completion criteria |

Every audited declaration depends only on a subset of Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` axioms. No declaration contains
`sorryAx` or an extra mathematical axiom. Proof-producing tactics are checked
by Lean; no external solver output was accepted as a proof.

The machine-readable report is `reports/verification.json`; detailed build,
version and axiom output is in `reports/*.log` (ignored by git). The runner
regenerates `Audit.lean` from every explicit theorem and definition in every
project module, rejects omitted default imports, and checks claim references.
It records hashes of the inventory, root import, audit, verification runner and
all Lean proof modules. These hashes identify the checked implementation.

The current four-module increment checks the finite-step audit. A direct
quadratic expansion of the actual moment, together with the checked
horizontality of invariant-loss gradients, gives the exact defect
`mu(v - eta G) = mu(v) + eta^2 mu(G)` in all finite SISO/MIMO dimensions.
For a nonzero step from a balanced point, balance is preserved exactly when
the gradient itself has zero moment.

The two-state SISO witness is `A=diag(i,1)`, `B=(1,1)^T`, `C=B^T`, with loss
`Re(CAB)`. Generic real Markov-entry losses are proved globally analytic and
gauge invariant, with actual real Frechet derivatives given by the Markov
variation; they are pullbacks of smooth losses on the original quotient.
The witness gradient is proved by this derivative and the source Frobenius
pairing. Its moment is `[[0,-2i],[2i,0]]`.

Every real Euler step remains transpose symmetric. A finite reachability
certificate has determinant imaginary part `-1+2 eta-3 eta^2`, which is
strictly negative for every real eta. This proves controllability, and
transpose duality proves observability. The loss polynomial is exactly
`1-8 eta+5 eta^2`; all positive steps at most one decrease it. Lean explicitly
constructs arbitrarily small positive loss-decreasing minimal steps that
are unbalanced. This is a counterexample to finite Euler preservation of
balance, not to the source's explicitly continuous-time theorem and not a
comparison of every possible discrete quotient retraction.

The source's gauge-only preconditioner observation is also proved. Every
complex-linear correction applied to `T*G` is zero; in particular the
inverse orbit-operator correction is zero and horizontal projection fixes
the gradient. The broader claim that a different method needs a loss-dependent
preconditioner, and the band-restricted optimizer, remain audit obligations.

These four modules add 32 theorems and eight other declarations. Their dependent
build, integrated build and 1,287-declaration audit passed.
All 131 preceding report hashes matched before integration; all 127 earlier
proof modules and all 216 research-source fingerprints are unchanged.
Every earlier source statement, hypothesis and evidence level is preserved.
One derived proved audit record is added, `A.euler.momentdefect`, and
`A.naturalgradient` retains partial status with its completed subclaims and
remaining obligations made explicit. The inventory has 189 records and still
122 unresolved asserted obligations. Development failures were confined to the
new files. No dependencies were added or downloaded, no external proof oracle
was used, and no legacy experiments were rerun.

Read-only inspection of `scripts/scale_banded.py:37-53,77-100` confirms that
the optimizer updates only the three state-matrix diagonals, while updating
B and C freely. The initialization has no balancing stage. The source documents
a Wirtinger-gradient convention; its finite-difference check uses
`2 Re <g, direction>`, so a future real Frobenius-gradient bridge must retain
that factor. No research script or benchmark was executed in this inspection.

An exact Gaussian-rational discovery calculation supplies a next band-mask
candidate: `n=3`, `A=diag(i,1,2)`, `B=C^T=ones`, with least-squares Markov
targets `h0=3`, `h1=5/2+i`. The residuals are zero and `1/2`. The candidate
real Frobenius gradient has `GA=ones`, `GB=(-i,1,2)^T`, `GC=GB^T`.
Its full orbit adjoint is zero, while deleting the two off-band corners of
GA gives orbit-adjoint entry `(0,2)=-2-i` and moment-variation entry
`(0,2)=-2i`. The reachability determinant is `1-3i`.
These are exact arithmetic discovery checks only. The actual least-squares
derivative, the Frobenius band projection, minimality and the moment-variation
counterexample still need Lean proofs; none is counted as a completed claim.

A separate scratch Lean check proves that the fixed real-linear map
`P(z)=Re(z)+2 i Im(z)` on complex numbers is self-adjoint and strictly positive
for the real Frobenius pairing, and that `P(1+i)` is not a real multiple of
`1+i`. The scratch command above passed. This helper is not integrated into
the default target or its axiom-count totals, and is not counted as resolving
the source preconditioner claim. It still needs an actual realization loss,
its Frobenius gradient, a positive ambient operator, and the quotient-direction
bridge. That work remains under `A.naturalgradient`.

The preceding five-module increment proves the quotient-gradient equation in
PDF Theorem 2.1. Positivity and finite-dimensional duality construct an inverse
metric map; gradients are then defined from the actual manifold differential.
This preserves the existing ambient and tangent topologies and norm choices.
The pulled-back loss is defined on the open minimal locus. The inherited
chart gives a local ambient-coordinate function; its actual Frechet derivative
is represented by the constructed Frobenius gradient. No extension of the loss
to nonminimal points is assumed.

The actual quotient chain rule and gauge kernel prove horizontality. The
quotient metric pairs horizontal lifts, so uniqueness of the metric dual
proves that the actual quotient derivative sends the ambient gradient to the
quotient gradient. The ambient gradient is its unique horizontal lift and is
also the native vector of the induced balanced-manifold gradient.

The trajectory proof uses actual manifold derivatives, with the inherited
open inclusion identifying the velocity with the Euclidean coordinate
velocity. The moment derivative is zero; a convex-interval mean-value argument
proves conservation. Balance at one time therefore gives balance throughout
the interval. The projected velocity is exactly minus the quotient gradient.
The final statement assumes `ContMDiff ... infinity` for the loss, rather than
the stronger analytic order `top`; pointwise results only require
differentiability at the point. All state and port dimensions are included.
The statement concerns a trajectory on its interval of definition; global
existence and convergence are not asserted by this theorem.

These five modules add 26 theorems and seven other declarations. Their dependent
build, the integrated build and the 1,247-declaration audit passed. All 12
verification commands exited successfully, and all 131 final report hashes match.
All 126 previous report hashes matched before integration, all 122 earlier
proof modules are unchanged, and all 216 research-source fingerprints match.
The original source statements, hypotheses, evidence levels and all notebook
provenance are retained. `N.quotient.gradient` advances to proved.
`A.naturalgradient` advances to partial: its continuous-time assertion is checked,
while the broader discrete, band-restricted and preconditioner wording remains
an explicit audit obligation. Both records preserve their prior status and
obligation. Development failures were confined to these new proofs and their
bookkeeping; no pre-existing proof failure was found. No dependencies were
added or downloaded and no experiments were rerun.

An exact rational-arithmetic discovery check also found a candidate for the
remaining finite-step audit. In two-state SISO, take `A = diag(i,1)`,
`B = (1,1)^T`, `C = B^T`, and loss `Re(C A B)`. The candidate Frobenius
negative-gradient Euler step of size one gives
`A' = [[-1+i,-1],[-1,0]]`, `B' = (1+i,0)^T`, `C' = B'^T`.
The initial moment is zero, but the updated moment is
`[[0,-2i],[2i,0]]`. The reachability determinants are `1-i` and `-2i`,
and the loss changes from `1` to `-2`. These arithmetic identities were
checked with Gaussian rational pairs using Python's `fractions.Fraction`.
At that milestone these calculations were discovery evidence only. The current
Euler increment above now proves the actual Frechet-gradient identity,
minimality, moment defect and loss decrease in Lean, for all real step sizes
where stated, and constructs arbitrarily small failing steps.

The preceding nine-module increment constructs the actual smooth Riemannian
metrics and the Riemannian-submersion statement. Tangent maps of local balanced
sections and the balanced inclusion give smooth ambient variations on the
original quotient tangent bundle. The checked horizontal projector gives the
unique lift. A local tangent-map lemma supplies the corresponding statement
for each section function on its quotient neighborhood.

A continuous linear equivalence from the ambient coordinates to a separate
Euclidean space realizes the real Frobenius pairing. No Frobenius norm is
installed on the existing entrywise-normed ambient type. Polarization upgrades
balanced-representative independence of energy to equality of the entire
bilinear form. A chosen representative defines the global form; its choice
is never assumed smooth. Local balanced sections compute the same form.

A generic finite-dimensional criterion tests a bilinear field on actual smooth
vector fields. The proof uses inverse tangent-trivialization frames, then the
coordinate representation of the nested Hom bundle. The explicit topology
instance is exactly mathlib's existing Hom-bundle construction, not a new
topology or a global trivialization assumption. This establishes the smooth
bilinear section required by `Bundle.ContMDiffRiemannianMetric`.

Strict positivity follows from unique horizontal lifting. Bounded unit balls
in the preexisting fiber topology follow from the actual quotient derivative
and the ambient energy bound. On the balanced manifold, the actual inclusion
derivative pulls back the Frobenius form; its proved left inverse supplies
positivity and bounded unit balls, and its tangent map proves smoothness.
The projection is smooth and surjective, its actual differential is onto,
and that differential preserves the two metrics on the orthogonal complement
of its kernel. These are the Riemannian-submersion properties. Horizontal lifts
prove uniqueness even among arbitrary fields of continuous bilinear forms
with this isometry property. No regularity, analyticity or positivity is
assumed of the competing field. Equality of bundled analytic metrics is a
corollary; the general form statement also covers smooth metrics. Both source
energy formulas hold for the packaged metric.

These nine modules add 43 theorems and 10 other declarations. Their dependent
and integrated builds passed. A first full audit passed 1,213 declarations;
a statement review then strengthened uniqueness beyond the analytic metric
class. The final full audit covering all 1,214 declarations passed, and all
126 final input hashes match.
All 113 earlier proof modules are unchanged. The metric claim advances to
proved, with its previous partial proof scope retained in `claims.json`.
The separately specified rational-transfer stratum/topology and the explicit
global horizontal subbundle remain obligations; neither is silently assumed.
No dependencies were added or downloaded, and no experiments were rerun.

The preceding eight-module increment constructs the real balanced projection
onto the original complex gauge quotient, retaining its charts and topology.
Restriction of scalars is proved for both smoothness and the actual manifold
derivative. The balanced inclusion and the manifold chain rule identify the
balanced projection derivative with the restricted complex quotient derivative.
Its kernel consists exactly of actual unitary-orbit velocities, with real
dimension `n²`; its real Frobenius orthogonal complement is the adjoint kernel.
Every actual quotient tangent has a unique horizontal balanced-manifold lift,
and the ambient and quotient energies agree on horizontal vectors.

The native horizontal projector equals `I-T(T* T)^(-1)T*`. The positive Gram
matrix is invertible by controllability, and an explicit determinant/adjugate
argument proves joint real smoothness in the base realization and variation.
This does not require a smoothly chosen square root or inverse linear
equivalence. The matrix formula is proved equal to the original projection.

A continuous linear right inverse reduces a surjective differential to an
invertible one. The inverse function theorem in the original manifold charts
constructs local smooth sections through a prescribed point, with proved
right-inverse identities on an open neighborhood. Applied to the balanced
projection, these sections have values in the actual balanced manifold.
Their derivatives are right inverses to the actual projection derivative, and
horizontal projection of those derivatives yields the unique horizontal lift.
The sections also prove that the balanced projection is an open quotient map
to the already existing quotient topology.

These eight modules add 52 theorems and nine other declarations. Their dependent
build, the full 113-module build and the 1,161-declaration axiom audit passed.
Development failures concerned new scalar instances, imports,
coordinate reductions and elaboration. The 105 previously audited proof modules
and all research sources are unchanged. No limits were raised, dependencies
added or network access enabled. Research experiments were not rerun.
The bundled smooth horizontal identification and smooth Riemannian metric
tensor remain explicit obligations; native joint smoothness and local sections
are not being counted as the completed metric construction.

The preceding seven-module tangent increment identifies the actual manifold derivative of
the quotient projection with the native transfer variations. The inherited
open-manifold inclusion has identity derivative, and the manifold chain rule
for the Markov coefficients gives their native variations. Differentiating
actual gauge curves shows that gauge tangents lie in the kernel; the checked
infinitesimal realization theorem proves the converse. Smooth frame sections
take values in the actual minimal manifold, and differentiating their
right-inverse identity proves surjectivity through every representative. The
kernel has dimension `n²`, and the quotient Markov differentials jointly
separate tangent vectors.

Every actual quotient tangent has a unique lift in the adjoint kernel. The
lift is complex linear and continuous, giving a pointwise continuous linear
equivalence with a space of dimension `n(m+p)`. Equality of quotient tangents
at a common base is equivalent to equality of rational transfer variations,
including when the representatives differ. Horizontal energy is strictly
positive exactly on nonzero quotient tangents, satisfies the source projection
and inverse-operator formulas, and is independent of the balanced minimal
representative. The derivative is the original projection's `mfderiv`; it is
not defined by choosing an algebraic quotient. A pointwise continuous linear
equivalence is not being counted as a jointly smooth tangent-bundle map.

These seven modules add 53 theorems and 12 other declarations. Their dependent
build, the full 105-module build and the 1,100-declaration axiom audit passed.
Development failures were in the new proofs' notation, elaboration
and lemma arguments. The 98 previously audited proof modules are unchanged,
and the integrated build passed without changing them. Research experiments
were not rerun. No runtime limits were increased, dependencies added or network
access enabled.
The subsequent metric increment uses that real projection and those local
sections to construct both smooth metrics and the submersion. The global
horizontal subbundle and independent transfer-stratum topology remain explicit
obligations.

The preceding quotient-manifold increment constructs the actual orbit quotient of the general linear
gauge action on the inherited minimal locus. Its topology is the canonical
quotient topology. The projection is open and the quotient is second countable.
The continuous Markov map is injective by the checked realization theorem, so
the quotient is Hausdorff. Inverse-frame normalization proves that each
identity-frame slice maps by an open embedding, and the frame existence theorem
proves that these open images cover every gauge class.

The slice charts descend through these open embeddings. Their transition maps
are the actual inverse-frame normalizations, proved complex smooth. This gives
a bundled complex manifold with complex tangent dimension `n(m+p)`. The original
projection from the open minimal manifold is complex smooth, and the inverse
slice homeomorphisms are complex smooth into the slice manifolds. They supply
local realization sections whose projection is the identity and whose rational
transfer is exactly that of the original gauge class. All Markov coefficients
are complex smooth and separate points.

The equivalence with rational transfers is currently a set equivalence with the
range realized by minimal triples. The separately specified strictly-proper
rational-transfer stratum, its McMillan-degree characterization and its topology
are still required by `N.setup.dimension`. A continuous injective coefficient
map is not being counted as a topological embedding. Subsequent increments
link the actual quotient differential to native transfer variations and prove
the tangent-bundle smoothness needed for the metric construction.

These seven modules add 56 theorems and 20 other declarations. Their dependent
build, the full 98-module build and the 1,035-declaration axiom audit passed.
Development failures concerned new Lean namespace, instance and
composition elaboration, not failures of the original research scripts or
earlier proofs. No runtime limits were increased, dependencies added or network
access enabled. The 91 previous proof modules and research sources are unchanged.

The preceding frame increment constructs complex gauge-fixing slices using finite
reachable frames. The frame is a complex smooth map of the original realization
coordinates and transforms by left multiplication under gauge. Its inverse,
on the nonzero-determinant domain, gives an actual gauge normalization preserving
minimality and rational transfer. The exact realization theorem shows that
normalized representatives agree exactly when the original transfers agree.

The frame derivative is the actual complex Frechet derivative. Restricting that
known derivative to real scalars and differentiating actual gauge curves computes
its value on every complex generator as `X F`. At an identity frame this gives a
constructed preimage for every frame variation. Rank-nullity gives kernel
dimension `n(m+p)`. The complex implicit function theorem supplies defining
charts with the actual frame as first component, restricted to minimal points
with invertible frames and with proved complex smooth inverse.

The identity-frame slice carries its inherited topology. The restrictions of
these charts to first coordinate one form a bundled complex manifold with a
common model of dimension `n(m+p)`, smooth inclusion and injective rational
transfer map. Different choices of frame give inverse homeomorphisms on open
overlaps. Their maps into the corresponding slice manifolds are complex smooth
in both directions. No quotient manifold is inserted into these definitions.
At that milestone, the topology of the actual minimal gauge quotient, openness
and coverage of slice images, and descent of these charts remained required by
`N.setup.dimension`. They are now supplied by the quotient increment above;
the independent rational-transfer stratum identification remains partial.

Those six modules added 60 theorems and 17 other declarations. All six passed the
dependent build, and the full 91-module build and 959-declaration axiom audit
passed. Development errors were in the new Lean elaboration and
automation, including one recursive `fun_prop` search. Explicit finite-sum
proofs resolved that failure without changing mathematical assumptions or
increasing runtime limits. No dependencies or network access were added. The
85 previous proof modules, research sources and historical records are unchanged.

The preceding increment assembles an atlas on the actual minimal balanced subset
with its inherited topology. Its charts share the fixed real model previously
constructed; smooth transition maps give a bundled `IsManifold` instance.
The actual ambient inclusion is smooth. Its `mfderiv` is computed using the local
chart inverse, has a proved left inverse, and has image exactly the moment
kernel. This supplies a continuous linear equivalence of the manifold tangent
space with that kernel, without defining the derivative by the desired image.

Matrix exponentiation constructs globally unitary curves for skew-Hermitian
generators, with the specified derivatives at zero. Differentiating the unitary
identity proves the converse. Applied to the actual balanced tangent space,
these results identify vertical velocities with zero rational transfer variation,
and identify the adjoint kernel with their real Frobenius orthogonal complement.
Every transfer variation has a unique horizontal manifold tangent lift. A map
into the balanced manifold is smooth exactly when its ambient inclusion is
smooth; this proves smoothness of every fixed unitary gauge map.

The exact Definition 1.2 assertion is now complete: the balanced minimal locus
is a smooth manifold and its transfer fibers are compact free unitary orbits.
At that milestone the smooth quotient metric remained unresolved. The
tangent-geometry record made the intermediate identifications explicit without
assuming a quotient manifold or smooth horizontal distribution. Subsequent
increments now supply the actual quotient, both smooth metrics and the
Riemannian-submersion properties.

Those six modules added 46 theorems and 11 other declarations. That full build
and 882-declaration axiom audit passed. Errors found during development concerned
new Lean elaboration and duplicate declarations, not the research scripts or
the previously audited proof modules. Reusing the existing moment-covariance
proofs resolved the cross-module duplication. No dependencies or network access
were added, and all 79 previous proof modules and 216 research sources remain
unchanged.

The preceding geometric increment proves transpose duality without reciprocity,
constructs finite reachability certificates, and proves that the minimal locus
is open. The moment map is restricted to the actual real Hermitian submodule;
its derivative is computed and proved surjective. The implicit-function chart
is restricted where minimality persists and its derivative remains invertible.
Both chart directions are then proved smooth, with balance exactly first
coordinate zero. No regular-value conclusion is inserted as a hypothesis.

The real Hermitian dimension follows from the Hermitian/skew-Hermitian direct
sum and multiplication by `i`. Rank-nullity gives the actual moment-kernel
dimension `n² + 2n(m+p)`, and a continuous linear equivalence identifies every
kernel with the same real model. The implicit parametrization has derivative
equal to the kernel inclusion. Its lines yield actual balanced minimal curve
velocities, and differentiation along a balanced curve proves the converse.
At that milestone, the bundled balanced manifold and actual unitary-orbit
velocities still remained. Those were supplied by the balanced-manifold
increment. The gauge quotient manifold and the smooth metric tensor are now
constructed by the subsequent quotient and metric increments.

The new formalization initially exposed type inference for standard basis
vectors, self-adjoint versus submodule normed instances, derivative-composition
orientation, and reducible linear-map coercions in dimension arithmetic. The
final dependent build passed all seven modules, and that 79-module build
and 825-declaration axiom audit passed. These were new Lean elaboration
errors, not failures of the original numerical code. No dependencies or network
access were added, and the research sources and earlier proof modules are unchanged.

The preceding infinitesimal-realization work initially needed explicit column and
function reduction, a rectangular scalar-mapping lemma, and coefficient-field
annotations in formal-series statements. The evaluation proof exposed a
recursive scalar-instance search for rational functions; it now specifies the
ordinary multiplicative action explicitly, and uses its proved entrywise
numerator identity. Evaluation-homomorphism rewriting is ordered so that it
does not erase the ring-homomorphism structure before mapping lemmas apply.
All six modules passed that increment's dependent build, and its complete 72-module
build and 764-declaration axiom audit passed. These were new formalization
elaboration errors, not failures of the original numerical code.

At the start of the preceding increment, the unfinished NormalizedFrame draft had an
unresolved injectivity proof argument in a rewrite. The ProjectedEnergy draft
also used incorrect namespace qualifications for two dot-product lemmas.
Both were fixed. New MomentRegularity work exposed an overbroad smoothness
tactic search, missing smooth conjugation information, and a sign-lemma
orientation error. Entrywise reduction and the existing real continuous-linear
conjugation map resolve the smoothness proof; the sign proofs were corrected.
These are formalization errors, not failures of the original research code.
The final default build and full axiom audit pass.

The previous CM increment had inverse-coercion, unexpanded-definition,
one-column and entrywise identity-reduction errors. Those were already fixed
before this increment; all its proof-module hashes remain unchanged.
An optional process-name/CPU inspection with `ps` was denied by the sandbox.
The authoritative build session remained live and was polled to successful
completion; it was not restarted.

In an earlier increment, the existing verification runner assumed declaration
names contained no apostrophes. The `frobenius_intertwiner_cross'` theorem exposed that parser
limitation: Lean printed its standard axiom list, but the runner missed it.
The name pattern now accepts apostrophes while retaining exact coverage and
the same allowed-axiom check. The repeated full verification covers that case.
The strict keyword scan previously rejected an English use of `admit` in a
comment; that comment was reworded without weakening the scan. No failure is
attributed to the original numerical code, and its full test suite was not
rerun. No dependencies were installed or updated.

The current statement audit checks infinitesimal realization uniqueness in all
state and port dimensions. The derivative of the reachable-state map descends
through the original reachability kernel because the Hankel variation is zero
and the observation map is injective. Controllability then constructs the state
endomorphism. Its A, B and C equations are proved and identify the actual native
gauge tangent with the given variation. No infinitesimal realization theorem,
unique generator, or kernel equality is inserted as a hypothesis.

The formal power-variation series satisfies a proved resolvent equation and
equals `t S E S`. Its transfer coefficients are the actual Markov variations.
The injective Laurent map at infinity identifies this series with the rational
resolvent-variation expression. A checked common numerator over the square of
the characteristic polynomial identifies its off-spectrum evaluation with the
actual analytic derivative along every differentiable realization curve.
Conversely, zero variation at every off-spectrum parameter forces the numerator
times the characteristic polynomial to vanish identically; the monic,
nonzero characteristic polynomial then forces the numerator itself to vanish.
This uses polynomial extensionality, not sampled frequencies or numerical ranks.

Equality of transfer variations is proved equivalent to a gauge-tangent shift.
The previously constructed projection preserves the actual rational variation,
and every variation has exactly one lift in the adjoint kernel. Its energy is
zero exactly for zero variation and is strictly positive otherwise. General
gauge covariance of the rational variation, unitary covariance of the projection,
and balanced-fiber uniqueness prove energy independence for arbitrary lifts at
any two balanced minimal representatives of the same transfer. This is not
counted as a smooth quotient or metric-tensor construction by itself. The
subsequent increments separately construct the quotient manifold, its actual
differential and the smooth Riemannian metric tensor.

The preceding statement audit checks the projector against the original
realization operators. Finite encodings preserve both Frobenius pairings;
the encoded matrix, its adjoint and Gram matrix agree with `T`, `T*`, and `L`.
Controllability proves injectivity and positive definiteness. The positive
square root is constructed, not assumed; its inverse defines the normalized
frame. `P*P = I`, self-adjointness, idempotence, and the exact range of `PP*`
are proved. The native vertical projection is identified with `T L^-1 T*`.
This uses the positive pairing; the source's negative pairing remains refuted.

The horizontal projection has zero adjoint, fixes the adjoint kernel, and is
unchanged under arbitrary complex gauge-tangent shifts. Its squared norm is
the source Pythagorean subtraction and the inverse-L pairing expression.
It minimizes energy in its linear class and has zero energy exactly on
the tangent image. Actual unitary covariance of the tangent, adjoint, orbit
operator, inverse and both projections proves representative invariance.
All state and port dimensions are retained, including MIMO. The subsequent
quotient and metric increments now supply the exact transfer-variation kernel,
actual quotient charts and differential, smooth metric tensor, both source
metric formulas and Riemannian-submersion properties.

The moment map is proved C-infinity on the actual ambient product. Its full
real Frechet derivative agrees with the native variation, and its range is
exactly the Hermitian matrices at every controllable point. The proof supplies
an explicit preimage using the inverse orbit operator. At zero moment the
derivative kernel decomposes into the adjoint kernel and skew-Hermitian gauge
directions; real orthogonality to those directions characterizes the adjoint
kernel inside the derivative kernel. Those analytic facts alone were not counted
as a smooth level-set construction. The defining charts, common model and
actual velocity identification were then constructed. The balanced-manifold
increment assembled the bundled manifold and identified its tangent space as
described above. The actual gauge quotient manifold is now constructed as well.

The previously checked statement audit covers the full CM converse and exact residual
coordinate relation. The simple-spectrum condition is on the original
Hermitian part `(A + Aᴴ)/2`. Separability of its characteristic polynomial is
proved equivalent to injectivity of its actual Hermitian eigenvalue list.
Characteristic-polynomial conjugation invariance transports this condition
through the unitary symmetric gauge and the real orthogonal diagonalization.
The source commutator equation then forces precisely the CM off-diagonal
entries; the final normal form remains minimal and has the original transfer.

For uniqueness, the proof constructs a permutation from the nonzero entries
in each row of the orthogonal gauge. Distinct diagonal entries force all other
entries to vanish, and orthogonality forces the remaining entries to have square
one, proved equivalent to being `+1` or `-1`. The resulting action permutes
`x,y` and applies each sign simultaneously to `u,v`. Conversely, every such
coordinate action is proved to give an actual real orthogonal gauge. The final
classification theorem relates this exact coordinate relation to equality of
the original rational transfer. No numerical coordinate-rank evidence is used.
The normal-form classification does not establish a smooth local chart, its
dimension, generic spectral-map rank, or the remaining metric/flow/entropy
formulas; those obligations remain in the inventory.

The previously checked statement audit includes the rational transpose formula, including
reciprocal minimal-fiber preservation and its link to resolvent values. Minimal
realization uniqueness supplies the transpose intertwiner; freeness makes it
symmetric and balanced uniqueness makes it unitary. The factorization needed
for Theorem 2 is proved from commuting real and imaginary parts, a common real
orthonormal eigenbasis, and unit-norm complex scalar square roots. The resulting
gauge is proved unitary and transpose-fixed, and its moment covariance, transfer
identity, minimality and global energy minimality are connected to the original
realization. All state dimensions and equal MIMO port dimensions are included;
SISO reciprocity is proved automatically. This is the symmetric-unitary case
of Takagi factorization, not a claim of general factorization infrastructure.

For two symmetric balanced representatives, the unique unitary gauge is also
complex orthogonal, which forces its entries to be real. It is identified with
a unique element of the actual real orthogonal group. Entrywise real/imaginary
reconstruction also connects every symmetric representative to the source
commutator equation used in the CM construction.

The previously checked statement audit includes a general Frobenius identity
for intertwining defects. At zero moment it forces the adjoint map also to intertwine, and
controllability forces its Gram matrix to be the identity. The existing rational
realization theorem then gives a unique unitary gauge between balanced minimal
representatives. Combining this with existence of a balanced global minimum
proves that every critical representative on a minimal fiber globally minimizes
energy over that entire fiber. No uniqueness statement is assumed in this chain.

Positive square roots construct the positive polar factor. Its energy is
identified with the original gauge energy by a proved unitary factor. Equality
of positive squares proves uniqueness in the positive gauge chart.
`PositiveGaugeCritical` is defined by actual derivatives along positive definite
paths. An explicit positive congruence path detects every nonzero moment;
the derivative and the positive weighted Frobenius pairing prove equivalence
with moment vanishing. This supplies the source chart's actual unique critical
point and unique global minimum, including the restricted positive domain.

The scalar systems `(0,1,1)` and `(0,-1,-1)` are formally proved distinct,
minimal, balanced and critical, with identical rational transfer. This resolves
the literal-uniqueness ambiguity without excluding either representative.
On every minimal fiber the entire balanced set is proved compact and equal
to the orbit of the actual matrix unitary group, with an injective orbit map.
The balanced-manifold increment assembled the defining charts into the bundled
balanced manifold; the quotient increment now constructs the actual gauge
quotient manifold. The general nonminimal closed-orbit converse remains
unproved. The current 188-record dependency graph was
checked to be acyclic after updating the affected edges.

The previously checked exponential log-convexity theorem and its exact
counterexamples remain in the default target. None is used as an assumption
in the new uniqueness proof. Algorithmic convergence is not inferred from
the uniqueness or compactness results.

The statement audit distinguishes derivative identities along a solution path
from global existence and convergence. Pointwise transfer values are compared
on a common off-spectrum time set; all Markov coefficients and the full
rational transfer matrix are conserved without that restriction. The
script-related proofs currently cover mathematical forward
recurrences, not the packed tridiagonal representation, reverse adjoint pass,
or floating-point error. The inventory keeps those gaps explicit.

This verification does not establish the remaining 122 mathematical obligations,
formalize the ten explicitly open conjectures, certify legacy numerical
experiments, or complete the project goal.
