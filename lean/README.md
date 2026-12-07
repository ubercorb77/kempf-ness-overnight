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
declarations establishes completion of the 206 inventory records. See
`STATUS.md` for coverage, `VERIFICATION.md` for command outcomes, and
`CORRECTIONS.md` for checked refutations and statement repairs.
`REGISTER.md` separately
lists open conjectures, empirical records, and unresolved mathematical claims.

<!-- pending-polynomial-invariant-certificates -->
Further invariant-certificate work is awaiting integration and identification
with the actual finite Lie operator. The explicit 832-by-832 cubic candidate
matrix now has a Lean-checked zero-kernel proof from its exact rational left
inverse. All 66 declarations also passed an independent axiom audit; only
`propext`, `Classical.choice` and `Quot.sound` occur. This arithmetic result does
not yet establish the rank of the actual coefficient operator or the absence
of further invariants.

Both commands passed without warnings:

```sh
lake env lean /tmp/kempf-ness-invariant-cubic-arithmetic-v3-probe.lean
lake env python3 /tmp/kempf-ness-invariant-cubic-arithmetic-audit.py
```

The first two cubic drafts hit a recursion exception in the unused-tactic
linter. Splitting both the data and proof into blocks resolved it; no linter
or kernel check was disabled. These were temporary candidate failures.

Checked record: `/tmp/kempf-ness-invariant-cubic-arithmetic-checked.json`.
Source SHA256: `fce94f32d5a7606cac0f54f18e906f32e55ff3b0d8ce1fe84a6fab2ee901c338`.
Record SHA256: `0415d833563a58ef765042f684f7f5ce825b8848a3223e1b8d9bdd3bdd2573b6`.

A seven-declaration variable-projection lemma and a conditional reconstruction
API check also compiled cleanly. The unconditional 34-declaration reconstruction
candidate and the 3,998-by-3,998 quartic arithmetic candidate are still being
checked; neither has been accepted. The quartic draft's missing noncomputability
annotations for real division were corrected before its new run.

The default target, all 454 frozen proof/control inputs, all 216 research
fingerprints and the claim inventory are unchanged. `A.invariants` remains
partial, and 43 asserted records remain unresolved.
<!-- end-pending-polynomial-invariant-certificates -->

<!-- polynomial-invariant-finite -->
Two further modules integrate 32 independently audited declarations (27 theorems
and five definitions), proving complete finite monomial coverage and the actual
coefficient-row interpretation for the remaining `A.invariants` rank argument.

The executable symmetric-power enumeration covers every degree-d monomial
without duplicates. The lists have exactly 152 entries for degrees 1/2, 832 for
degrees 1/3, and 4,012 for degrees 2/4. The actual even and odd polynomial parts
expand on these full lists. Their actual Lie coefficients equal the finite
`coefficientRow` operators. Native first integrals satisfy the necessary
target-independent high-degree row equations in the proved even-before-odd order.

This closes the monomial-coverage and abstract finite-operator connections.
The concrete entries of the externally discovered matrices still need to be
identified with these actual rows, their required ranks checked, and the moment
combination reconstructed. The source classification and upper bounds remain
unproved; `A.invariants` remains partially proved. Its original assertion,
evidence, hypotheses and dependencies are unchanged, and the preceding partial
scope is retained in its proof history. All 205 other records and 448 preceding
proof modules are unchanged.

Both finite-basis modules built successfully. Full integrated finite-basis verification is running with all 454 proof/control inputs frozen.

The first expanded audit run stopped after 1,872 complete axiom entries, with no
Lean error printed; it did not pass. Four concurrent temporary checks returned
termination code 143. The cause is unknown. Their terminal results and logs are
preserved in `/tmp/kempf-ness-invariant-interrupted-jobs-v1/record.json`.
A fresh full verification run has passed the version check, all nine dependency
revisions and the default build; its complete axiom audit is pending. The last
completed full report still covers 448 modules and 4,958 declarations.

The current default target imports 450 modules with 4,990 declarations:
3,921 theorems, 1,024 definitions, 37 abbreviations and eight structures.
The 206-record inventory has 124 proved, 16 refuted, ten corrected, six
partially proved, 37 unproved, ten open and three empirical records.
There are 43 unresolved asserted records; the whole project remains incomplete.

The combined proof, every transitive axiom set and both exact modules with
their own imports passed without warnings before extraction. Only propext,
Classical.choice and Quot.sound occur. Temporary draft failures involved
multichoose reduction, overly broad rewriting, explicit membership arguments
and a looping simplification; they were repaired before acceptance. No existing
proof or dependency changed. All 216 research fingerprints and nine dependency
pins are preserved. Archive:
`/tmp/kempf-ness-invariant-finite-checked-v1.lean`.
Source SHA256: `a36c8f24296d3392f7b9b815fb9e5d5a33842fe3af4a27297ea119a5d4cd3fec`.
Metadata SHA256: `11fe233a55788ee76b087890e8536cf6b51cbba1b095b2fad42c5a3a2b87e234`.
The preceding complete report and inventory are archived in
`/tmp/kempf-ness-verification-before-invariant-finite-increment.txt` and
`/tmp/kempf-ness-claims-before-invariant-finite-increment.txt`.
<!-- end-polynomial-invariant-finite -->

<!-- polynomial-invariant-foundation -->
The preceding fourteen modules integrated 132 independently audited declarations (101 theorems,
30 definitions and one abbreviation), recording partial progress on
`A.invariants` (RESULTS.md:387-388; scripts/t2_conserved.py:1-82).

The constant, four actual real moment coordinates and ten pairwise products are
linearly independent polynomials in the source's interleaved 16 real coordinates.
Lean checks a rational left inverse of a fifteen-witness evaluation matrix and
the inverse coordinate encoding/decoding. Their homogeneous degrees are exactly
0, 2 and 4. The quadratic moments span dimension four; the family without the
constant spans dimension fourteen and has zero constant coefficients.

These polynomials are conserved along actual Frobenius-gradient trajectories of
the finite Markov-fit loss for every horizon and target. The polynomial loss
evaluates to the native loss, its real gradient is the native Frobenius gradient,
and it agrees with the source's gradient including its factor of two. The source
pointwise first-integral criterion is equivalent to vanishing of the polynomial
Lie expression; its trajectory consequence is proved on every convex interval.

Homogeneous Markov degrees, the exact target-dependent loss correction, and
partial-derivative degree bounds justify high-coefficient extraction at horizon
four. Ring-map compatibility transfers integer coefficients to real coefficients.
Exact derivative, monomial-Lie and antidiagonal coefficient formulas are proved.
The degree-four decomposition separates the constant, degrees 2/4 and degrees
1/3. Target-independent even constraints apply first. Only after the even part
is known conserved does subtraction supply the required odd constraints.

This establishes the expected invariant family and the semantic and parity
reductions. It does **not** establish the absence of other invariants. The exact
external candidate matrices, their inverses, and a separately checked quadratic
matrix arithmetic theorem are not used as a completeness proof. Identification
of the selected rows, complete monomial coverage, checked rank certificates and
the final classification remain outstanding. `A.invariants` is partially proved,
with its original statement, evidence, hypotheses, dependencies and history kept.
All 205 other claim records and 434 previous proof modules are unchanged.

Full integrated invariant verification passed all twelve commands and all 4,958 axiom audits. All 452 frozen/reported/current hashes and nine pinned dependency revisions matched.

That target imported 448 modules with 4,958 declarations:
3,894 theorems, 1,019 definitions, 37 abbreviations and eight structures.
That inventory had 124 proved, 16 refuted, ten corrected, six partially proved,
37 unproved, ten open and three empirical records, including 43 unresolved
asserted records.

All three combined proof increments, their independent axiom audits, and all
fourteen exact module bodies with their own imports passed without warnings.
All 132 axiom sets use only propext, Classical.choice and Quot.sound. Earlier
failures concerned temporary draft elaboration or isolated import paths and
were repaired before acceptance. No existing proof or dependency was changed.
The checked archives are:

- `/tmp/kempf-ness-invariant-family-checked-v1.lean`
  Source SHA256: `a56867339551bbf5e79417b60e37757c2bf910ca6770368d2a168f9d36a82ef4`.
  Metadata SHA256: `d52b888d5683ad3196cc4a0084482cba1758a5f48137c796d81745dbcdfcdb2e`.

- `/tmp/kempf-ness-invariant-semantics-checked-v1.lean`
  Source SHA256: `51acf76591af99ecba894b3ef508ea96e7519c021ecd3e04396f5fe035244837`.
  Metadata SHA256: `bf1f6295a0baa3e52fdb85c46bb25cf7022950242e78d05f884a83da64d8ba3b`.

- `/tmp/kempf-ness-invariant-reduction-checked-v1.lean`
  Source SHA256: `22cf3b977fca8ec64f2b2bc59ce71b260c4f025385593e011d3d6b6a7c586b49`.
  Metadata SHA256: `419650e9b2c519b2aa7015b3fbac878b4efbe51ba18543b9fbb816e90ad8afb5`.

All 216 research-source fingerprints and nine pinned revisions are preserved.
The preceding complete report and inventory are archived in
`/tmp/kempf-ness-verification-before-invariant-increment.txt` and
`/tmp/kempf-ness-claims-before-invariant-increment.txt`.
<!-- end-polynomial-invariant-foundation -->

The preceding seven modules integrated 59 independently audited declarations
(45 theorems and 14 definitions), resolving `N.speed.equality` (PDF p4
Proposition 2.4) by a native counterexample and a proved correction.

The assertion that constant speed suffices for equality is false in the actual
quotient Sigma(1,1,1). State trace descends smoothly through the gauge quotient.
The global loss is F(trace(A)), where F(x+iy)=-y*tanh(x). The balanced minimal
family A=[z], B=C=[1] embeds the complex plane, and its projected A-only
velocities have exactly the Euclidean norm in the native quotient metric.
The actual Frobenius loss gradient projects to the native quotient gradient.

The global trajectory z(t)=arsinh(t-1)+i*cosh(arsinh(t-1)) solves that native
gradient equation and has speed one at every real time. Its loss is 1-t.
From time zero to two, a smooth chord in the same balanced minimal family
has length 2*arsinh(1)<2. Thus the native endpoint distance is finite and
strictly less than two, while the loss drop is two. Lean proves the explicit
negation of constant-speed sufficiency in the source's smooth-loss setting.

The corrected equivalence holds in all state and port dimensions. Along a
C1 native quotient-gradient trajectory on [a,b], a<b, equality in the speed
bound holds iff speed is constant on the entire interval and the actual
intrinsic pathELength equals the intrinsic endpoint distance. Integrating
the squared speed deviation and using continuity proves the pointwise
constant-speed condition. The distance-to-length step must also be sharp.
No global metric completeness, geodesic existence or surrogate metric is
assumed. The valid inequality `N.speed.bound` remains unchanged. Earlier
proof metadata records the equality question's status at that earlier stage;
the corrected record here resolves it.

Original statement, evidence, hypotheses and dependency history are preserved.
All 205 other claim records and 427 prior proof modules are unchanged.

Full integrated equality-correction verification passed all twelve commands and all 4,826 axiom audits. All 438 frozen/reported/current input hashes and nine pinned dependency revisions matched.

That target imported 434 modules with 4,826 declarations:
3,793 theorems, 989 definitions, 36 abbreviations and eight structures.
That inventory had 124 proved, 16 refuted, ten corrected, five partially proved,
38 unproved, ten open and three empirical records, including 43 unresolved
asserted records.

The combined proof, independent axiom audit and exact seven-module split
passed without warnings before extraction. All 59 transitive axiom sets use
only propext, Classical.choice and Quot.sound. Earlier errors were confined
to new-draft elaboration and API details. No existing proof or dependency was
changed. The checked archive is
`/tmp/kempf-ness-speed-equality-checked-v1.lean`, source SHA256
`8c519d45cdf379b62858cc3c5eebe0d7b6a955130fc6a2c051952acc0a6705ab`.
Metadata SHA256:
`e234b112ef7c936d073dc37e785bcfc050dcd87ebe4978ff41b548cc60a70088`.
All 216 research fingerprints and nine pinned revisions are preserved. The
preceding complete report and inventory are archived in
`/tmp/kempf-ness-verification-before-speed-equality-increment.txt` and
`/tmp/kempf-ness-claims-before-speed-equality-increment.txt`.

The preceding seven modules integrated 48 independently audited declarations
(38 theorems and ten definitions), proving `N.flow.closure` (PDF p10 Theorem 5.5)
and `N.speed.bound` (PDF p4 Proposition 2.4) in all stated state and port dimensions.

Every actual minimal simple-spectrum realization has a genuine local
pole/rank-one-residue chart of real dimension 2n(m+p). The actual balanced
learning trajectory satisfies a closed derivative equation whose vector
field depends only on the current pole/residue data and the loss. Balance
preservation extends the pointwise statement along the trajectory's interval
of definition. The original quotient topology and native gradient are used;
chart existence, differentiation and residue reconstruction are proved.

In a fixed modal normalization, the Gram matrix is the unique positive-definite
solution of an explicit multivariate polynomial system. Its evaluation equals
the determinant-cleared master equation; positivity proves the determinant is
nonzero and excludes spurious singular roots. The actual balanced realization
has an intertwining eigenframe with exactly that Gram. Changing the frame gives
the proved congruence law. The normalization fixes one nonzero input pivot per
mode to 1, and no extra Gram initial condition is used. Ordered pole charts are
local; rank-one residues are constrained coordinates. Global eigenvalue ordering,
global learning convergence, irreducibility and degree counts remain separate.

The speed bound uses the actual quotient metric and its intrinsic distance,
with exactly the original quotient topology. A C1 quotient-gradient trajectory
on [a,b], a<b, has loss decrease at least the squared endpoint distance divided
by b-a. Endpoint distance finiteness, speed continuity, the exact length integral
and actual loss dissipation are proved. An integrated nonnegative square proves
the energy-length inequality. The same bound follows for the projection of the
actual minimal ambient learning trajectory when initially balanced. No simple
pole, normality, SISO, global existence or metric completeness restriction is
introduced. That increment left the distinct equality assertion unresolved.

Original statements, evidence, hypotheses and dependency history are preserved.
The proved `N.spectral.chart` dependency is added for actual chart coverage.
All 204 other claim records and 420 prior proof modules are unchanged.

Full integrated spectral-closure/speed-bound verification passed all twelve commands and all 4,767 axiom audits. All 431 frozen/reported/current input hashes and nine pinned dependency revisions matched.

That target imported 427 modules with 4,767 declarations:
3,748 theorems, 975 definitions, 36 abbreviations and eight structures.
That inventory had 124 proved, 16 refuted, nine corrected, five partially proved,
39 unproved, ten open and three empirical records, including 44 unresolved
asserted records.

Both combined proofs, independent axiom audits and exact module splits all
passed without warnings before extraction. Earlier failures were confined to
the new draft and repaired through explicit manifold types and matrix-map
arguments. The speed draft additionally required explicit measure inference
and registration of the proved T3 property. All 48 transitive axiom sets use only propext, Classical.choice and
Quot.sound. The checked archive is
`/tmp/kempf-ness-spectral-closure-checked-v1.lean`, source SHA256
`4a155d65d4949595a6359b7d73ae43ddf4003cd8f52c33503daa44ccb3e15e3f`.
Metadata SHA256:
`09873fb61e07f57b9f65e9827a8fa7d75ccfe3b8daaf53ed0a1dc80d95b3968d`.
The speed-bound archive is `/tmp/kempf-ness-speed-bound-checked-v1.lean`,
source SHA256 `34b240b02a033bb77fa6936693dbf8bb22563d2160a7dcad1617616c338d6622`,
metadata SHA256 `f0f1da786004d1c0495cfb20fd67bafd72b6a3a0c5799f61f4bf9c6cd73aec4a`.
All 216 research fingerprints are preserved. The preceding complete report
and inventory are archived in
`/tmp/kempf-ness-verification-before-spectral-closure-increment.txt` and
`/tmp/kempf-ness-claims-before-spectral-closure-increment.txt`.

Six further modules integrate 67 independently audited declarations
(54 theorems and 13 definitions), proving two source claims.

`N.balance.flowconvergence` (PDF p7 Corollary 3.10 and Remark 3.11; field in
p9 Theorem 5.3) is proved in every natural state and port dimension. Every
minimal realization has a unique global forward Helmke–Moore trajectory for
the actual native inverse-orbit-Gram field. It converges to a balanced minimal
realization in the original transfer fiber, globally minimizing the original
squared Frobenius energy over that entire same-dimensional Markov fiber.

A smooth compact extension and its global solution are constructed from
finite-interval Picard–Lindelof solutions and overlap uniqueness. Markov
conservation keeps the path minimal and in the same closed orbit. Decreasing
energy confines the forward path to its compact initial-energy sublevel,
where the extension agrees with the original field. Continuity of the native
inverse-Gram lift gives a uniform speed bound by the moment norm. Exact
exponential moment decay makes the velocity integrable and yields convergence.
Global existence, compactness and the inverse bound are proved. The refuted
general-polar convexity assertion is not used. Unitary ambiguity of balanced
representatives is retained. Discrete Newton and Kirwan–Ness convergence
remain separate obligations.

`N.dictionary.elastic` (PDF p11 Remark 6.3) is proved in its inventoried
exact-operator scope. For every finite index type and symmetric nonnegative
weight matrix, the energy sum_i x_i^2+(1/2)sum_ij w_ij(x_i-x_j)^2 has actual
Frechet derivative y dot Hx and actual Hessian y dot Hz, where
H=2I+2(diag(row sums w)-w). The two terms are uniform ground springs and
pairwise shear springs. The quadratic form is positive definite and bounded
below by twice the squared Euclidean norm; constants lie in the shear kernel.
The printed inverse-square weights satisfy the hypotheses, with all off-diagonal
weights positive for distinct poles and positive sizes. Exact complexification
identifies H with the existing source Phi/Lhat definitions in every positive
dimension, without restricting to a regular polygon.

This establishes the finite spring-energy interpretation independently of
the refuted native quotient-metric identification. The reference to a 2D
elastic sheet remains an analogy. The numerical ground coefficient is the
printed value 2; no extra implication from freeness alone is asserted.

Original statements, evidence, hypotheses and dependency histories are
preserved. All 204 other claim records and 414 prior proof modules are unchanged.

Full integrated Helmke-Moore/elastic verification passed all twelve commands and all 4,719 axiom audits. All 424 frozen/reported/current input hashes and nine pinned dependency revisions matched.

The preceding target imported 420 modules with 4,719 declarations:
3,710 theorems, 965 definitions, 36 abbreviations and eight structures.
At that stage the 206-record inventory had 122 proved, 16 refuted, nine corrected,
five partially proved, 41 unproved, ten open and three empirical records,
including 46 unresolved asserted records.

The 35- and 32-declaration checked archives are
`/tmp/kempf-ness-helmke-balancing-checked-v1.lean` and
`/tmp/kempf-ness-elastic-checked-v1.lean`. Their source SHA256 values are
`c899a5cc57b7c1b6474e14837a0bcb58f14b202c023b21755332e32302916d32` and
`8b960660e669b99b65b70c4115d8fb0dfdacb529d8e5e5975f55a9c9f55f23b1`.
All 67 independent axiom sets use only propext, Classical.choice and Quot.sound.
All 216 research fingerprints are preserved. The preceding complete audit
and inventory are archived in
`/tmp/kempf-ness-verification-before-helmke-balancing-increment.txt` and
`/tmp/kempf-ness-claims-before-helmke-balancing-increment.txt`.

The preceding four modules integrated 55 independently audited declarations
(41 theorems and 14 definitions), proving two source claims.

`N.learning.multipliers`
(PDF p11 Theorem 6.6) is proved in every natural state and port dimension.

The actual real Frechet derivative of the multiplier functional is the
Frobenius pairing with the native Markov adjoint. The Lagrangian is the
original squared Frobenius energy minus twice that functional. Its actual
stationarity is equivalent to v=J_v^*theta, with explicit A, B and C equations
for the first 2n Markov coefficients. Feasibility is recorded separately.
Gauge invariance proves that these stationary realizations have zero moment.

The actual real data-fit gradient is 2*J_v^*(Markov-target). Thus the same
adjoint acts on multipliers or residuals, as asserted in the source. A fixed
constructed target gives the precise self-referential gradient statement.
The target is held constant during differentiation; the factor-two multiplier
convention is explicit. No existence of multipliers from only minimality or
balance, data-fit criticality equivalence, or convergence claim is asserted.

`N.circulant` (PDF p12 Theorem 7.3) is proved for every positive natural n,
complex center, positive radius r and equal positive sigma. The actual source
weights sqrt(sigma_i*sigma_j)/norm(lambda_i-lambda_j)^2 give a circulant Lhat.
In the standard DFT basis its matrix is exactly diagonal with entries
2+(sigma/r^2)*m*(n-m), for m=0,...,n-1. The proof connects the exponential
polygon formula to exact pole distances and a finite Fourier-sum recurrence.
The modes form a genuine basis, including the n=1 case.

This independently resolves the source-defined matrix statement. It uses the
printed definitions from Theorem 3.4 without assuming that theorem's refuted
general quotient-metric identification. The original dependency is preserved
in history and a source-definition reference. No metric, flow or curvature
identification is inferred from the matrix spectrum.

The original statements, hypotheses, evidence and prior dependency history
are preserved. The existing Markov-derivative dependency is retained; the
proved conservation and dense-adjoint claims supply the additional bridges.
All other 204 claim records are unchanged.

Full integrated multiplier/circulant verification passed all twelve commands and all 4,652 axiom audits. All 418 frozen/reported/current input hashes and nine pinned dependency revisions matched.

That default target imported 414 modules with 4,652 declarations:
3,656 theorems, 952 definitions, 36 abbreviations and eight structures.
That 206-record inventory had 120 proved, 16 refuted, nine corrected, five
partially proved, 43 unproved, ten open and three empirical records.
That stage had 48 unresolved asserted records.

Archive: `/tmp/kempf-ness-markov-circulant-checked-v1.lean`, SHA256
`9506fbaadee8273fad89992db519e647d7926aee65b0d2c63712068d029f48e3`.
All 55 combined axiom sets use only propext, Classical.choice and Quot.sound.
Both independently checked parent archives (22 and 33 declarations) are preserved.
All 410 prior proof modules and 216 research fingerprints are preserved.
The preceding complete audit and inventory are archived in
`/tmp/kempf-ness-verification-before-markov-circulant-increment.txt` and
`/tmp/kempf-ness-claims-before-markov-circulant-increment.txt`.

The preceding four modules integrated 60 independently audited declarations
(46 theorems and 14 definitions), refuting two asserted formulas.

For `N.discriminant.orbit` (PDF p8 Proposition 4.4), the balanced normal SISO
family A=diag(0,t), B=(1,1)^T, C=(1,1) is minimal for every nonzero real t.
Both residues are 1. Its native real u(2) orbit determinant is exactly
4*t^2*(t^2+2), tends to zero, and has ratio to t^2 tending to 8.
Lean proves that it does not tend to the asserted residue-size sum 2.

For `N.metric.normal` (PDF p5 Theorem 3.4), the balanced normal minimal
system A=diag(0,1), B=(1,2)^T, C=(1,2) has residues 1 and 4 and eigenframe
Gram I. On the actual pole/residue tangent with delta-lambda=(0,0) and
delta-R=(1,0), the native quotient metric is 1/6. The printed weighted
Laplacian and inverse formula give 3/10. Actual realization, residue and
quotient derivatives establish that these evaluate the same tangent.

The original assertions, hypotheses and evidence levels are preserved.
At that stage, the four dependent metric-asymptotic, conformal-flow, elastic and circulant
records remained unproved, with their obligations updated to require independent
arguments or a proved corrected metric. No orbit-volume or Ricci conclusion
is inferred. See `CORRECTIONS.md` for scope and dependent-result consequences.

Full integrated conformal-counterexample verification passed all twelve commands and all 4,597 axiom audits. All 414 frozen/reported/current input hashes and nine pinned dependency revisions matched.

That default target imported 410 modules with 4,597 declarations:
3,615 theorems, 938 definitions, 36 abbreviations and eight structures.
That 206-record inventory had 118 proved, 16 refuted, nine corrected, five
partially proved, 45 unproved, ten open and three empirical records.
That stage had 50 unresolved asserted records.

Archive: `/tmp/kempf-ness-conformal-counterexamples-checked-v1.lean`, SHA256
`ff717f9bd060c77ad03c3dda3504993305c4d2a3ba2a22db58d4fb3d4492126e`.
All 60 independent axiom sets use only propext, Classical.choice and Quot.sound.
Both immutable parent archives, all 406 prior proof modules, 200 other records
and 216 research fingerprints are preserved. The preceding complete audit and
inventory are archived in `/tmp/kempf-ness-verification-before-conformal-counterexamples-increment.txt`
and `/tmp/kempf-ness-claims-before-conformal-counterexamples-increment.txt`.

The preceding eight modules integrated 88 independently audited declarations
(58 theorems, 26 definitions and four abbreviations), completing `N.horizontal`.

The actual kernels of the native orbit adjoint form a smooth real vector bundle
over the balanced minimal locus. The total topology is inherited from the
ambient realization embedding. Explicit local frames use the jointly smooth
horizontal projector; their inverses and transition operators are proved smooth.

The bundle embeds smoothly into the actual balanced tangent bundle, with image
exactly the adjoint-zero tangent vectors. A smooth fiberwise linear retraction
splits the inclusion, whose derivative is injective. The retraction kernel is
exactly the unitary-orbit velocities. Its image is the metric orthogonal
complement of the balanced projection kernel in the original Riemannian metric.

The actual balanced projection derivative gives fiberwise continuous real
linear equivalences and a diffeomorphism onto the pullback of the actual
quotient tangent bundle. Its inverse is the native horizontal lift, now proved
smooth in the genuine pullback tangent charts. Both the inherited horizontal
topology and mathlib's original pullback topology are retained. Every natural
state and port dimension, including zero, is covered; the real fiber dimension
is `2*n*(m+p)`.

This resolves the global bundle obligation in PDF p4, section2.2, together with
the existing tangent injectivity, Gram positivity and Riemannian-submersion
proofs. The original assertion, hypotheses, dependencies and complete prior
proof history are preserved. No other claim changes status.

Full integrated horizontal-bundle verification passed all twelve commands and
all 4,537 axiom audits. All 410 frozen/reported/current input hashes and nine
pinned dependency revisions matched.
That default target imported 406 modules with 4,537 declarations:
3,569 theorems, 924 definitions, 36 abbreviations and eight structures.
That 206-record inventory had 118 proved, 14 refuted, nine corrected, five
partially proved, 47 unproved, ten open and three empirical records.
That stage had 52 unresolved asserted records.

Archive: `/tmp/kempf-ness-horizontal-bundle-checked-v1.lean`, SHA256
`f26f6b82d090294ee1c659e9b5921059cafb5a1ac47b3008b94538105d8b5ecb`.
All 88 independent axiom sets use only propext, Classical.choice and Quot.sound.
All 398 prior proof modules, 205 other claim records and 216 research fingerprints
are preserved. The completed preceding verification and inventory are archived in
`/tmp/kempf-ness-verification-before-horizontal-bundle-increment.txt` and
`/tmp/kempf-ness-claims-before-horizontal-bundle-increment.txt`.

The preceding six modules integrated 55 independently audited declarations
(44 theorems and 11 definitions), completing `N.setup.dimension`.
The earlier seven- and eighteen-declaration rational bridges are included
in these 55, not counted again.

Strict properness is proved equivalent to the conventional entrywise inequality
between numerator and denominator polynomial degrees. A common polynomial
denominator gives an exact uniform recurrence. Its finitely many initial
Hankel columns span every shifted column, proving finite Hankel rank for every
rational matrix. The intrinsic shift construction therefore gives an exact
minimal realization of every strictly proper rational transfer matrix.

McMillan degree is defined independently as the least dimension of an exact
realization. The minimum is attained and equals the intrinsic Hankel rank;
a realization is minimal exactly when its dimension equals that degree.
The quotient image is exactly the rational matrices satisfying the polynomial
strict-properness condition and having the specified McMillan degree.

The rational stratum carries coefficientwise convergence of all actual integer
Laurent coefficients, each with the usual complex topology. This definition
uses only rational functions and their expansion. The source does not specify
a topology, so this interpretation is recorded explicitly. The proved finite
frame reconstruction identifies it with the original quotient topology.
The final homeomorphism is exactly the source rational transfer map and covers
the entire fixed-degree stratum, proving the stated open-subset assertion.
All natural state and port dimensions, including zero, are covered. No simple
spectrum, SISO-only or positive-dimension assumption is added.

Together with the existing actual quotient manifold and tangent-dimension
proofs, this resolves the full source claim in PDF pp2-3, section1.1.
Its original assertion, hypotheses, dependencies and correction history remain
preserved. No other claim changes status.

Full integrated rational-stratum verification passed all twelve commands and
all 4,449 axiom audits. All 402 frozen/reported/current input hashes and nine
pinned dependency revisions matched.
That default target imported 398 modules with 4,449 declarations:
3,511 theorems, 898 definitions, 32 abbreviations and eight structures.
That 206-record inventory had 117 proved, 14 refuted, nine corrected, six
partially proved, 47 unproved, ten open and three empirical records.
That stage had 53 unresolved asserted records.

Archive: `/tmp/kempf-ness-rational-stratum-checked-v1.lean`, SHA256
`c7d3f095e3cdde05977b5f72a1924747f1abe2a30ed0eb38583210c648b960c9`.
All 55 independent axiom sets use only propext, Classical.choice and Quot.sound.
Both immutable parent archives, all 392 prior proof modules, 205 other claim
records and 216 research fingerprints are preserved. The completed preceding
verification and inventory are archived in
`/tmp/kempf-ness-verification-before-rational-stratum-increment.txt` and
`/tmp/kempf-ness-claims-before-rational-stratum-increment.txt`.

The preceding four modules integrated 66 independently audited declarations
(48 theorems, 17 definitions and one abbreviation) connecting the actual
minimal gauge quotient to the intrinsic finite-Hankel-rank stratum.

Fixed finite input and output frame combinations give Hankel pairings.
Where their determinant is nonzero, explicit formulas recover exactly the
frame-normalized minimal realization and every Markov parameter. These
continuous local reconstructions cover the coefficient image. Thus the
original quotient topology agrees with its inherited Markov product topology.

Conversely, the native span of shifted Hankel columns is invariant under
the shift. A finite-dimensional coordinate equivalence constructs explicit
A, B and C matrices. Their powers and observations are literal shifts and
evaluations; the resulting realization is controllable, observable and
reproduces every coefficient. Every realization has intrinsic Hankel rank at
most its state dimension, with equality exactly when it is minimal.

The final homeomorphism identifies the original minimal quotient with the
independently defined coefficient stratum of finite Hankel rank n. Its
coefficient function is exactly the original quotientMarkov map. All natural
state and port dimensions, including zero, are covered. The inherited
coefficient topology is retained throughout.

At that stage `N.setup.dimension` remained partially proved, with the rational-function,
strict-properness, McMillan-degree and open-subset identifications outstanding.
The six-module rational-stratum increment above now resolves these obligations.

Full integrated Hankel-stratum verification passed all twelve commands and
all 4,394 axiom audits. All 396 frozen/reported/current input hashes and nine
pinned dependency revisions matched.
That default target imported 392 modules with 4,394 declarations:
3,467 theorems, 887 definitions, 32 abbreviations and eight structures.
That 206-record inventory had 116 proved, 14 refuted, nine corrected, seven
partially proved, 47 unproved, ten open and three empirical records.
That stage had 54 unresolved asserted records.

Archive: `/tmp/kempf-ness-hankel-stratum-checked-v1.lean`, SHA256
`cad18ee0178d97f182c790c4b42e79f2b1876e11599715db45778954cad96059`.
All 66 independent axiom sets use only propext, Classical.choice and Quot.sound.
Both immutable 31-declaration parent archives are preserved verbatim.
The preceding 388 proof modules, all 205 other claim records and 216 research
fingerprints are unchanged. The completed closed-orbit verification and
inventory are preserved in
`/tmp/kempf-ness-verification-before-hankel-stratum-increment.txt` and
`/tmp/kempf-ness-claims-before-hankel-stratum-increment.txt`.

The preceding ten modules integrated the complete arbitrary-realization closed-orbit
proof: 67 independently audited declarations (63 theorems and four definitions).
`N.balance.closed` is proved, with its original statement, hypotheses,
dependencies and full prior proof history preserved.

Every point of the actual ambient orbit closure of a balanced realization
is reached by a constructed invertible state gauge. Fixed finite reachable
and dual-reachable frames preserve the reachable projector and intertwine
the state and ports at limits. A normal separated autonomous matrix has a
closed conjugacy orbit. The polynomial X times the autonomous characteristic
polynomial recovers the projector, forcing the autonomous conjugacy to
preserve it. An explicit patched unit then transports the entire triple.

Thus every balanced orbit is closed. For an arbitrary complex realization,
closedness is equivalent to containing a moment-zero representative, or
equivalently an actual orbit-energy-critical representative. Together with
the existing arbitrary-realization minimum and unitary-uniqueness theorems,
this proves the full original closed-orbit assertion. All finite state and
port dimensions, including zero, are covered without minimality assumptions.

Archive: `/tmp/kempf-ness-balanced-orbit-closed-checked-v1.lean`, SHA256
`03acae1be59bc1a75f77b3950ed5d2e75e67811aa07f8f2fa658d1a5417dd71d`.
All 67 independent axiom sets use only propext, Classical.choice and Quot.sound.
The 45 previously checked declarations are preserved verbatim within the
67-declaration archive; all parent archives and their metadata remain intact.

Full integrated closed-orbit verification passed all twelve commands and
all 4,328 axiom audits. All 392 frozen/reported/current input hashes and nine
pinned dependency revisions matched.
That default target imported 388 modules with 4,328 declarations:
3,419 theorems, 870 definitions, 31 abbreviations and eight structures.
That 206-record inventory had 116 proved, 14 refuted, nine corrected, seven
partially proved, 47 unproved, ten open and three empirical records.
That stage had 54 unresolved asserted records.

The preceding 378 proof modules, all 205 other claim records and all 216
research fingerprints are unchanged. The completed decomposition verification
and inventory are preserved in
`/tmp/kempf-ness-verification-before-balanced-orbit-closed-increment.txt` and
`/tmp/kempf-ness-claims-before-balanced-orbit-closed-increment.txt`.

The preceding seven modules integrated 69 independently audited declarations for
the balanced reachable decomposition. An actual orthonormal reachable frame
constructs a smaller balanced minimal realization with the same Markov
parameters and rational transfer. The original triple is reconstructed from
this compression and a normal autonomous complement. Normal matrices and
the complement are native semisimple endomorphisms with squarefree minimal
polynomial. The exact orthogonal projector and unobservable complement are
identified; all finite state and port dimensions are covered.

`N.balance.closed` remained partial at that decomposition stage.
The subsequent ten-module increment above discharges its full obligation.

Exact extraction and inventory/provenance checks passed. That tree had
378 modules and 4,261 declarations, with 55 unresolved asserted records.
Full integrated structural verification passed all 4,261 axiom audits and
twelve commands, with nine pinned revisions and all 382 frozen/reported/current
input hashes matched.

The preceding seven modules integrated 80 independently audited declarations
proving exact-rank Ho--Kalman recovery. Finite MIMO samples, native thin SVD
existence, full ordered SVD existence, rank-based truncation and the actual
SISO source formulas are connected to an explicit invertible gauge. All
future Markov parameters and the rational transfer are preserved. The
noisy-data, floating-point, benchmark and complexity records remain separate.

Exact extraction and inventory/provenance checks passed. That tree had
371 modules and 4,192 declarations, with 55 unresolved asserted records.
Full integrated Ho--Kalman verification passed all 4,192 axiom audits and
twelve commands, with nine pinned revisions and all 375 frozen/reported/current
input hashes matched.

The preceding three modules integrated 44 independently audited declarations.
They correct the truth sampler's uniform transient-growth claim using an
exact witness with distinct stable poles and positive off-diagonal entries.
The separate row-sum initializer is proved to contract every natural power
in the infinity norm, in every positive finite dimension with a positive
normalization divisor. All source assertions and empirical measurements are
preserved; see `CORRECTIONS.md` for the exact mathematical scope.

Exact extraction and inventory/provenance checks passed. That tree had
364 modules and 4,112 declarations, with 56 unresolved asserted records.
Full integrated sampler verification passed all 4,112 axiom audits and
twelve commands, with nine pinned revisions and all 368 frozen/reported/current
input hashes matched.

The preceding nine modules integrated 95 independently audited declarations
proving the native reduced-energy Hessian in an explicitly normalized smooth
Cayley chart. Literal source-energy identities, tangent transport, criticality,
the complete second Frechet derivative, unique Frobenius operator and its
native determinant are linked. Coverage includes every minimal balanced SISO
source realization on the simple-pole, nonzero-residue domain. Orbit volume
and quotient Ricci geometry remain unresolved.

Exact extraction and inventory/provenance checks passed. That tree had
361 modules and 4,068 declarations, with 57 unresolved asserted records.
Full integrated Hessian verification passed all 4,068 axiom audits and
twelve commands, with nine pinned revisions and all 365 frozen/reported/current
input hashes matched.

The preceding 17 modules added 185 independently audited declarations. They prove
the arbitrary-dimensional symmetric entropy determinant, the exact two-state
native orbit determinant with singular boundary cases, the general real block
and logarithm factorization, and local pluriharmonicity of the actual Markov
Hankel logarithm in complex pole/residue variables. The source symmetric
determinant is proved; the two entropy claims remain partial because the
induced orbit-volume identification is still unresolved.

All independent axiom audits, 17 module builds, extraction and provenance
preflight passed. That tree had 352 modules and 3,973 declarations.
Full integrated verification passed all 3,973 axiom audits and twelve commands,
with nine pinned revisions and all 356 frozen/reported/current hashes matched.
That stage had 58 unresolved asserted records.

The preceding three modules complete the Hamiltonian moment-map interpretation
in arbitrary finite SISO and MIMO dimensions. The Frobenius symplectic form,
actual unitary exponential velocity and bijective dual identification fix
the sign and normalization. The resulting dual-valued map is smooth and
coadjoint-equivariant, has the source matrix formula and the original zero
locus, and satisfies the native Hamiltonian derivative identity.

All 45 independent axiom checks, three module builds and provenance preflight
passed. That stage had 335 modules and 3,788 declarations. Full integrated
verification passed all 3,788 axiom audits and twelve commands, with nine pinned
revisions and all 339 frozen/reported/current input hashes matched.

The preceding eleven modules prove the SISO pole/residue determinant identity
in every finite state dimension. The actual local quotient chart and its
native derivative are constructed, and the intrinsic Hermitian metric is
identified with the full horizontal Gram. Their orbit/metric determinant
product is exactly the Vandermonde norm fourth power. Balanced-gauge
existence and unique-gauge coverage are proved; entropy and curvature retain
their separate unresolved obligations.

All 85 independent axiom checks, eleven module builds and provenance preflight
passed. That stage had 332 modules and 3,743 declarations. Full integrated
verification passed all 3,743 axiom audits and twelve commands, with nine pinned
revisions and all 336 frozen/reported/current input hashes matched.

The preceding six modules refute the unqualified MIMO determinant identity in
independent residue-entry coordinates. An exact minimal balanced example gives
product 1/16 rather than 1. Both the residue-entry chart and a normalized-factor
chart are actual smooth charts on the quotient. The second has product 1, and
their native coordinate Jacobian explains the factor of 16. The interpretation
is explicit in the inventory and `CORRECTIONS.md`; the SISO determinant is
now proved above, and the MIMO Ricci assertion remains unresolved.

All 72 independent axiom checks, six module builds and provenance preflight
passed. That stage had 321 modules and 3,658 declarations. Full integrated
verification passed all 3,658 axiom audits and twelve commands, with nine pinned
revisions and all 325 frozen/reported/current input hashes matched.

The preceding seven modules prove the complete elementary order-two metric:
the native projection removes one skew orbit direction, its correction has
exactly rank one, and its positive denominator is proved nonzero. Literal
hyperbolic matrices give the gauge, realization and lifts; the scalar parameter
is a balancing sign of the source nonnegative root. An actual balanced minimal
representative has the original rational transfer and the stated native quotient
metric. The formulas include zero shear and opposite residues.

All 53 independent axiom checks, seven module builds and provenance preflight
passed. That stage had 315 modules and 3,586 declarations. Full integrated
verification passed all 3,586 axiom audits and twelve commands, with nine pinned
revisions and all 319 frozen/reported/current input hashes matched.

The preceding eight modules prove transpose parity of holomorphic symmetric
lifts, the resulting restriction of the actual horizontal projector to complex
transpose-skew generators, and the explicit source quotient-metric formula.
The literal lift Gram blocks and Schur correction are proved from the native
spectral family, its derivatives and rational transfer. Their real pairing is
the existing quotient metric, including the stated exponential gauge. The
parity and abstract Schur reduction cover equal-port MIMO dimensions; the
explicit pole/residue block formula is the stated SISO formula. The separate
order-two specialization was then unresolved and is now proved above; entropy
and curvature claims remain separate obligations.

All 53 independent axiom checks, eight module builds and provenance preflight
passed. That stage had 308 modules and 3,533 declarations. Full integrated
verification passed all 3,533 axiom audits and twelve commands, with nine pinned
revisions and all 312 frozen/reported/current input hashes matched.

The preceding ten modules prove the four-dimensional bound of 64 projective
escape directions, exact rank-one limits in dimensions four and five, and
the generic O(2,C) exclusion of full critical blocks. They also correct the
nonreciprocal MIMO test: full transpose-gauge identification is impossible,
but a checked minimal balanced counterexample satisfies the script's two
equations with a unitary matrix. The third equation is essential unless the
unitary matrix is also symmetric. Higher-dimensional rank and all branch
counts and escape parity claims remain explicitly unresolved.

All 55 independent axiom audits, ten dependent module builds and the combined
preflight passed. That stage had 300 modules and 3,480 declarations.
Full integrated verification passed: all 3,480 axiom audits, twelve commands,
nine pinned revisions and all 304 frozen/reported/current input hashes.

The order-two Gram and minimum-energy formulas are now connected to the original
realization problem. The displayed matrix is positive definite with the source
phase, magnitude and normalized shear. Its positive square root supplies an
actual balancing gauge of a minimal realization of `r1/(X-l1)+r2/(X-l2)`;
the Gram matrix is unique and the energy is globally minimal on that fiber.
The checked value is the pole norm squares plus
`D sinh(t)^2 + 2(P cosh(t)-Q sinh(t))`. The finite-beta formula follows when
`r1+r2` is nonzero. The root and attained minimum energy are continuous across
opposite residues and zero shear, where the regular formula still applies.
The complete 186-module, 2,045-declaration audit passed with all input hashes
matched. The next four modules prove the separation limits, common-phase case,
and explicit radical reconstruction. Cardano/Ferrari formulas give four complete
quartic candidates; exact comparison selects exp(tau), whose logarithm recovers
tau. The reconstructed Gram matrix equals the original one, and every entry
lies in the radical extension of the field generated by the poles, residues and
their conjugates. This is an exact mathematical construction; its selection
uses classical comparisons. No radical expression for tau itself is asserted.
The new modules, integrated default build and full axiom audit passed for all
190 modules and 2,131 declarations. All 194 frozen, reported and
current-at-completion input hashes agree.
Four further modules prove the corrected shear expansion and native stress
linearization for arbitrary finite input/output dimensions. The energy term
needs `conj(g)`; a minimal family tending to a conformal balanced baseline
refutes the printed version with normalized error tending to -8. The corrected
quadratic has the stated unique optimum, and the source-normalized columns
give the stated denominator. This is the partial derivative in Gamma with
residue factors fixed. All four modules passed their dependent build; full
verification passed the integrated default build, dependency checks and full
axiom audit over 194 modules and 2,231 declarations. All 198 frozen, reported
and current-at-completion inputs agree. The original source statement and
correction history are preserved.
Four further modules prove the all-dimension conformal balance and minimum-energy
formulas, their actual residue and rational-transfer bridges, the two-state
pole identity, and the valid diagonal torus reduction. A minimal normalized
example refutes automatic full-master vanishing at diagonal Gamma. All four
modules build, and the full audit passed for 198 modules and 2,276 declarations.
All 202 frozen/reported/current input hashes agree. The source's adjacent
rank-deficiency assertion is now separately inventoried and remains unresolved.
The next four modules prove the actual Gram and Wirtinger derivatives of the
source profile, the Hermitian matrix stress, and equivalence of both partial
stationarity conditions with the actual realization moment map. The energy,
complex-trace reality, modal residues and rational transfer are linked
explicitly. At identity Gram the diagonal/torus equations reduce to unit
scaling magnitudes, while the off-diagonal stress is the remaining obstruction.
All 69 new declarations and the four extracted modules compile; the inventory
preflight passed. Full verification for 202 modules and 2,345 declarations
passed the default build, dependency checks and complete axiom audit.
All 206 frozen/reported/current input hashes agree.
Six further modules prove the free residual torus action and its actual
quotient, identified with the positive Gram domain through `T^-* Gamma T^-1`.
The product coordinates and quotient identification are smooth in both
directions, the quotient projection is smooth, and the actual tangent dimensions
are `n^2+2n`, `2n` and `n^2`. The profile energy factors exactly through effective
Gram. All 98 new declarations passed their dependent builds and inventory checks.
The full 208-module verification passed its default build, dependency checks and
all 2,443 declaration axiom audits. All 212 frozen/reported/current input hashes agree.
Six further modules now identify the entire minimal transfer fiber modulo actual
unitary gauge with the profile quotient, in the inherited topologies and smooth
structures. The fiber and quotient have tangent dimensions `2n^2` and `n^2`.
The inclusion is smooth with injective native derivative; the quotient projection
is smooth with surjective derivative and exactly the actual unitary-orbit
velocities as kernel. The identification realizes the source energy and covers
every fiber class. All 74 declarations and the six module builds passed, as did
the inventory/provenance checks. Full verification of the current 214 modules
and 2,517 declarations passed its default build, dependency checks and complete
axiom audit. All 218 frozen/reported/current input hashes agree.
Five further modules now construct normalized factors directly from rank-one
residue matrices and build the source minimal realization with its exact
partial-fraction transfer and port magnitudes. A normalized diagonal slice has
no nonzero infinitesimal variation with zero transfer variation. The unrestricted
global diagonal-profile reading is refuted by the minimal transfer `1/X^2`, whose
entire two-state fiber has no diagonal realization, including at balanced points.
All 27 declarations passed their targeted checks and the inventory preflight.
Full verification passed the integrated 219-module build and all 2,544
declaration axiom audits. All twelve commands and nine pinned dependency checks
passed; all 223 frozen/reported/current input hashes agree.
Five additional spectral modules now prove actual local complex pole/residue
charts of dimension `n(m+p)` through every minimal simple-spectrum realization.
The coordinate domains and inverse maps are constructed, and polynomial/rational
residue maps give compatible complex smooth coordinates with the inherited
rank-one residue topology. The local chart claim is proved and the profile claim
is complete with its explicit simple-eigenvalue correction. All 53 declarations
passed the combined probe and five-module build; inventory preflight passed.
The integrated 224-module build, Lean version, nine pinned dependency checks
and all 2,597 declaration axiom audits passed. All twelve commands succeeded;
all 228 frozen, reported and current input hashes agree.
The independent rational-stratum identification and source rank assertion
remain unresolved.
Three further modules prove eigenvector-Gram normality and duality and the
Schur inequality with its equality condition. They correct the reference's
normalized-entry invariance claim: magnitudes are invariant, while phases
transform. A checked balanced minimal SISO example changes an entry from 3/5
to -3/5 by flipping one eigenvector. All 57 new declarations passed the combined
probe and dependent module build. Preflight passed for 227 modules, 2,654
declarations and 202 records. The integrated default build, Lean version and
nine pinned dependency checks passed, as did all 2,654 declaration axiom audits.
All twelve commands succeeded and all 231 frozen/reported/current input hashes agree.

Six further modules integrate 60 declarations for general balancing and duality.
Criticality and global minimality are equivalent without minimality assumptions,
and critical representatives form one minimizing unitary orbit. The positive
balancing gauge inverts under duality, actual transfer-fiber minima agree, and
the exact dual eigenframe has inverse Gram. Coefficient conjugation proves the
actual rational-transfer identity and preservation of real-coefficient SISO
fibers. Real orthogonal involutions give the persymmetry fixed-point and balancing
identities. All six dependent module builds and inventory checks passed. Full
verification of 233 modules and 2,714 declarations passed, including all axiom
audits. All twelve commands succeeded and all 237 frozen/reported/current input
hashes agreed. The critical-orbit closedness converse remains unresolved.

Four further modules integrate 47 declarations for actual quotient duality and
real/complex determinant comparison. Duality is a real smooth involution with
the proved native derivative, horizontal lift covariance and preservation of
the existing quotient Riemannian metric. A real skew-Hermitian basis is a
complex basis of all matrices; the actual operator determinants agree, including
dimension zero, and controllability gives positivity. Theorem 4.2 is proved.
The entropy claim still requires the induced orbit-volume formula. All four
dependent builds and inventory/provenance checks passed. Full verification of
237 modules and 2,761 declarations passed all twelve commands and every axiom
audit, with all 241 frozen/reported/current-at-completion input hashes equal.

Four positive-cone modules add 72 declarations for the actual smooth canonical
metric, inversion isometry, smooth gauge energy and two-way correspondence of
native negative-gradient trajectories under duality. They preserve the identity
basepoint and give opposite gradients there, for all state and port dimensions.
The source inversion/trajectory claim is now proved. The independent audit of
all 72 declarations, the dependent build, integrated default build and inventory
preflight passed. The full 241-module, 2,833-declaration audit passed all twelve
commands; all 245 frozen/reported/current input hashes agree. Global flow
existence, convergence and geodesicity remain separate
obligations.

Four spectral modules add 72 declarations proving the exact spectral operator
formula, the normal-generator corollary and the coordinate determinant remark.
The source SISO generator normalizations and residue magnitudes are explicit;
the corresponding residue-norm formulas also hold for MIMO. The determinant
uses the actual transformed skew-Hermitian subspace and includes the positive
basis Gram factor, with equality to the native operator determinant after
normalization. All 72 independent axiom audits, all four dependent builds and
the inventory preflight passed. Full verification of 245 modules and 2,905
declarations passed all twelve commands; all 249 frozen/reported/current input
hashes agree.

Four equipartition modules add 56 declarations. A balanced minimal example
refutes the printed inverse-Gram index in Theorem 3.8's per-mode equation;
the corrected equation and its summation hold in all finite dimensions.
Explicit residue multipliers satisfy both stationarity equations, and their
actual variational normalization and contraction with the original B/C energies
are proved. All 56 independent axiom checks, four module builds and the
inventory preflight passed. The full 249-module, 2,961-declaration audit passed
all twelve commands, with all 253 frozen/reported/current input hashes agreeing.

Nine SISO Gram and reduced-energy modules add 87 checked declarations. They
prove the actual balanced Gram coninvolution, determinant and exponential
representation, the Fiedler identity and positive semidefiniteness, and equality
of attained reduced and full-orbit minima. Every reduced parameter has an actual
gauge and exactly the source energy; a full balanced minimizer lies in that
family. Square roots are consistent on the two sides. All 87 independent axiom
audits, nine dependent builds and the inventory/provenance preflight passed.
Five source records are now proved; the totally-geodesic and dimension claim
remains separate. The full 258-module, 3,048-declaration audit passed all twelve
commands, all axiom audits and the final comparison of 262 frozen/reported/current
input hashes and nine pinned revisions.

Six further modules add 71 checked declarations. They prove the actual infinite
spectral Hankel derivative and MIMO rank-two decomposition, the exact SISO
Hankel determinant, and an exact counterexample to deriving the balanced Gram
determinant from torus stationarity alone. The example is even a global minimum
of the source script's torus energy. All independent axiom audits, six module
builds and the combined inventory/provenance preflight passed. Four source
records are now proved. Full integrated verification passed all twelve commands
and 3,119 declaration axiom audits, with all 268 input hashes and nine pins matched.

Seven further modules add 69 checked declarations. They derive the native
finite and convergent infinite Gramian-flow laws, constructing the local
differentiable gauge from the source equations. They also identify the actual
gauge energy with the Brockett trace polynomial and derive its criticality
conditions from native curves in the complex special orthogonal group. Both
symmetry conditions and the source commutator equation are equivalent to that
criticality. All independent axiom audits, seven module builds and the combined
inventory/provenance preflight passed; three source records are now proved.
Full integrated verification passed for 271 modules and 3,188 declarations,
with all twelve commands, nine pins and 275 input hashes matched.

Four further modules integrate 48 checked declarations. With distinct diagonal
weights and zero linear term, the actual complex-group critical locus consists
exactly of the determinant-one signed permutations. A bijection gives its
native count `2^(n-1) * n!`, with a separate singleton proof in dimension zero.
The actual mixed second derivatives have zero kernel on all skew generators
and every actual differentiable group-curve velocity. The unperturbed count
and nondegeneracy record is proved, preserving its statement and history.
All independent axiom audits, four dependent builds and the provenance preflight
passed. Full integrated verification passed for 275 modules and 3,236
declarations, with all twelve commands, nine pinned revisions and 279 input
hashes matched. Perturbed counts and escape claims remain
separate obligations.

Eight Cayley modules add 135 checked declarations. The actual rational source
energy, upper-triangle coordinates, formal polynomial derivatives and auxiliary
denominator equation are connected to native group criticality in the exact
chart domain. A checked counterexample corrects the script's unrestricted
positivity comment, and the corrected positive chart covers the entire positive
special-orthogonal locus. The source's real-part extraction preserves the full
polynomial, and its Gaussian-integer data give integer polynomial coefficients.
All independent axiom audits, eight module builds and the provenance preflight
passed. The original Cayley record is proved; two source subclaims explicitly
record the positivity correction and coefficient proof. Full integrated
verification passed for 283 modules and 3,371 declarations. All twelve commands,
nine pinned revisions and 287 frozen/reported/current input hashes matched.

Seven escape modules add 54 checked declarations. Both native spectral
estimates, the normalized moment families and exact higher-moment exponent
threshold, explicit Lagrange reconstruction, and the interpolation inequality
are proved. Escapes are impossible in dimensions at most three; the stated
integer and real-power lower growth bounds hold in every higher dimension.
The new norm-control subclaim and the moment, interpolation and rate records
are proved. The original spectral parent retains its unresolved Gershgorin
component-counting assertion. Global branch continuation, finite solution
counts, strata and parity remain separate unresolved obligations. All 54
independent axiom audits, seven module builds and the provenance preflight
passed. Full integrated verification passed for 290 modules and 3,425
declarations. All twelve commands, nine pinned revisions and 294
frozen/reported/current input hashes matched.

Hyperbolic geometry remains unproved. The inventory has 60 unresolved asserted
obligations, alongside ten explicitly open conjectures and three empirical records.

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
fixes the gradient. The broader discrete quotient algorithm and its resolved
band-restriction subclaim remain explicit in the inventory.

The claim that a different method requires a loss-dependent preconditioner is
now refuted. A fixed real-linear operator doubles the imaginary part of the
one-state state-matrix entry and leaves B and C unchanged. It is positive,
self-adjoint and invertible, commutes with gauge changes, and preserves
horizontality. At `A=0, B=C=1`, the nonnegative squared Markov-error loss
`|CAB+(1+i)/2|^2` has actual Frobenius gradient `(1+i,0,0)`, which the operator
sends to `(1+2i,0,0)`. Their actual quotient directions are not real collinear,
including after comparison with the constructed quotient-metric gradient.
Small preconditioned steps remain balanced and minimal and strictly decrease
the loss. A generic ambient-loss bridge and squared-error derivative formulas
connect this witness to the original quotient geometry. This establishes a
different descent direction without claiming faster convergence.

The exact packed Markov algorithms are now connected to actual derivatives.
Three-diagonal matvec and adjoint matvec, finite forward storage, and the
forward tangent pass are checked for every positive state size and every
horizon, including one state and an empty horizon. The full reverse costate
is the complex adjoint in arbitrary finite SISO/MIMO dimensions. A checked
orthogonal band projection and its derivative connect the packed accumulators
to the unrestricted pass. The five stored parameter blocks have a complex-linear
embedding in native realization coordinates, so the packed JVP is the actual
complex Frechet Jacobian. The VJP substitution and complex adjoint pairing are
proved, and twice the costate pairing gives the actual real squared-error
loss derivative. This preserves the source's Wirtinger half-gradient convention.
The separate dense convolution formula is now checked against its actual
stored arrays and finite slices. The symmetric routine's forward-only arrays,
symmetrization and doubled B half-gradient are also connected to the actual
derivative. Its ordinary `(A,B)` parameter metric differs from the ambient
metric pulled back along `C=B^T`, which weights B twice; both derivative
identities are proved and the distinction is documented in `CORRECTIONS.md`.

Transpose-invariant losses have equivariant Frobenius gradients. Arbitrary
finite gradient steps and their iterates preserve the symmetric locus. For
smooth losses, a constructed gradient field and a proved ODE uniqueness
argument establish the same invariance along existing continuous flows on
convex time intervals. The SISO finite Markov fitting loss is explicitly
transpose invariant. Cost bounds remain open. The unrestricted finite-direction
interpretation is independently refuted by the exact source-routine witness below.
No floating-point, global existence, convergence or benchmark conclusion
follows from the symmetry-preservation results.

The band-restricted natural-gradient assertion is now refuted by a balanced
minimal three-state SISO witness. The actual packed source costate routine,
with horizon `K=2N=6` and its half-gradient convention, gives a quotient
direction that is not any real rescaling of the full quotient-metric gradient.
The restricted loss derivative is still correct. Separately, a smooth local
step at each fixed minimal representative has the retraction identities; from
a balanced representative it identifies every sufficiently small unrestricted
Euler update with a local quotient-gradient step. This holds in all finite
SISO/MIMO dimensions and does not identify complete unbalanced training
trajectories. The five dependent modules, integrated default build and full
axiom audit passed.

The all-dimension finite-step extrapolation has a separate MIMO counterexample.
A balanced two-state start takes a positive loss-decreasing step for the full
finite Markov fitting loss. At the resulting minimal representative, the next
ambient gradient has a quotient direction unequal to every real rescaling of
the balanced quotient-metric gradient. The explicit balancing gauge, actual
gradients and quotient-point comparison are checked. This does not substitute
the MIMO witness for an unrestricted SISO benchmark.

An independent two-state SISO witness uses the full fitting loss at horizon four.
The actual dense source half-gradient takes a positive decreasing step of 1/32
from a balanced minimal start. The new representative is minimal and has an
explicit balancing gauge. Its next projected source direction is not any real
rescaling of the quotient-metric gradient. The universal proposition quantifies
the routine's horizon; it does not claim to reproduce the benchmark harness's
K=4N, target distribution or recorded runs. The valid continuous-time parent
statement and its finite-step/preconditioner audits are now resolved.
The five new modules, integrated default build and full axiom audit passed.
At that milestone the report covered 177 modules and 1,964 declarations; all
181 frozen, reported and current-at-completion input hashes matched.

The source Gauss–Newton operator and capped CG recurrence are now checked.
The flat packing preserves all five blocks and their pairing; the actual
JVP/VJP composition is the positive damped normal operator. Its equation has
a unique solution, which minimizes the linearized squared-error model.
For a nonzero initial gradient and positive damping, every executed CG
division is safe, the returned residual is exactly `-g-Hx`, and a reported
stop meets the source threshold. The step count respects the cap; a nonempty
run decreases the linearized model. Both damping branches preserve positivity.
At zero initial gradient, the first denominator is zero before the source
stopping check, so the nonzero-denominator qualification is essential.
The preceding ten-module increment, integrated default build and full axiom audit passed.
That completed report covers 172 modules and 1,874 declarations, with all
176 frozen, reported and current input hashes matched. No tolerance guarantee
within the cap or operation-cost conclusion is inferred.

The CM parameter-gradient formula is now connected to the actual source
builder and its composed fitting loss. Distinct `x` coordinates give smoothness
and the exact real Frechet derivative of the rational CM map. Finite-sum adjoint
identities produce all four real source blocks, with the diagonal mask,
conjugations, transpose matvecs and factors of two checked. The `(x,y,u,v)`
tuple is bijective with the flat array of length `4*n`, preserving its ordinary
real dot product and the actual derivative formula. The six modules cover
every state dimension and finite horizon; their dependent build, integrated
default build and full axiom audit passed. Collision avoidance, floating-point
behavior and convergence remain separate obligations.

The actual exponential energy is now proved logarithmically convex along
`exp(tH) g` for Hermitian `H`, in all state and port dimensions. Exact minimal
two-state examples refute the source's reversed factor order and its displayed
positive-polar congruence-path claim. The corrections document records the
counterexamples and distinguishes polar factors from gauge Gram matrices.
