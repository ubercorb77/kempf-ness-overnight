# Formalization status

Whole-project status: **incomplete; goal active**.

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

The preceding seven modules integrated 69 independently audited declarations
(62 theorems and seven definitions) for the balanced reachable decomposition.
`N.balance.closed` remained partially proved at that decomposition stage,
with its original statement, hypotheses and obligation preserved.

Balanced invariant input subspaces reduce A and contain the outputs. The
actual native reachable projector has a normal autonomous complement; its
kernel is exactly the unobservable subspace. An orthonormal basis of the
reachable subspace constructs a smaller realization (E^H A E, E^H B, C E).
This compression is balanced and minimal, intertwines the state dynamics,
and preserves every Markov parameter and the native rational transfer.
Transfer/Markov equivalence is proved also for unequal state dimensions.
The original A, B and C are reconstructed from the compression and the
normal autonomous complement; the compressed order is at most the original.

Every normal matrix is proved semisimple as a native endomorphism: invariant
subspaces have invariant orthogonal complements. Its native minimal polynomial
is therefore squarefree, including for the autonomous complement. These
statements hold in all finite state and port dimensions, including zero.

At the integrated decomposition stage, semisimple conjugacy classification,
finite covariant orbit-limit data and the final closedness argument remained
outstanding. The independent checks above address the first two dependencies. No source
claim changed status in that increment; 55 asserted records remained unresolved.

Full integrated structural verification passed all twelve commands and all
4,261 axiom audits. All 382 frozen/reported/current input hashes and nine
pinned dependency revisions matched.
That default target imported 378 modules with 4,261 declarations:
3,356 theorems, 866 definitions, 31 abbreviations and eight structures.
That 206-record inventory had 115 proved, 14 refuted, nine corrected, eight
partially proved, 47 unproved, ten open and three empirical records.
That stage had 55 unresolved asserted records.

Archive: `/tmp/kempf-ness-balanced-decomposition-checked-v1.lean`, SHA256
`046d89ee6c10027872bbe00b3c1924b480fc6c342230c58a635240d3eef93f5d`.
All seven module bodies are exact extractions. The preceding 371 proof
modules, all other claim records and 216 research fingerprints are unchanged.
The completed Ho--Kalman verification and inventory are preserved in
`/tmp/kempf-ness-verification-before-balanced-decomposition-increment.txt` and
`/tmp/kempf-ness-claims-before-balanced-decomposition-increment.txt`.

The preceding seven modules integrated the 80-declaration Ho--Kalman proof
(61 theorems, 17 definitions and two structures). `A.hokalman` is proved
for exact-arithmetic noiseless recovery at the native Hankel rank.

Finite MIMO block Hankel matrices factor through the original observation
and reachability matrices. The shifted factorization constructs an actual
invertible state gauge, proving recovery of every future Markov parameter
and the rational transfer. Thin SVD existence is proved from native Hermitian
spectral theory. The square-root factors and their inverses are explicit.

For the SISO script, exactly 2*Nblock scalar samples supply both Hankel
matrices. The source's column and row slices, entrywise division formula for
A, first-column B and first-row C are identified. Full ordered square SVD
existence follows from proved orthonormal extensions and sorting. Native
rank implies positivity of the first r singular values and a zero omitted
tail, so the actual truncation satisfies the recovery theorem. Every valid
ordered SVD choice gives gauge-equivalent recovery. Minimal inputs remain
minimal and have unique gauge transport.

The original assertion, hypotheses, evidence and dependencies are preserved.
No floating-point, noisy-order-selection, benchmark or complexity guarantee
is inferred; those records and obligations remain separate.

Full integrated Ho--Kalman verification passed all twelve commands and all
4,192 axiom audits. All 375 frozen/reported/current input hashes and nine
pinned dependency revisions matched.
That default target imported 371 modules with 4,192 declarations:
3,294 theorems, 859 definitions, 31 abbreviations and eight structures.
That 206-record inventory had 115 proved, 14 refuted, nine corrected, eight
partially proved, 47 unproved, ten open and three empirical records.
It had 55 unresolved asserted records.

Archive: `/tmp/kempf-ness-ho-kalman-checked-v1.lean`, SHA256
`4d5b06d4bc9986a1a5149274d869f43d66bb5df5662df8ecb3d6f8c6135d5b11`.
All seven module bodies are exact extractions. The preceding 364 proof
modules, all other claim records and 216 research fingerprints are unchanged.
The completed sampler verification and inventory are preserved in
`/tmp/kempf-ness-verification-before-ho-kalman-increment.txt` and
`/tmp/kempf-ness-claims-before-ho-kalman-increment.txt`.

The preceding three modules integrated 44 independently checked declarations
(33 theorems and 11 definitions). `A.transient` is corrected: the source
truth sampler's uniform exp(3) transient bound is refuted, while its separate
stable initialization is proved. The exact arithmetic, actual asymmetry cap,
noise arrays, native spectral-radius normalization and packed decoding are
explicit.

At n=2 the source formula admits a raw matrix [[1,100],[1/10000,1]]. Its
native spectral radius is 11/10, and its normalized matrix has distinct
spectral values 9/10 and 81/110 with radius 9/10. The latter amplifies a
Euclidean unit input by at least 900/11 in one step, while exp(3)<27.
Both off-diagonal entries are positive. A separate triangular witness
directly refutes the universally quantified bound over the real input arrays.
The true scalar cap exp(g*n)<=exp(3) is retained.

For the separate initializer in every positive finite dimension, the
maximum of the source's absolute row radii bounds the actual packed matvec.
Scaling by 0.7/R for R>0 makes every natural power contract the infinity
norm by at most 0.7^k, and every eigenvalue has modulus at most 0.7.
The original source assertion and dependency history are preserved. No
seedwise, probabilistic or exact floating-point theorem is inferred; the
research scripts and all benchmark measurements are unchanged.

Full integrated sampler verification passed all twelve commands and all
4,112 axiom audits. All 368 frozen/reported/current input hashes and nine
pinned dependency revisions matched.
That default target imported 364 modules with 4,112 declarations:
3,233 theorems, 842 definitions, 31 abbreviations and six structures.
That 206-record inventory had 114 proved, 14 refuted, nine corrected, eight
partially proved, 48 unproved, ten open and three empirical records.
It had 56 unresolved asserted records.

Archive: `/tmp/kempf-ness-banded-transient-checked-v1.lean`, SHA256
`cadb86b8e13d683cf2370ae288d2d567ba42e7470ebcb7b48f5ca03b5f075657`.
All three module bodies are exact extractions. The preceding 361 proof
modules, 216 research fingerprints and all other claim records are preserved.
The completed 361-module verification and inventory are preserved in
`/tmp/kempf-ness-verification-before-banded-transient-increment.txt` and
`/tmp/kempf-ness-claims-before-banded-transient-increment.txt`.

The preceding nine modules integrated the complete native reduced-energy Hessian
proof: 95 declarations (81 theorems and 14 definitions). `R.entropy.hessian`
is proved with explicit chart, tangent and Frobenius normalization.
The chart E(X)=g^H Cayley(iX/2) g has an open real skew domain, is bijective
onto the positive complex-orthogonal Gram locus, and has a smooth inverse.
Its native derivative at zero is exactly X to g^H (iX) g.

Actual gauge curves have both normalized tangent velocities, and their
energy equals the literal reduced source expression. Balance proves native
criticality. The second real Frechet derivative is the Frobenius pairing
with the actual restricted orbit operator, which is the unique operator
representing this Hessian. Its native real determinant is consequently the
Hessian-operator determinant. Positivity holds in every nonzero skew
direction on the minimal simple-pole source domain.

Exact identities connect this chart with the original exponential/logarithmic
reduced-energy parameters. Spectral coverage supplies a chart for every
symmetric balanced source realization, and a unitary symmetric representative
supplies it for every minimal balanced SISO realization with the stated
rational transfer. No equality of untransported flat K-coordinate Hessians
is asserted. Induced orbit volume and quotient Ricci geometry remain separate
unresolved claims.

Full integrated Hessian verification passed all twelve commands and all
4,068 axiom audits. All 365 frozen/reported/current input hashes and nine
pinned dependency revisions matched.
That default target imported 361 modules with 4,068 declarations:
3,200 theorems, 831 definitions, 31 abbreviations and six structures.
That 206-record inventory had 114 proved, 14 refuted, eight corrected, eight
partially proved, 49 unproved, ten open and three empirical records.
It had 57 unresolved asserted records.

The accepted archive is `/tmp/kempf-ness-entropy-native-hessian-checked-v1.lean`,
SHA256 `521ec4a25a35e1a1b2a60524e805c47fd3be2c3d40fdb896965576326925f041`.
It includes the preceding 27-declaration source derivative and 46-declaration
smooth chart archives, with overlapping declarations counted only once.
All nine module bodies are exact extractions. The 352 preceding modules,
216 research fingerprints, source statements and correction histories are
unchanged. The complete 352-module verification and inventory are preserved in
`/tmp/kempf-ness-verification-before-native-hessian-increment.txt` and
`/tmp/kempf-ness-claims-before-native-hessian-increment.txt`.

The preceding seventeen modules integrated 185 independently audited declarations
(139 theorems, 44 definitions and two abbreviations). `R.entropy.symmetric`
is proved; `R.entropy.n2` and `R.entropy.factor` are partially proved, with
the induced orbit-volume interpretation explicitly unresolved.

The symmetric determinant proof covers every finite SISO dimension on the
simple-pole, nonzero-residue domain. The actual real restricted operator on
i Sym(n,R) has determinant 2^n product|r_i| |det Vandermonde|^2, equivalently
2^n |det Markov Hankel|. Its complex orthogonal transport, exact Frobenius
weights, complexification at balance, actual spectral coverage and unitary
symmetric representative are all proved. Existence supplies a minimal
balanced symmetric realization from the source pole/residue data.

The two-state proof identifies the actual real o(2) operator with Omega times
identity; the standard skew generator has norm squared 2. The native moment
entry links the signed hyperbolic parameter to the unique nonnegative source
root. Regular formulas cover opposite residues and zero shear, and the
finite-beta expression is recovered on its valid domain. The full native
u(2) determinant is 4 D |r0| |r1| Omega for every minimal balanced realization
with the stated rational transfer, using proved unitary covariance and
balanced-fiber uniqueness.

In every finite SISO dimension the actual real unitary Lie algebra splits
as real skew plus imaginary symmetric matrices. The native operators and
their real determinants split, the factors are positive on the source domain,
and their half-log formula is exactly the source Hankel/skew decomposition.
The actual Markov Hankel determinant equals an analytic nonzero polynomial
in the labeled complex poles and residues. Its logarithmic norm is real C2
and harmonic on every complex line at every base point in a common
neighborhood, using mathlib's native harmonicity and Laplacian. The actual
rational-transfer identity supplies the bridge to realization families.

All 185 new declarations passed independent axiom audits. The 17 dependent
module builds, extraction and inventory/provenance checks passed. That default
target imported 352 modules with 3,973 declarations.
Full integrated verification passed all twelve commands and all 3,973 axiom audits.
All 356 frozen/reported/current input hashes and nine pinned dependency revisions matched.
That 206-record inventory had 113 proved, 14 refuted, eight corrected, eight
partially proved, 50 unproved, ten open and three empirical records.
It had 58 unresolved asserted records. The reduced-energy Hessian is now
proved above; induced orbit volume and quotient Ricci geometry remain unresolved.

Accepted archives (overlapping base declarations are counted only once):

- `/tmp/kempf-ness-symmetric-frame-full-checked-v1.lean` (112 declarations),
  SHA256 `b1b796b04265165e8ed960083cce2481bef123f12c2a0b6d0b7449de3f16eafc`.
- `/tmp/kempf-ness-entropy-two-full-checked-v1.lean` (49 new declarations),
  SHA256 `996c97bb9ba0bc38a9e300e2cefb337fcc4cd5cd16d48fe222421b033b50120e`.
- `/tmp/kempf-ness-entropy-split-checked-v1.lean` (13 new declarations),
  SHA256 `1b5c826713b651cb380c256a282d9b3a65091e0a3349f9752d0a7f6d38c5be35`.
- `/tmp/kempf-ness-hankel-pluriharmonic-checked-v1.lean` (11 declarations),
  SHA256 `69b60102da7b75a2c0047941b954ae6c1687311141bd57d817b4df48dde59e6b`.

All 335 preceding proof modules, 216 research fingerprints, original source
statements and correction histories are preserved. The completed 335-module
report and inventory are preserved in
`/tmp/kempf-ness-verification-before-entropy-increment.txt`
(SHA256 `fd4acae878dff62f662863084acd823f0162c28907b61048e651525adcc83117`) and
`/tmp/kempf-ness-claims-before-entropy-increment.txt`
(SHA256 `7730cb079acd2d841297e302405d1579f18afdf5203b6bd21d92d0319ae1fb19`). That full verification passed all 3,788 axiom audits
and twelve commands, with all 339 frozen/reported/current input hashes and
nine pinned dependency revisions matched.

The preceding three modules integrated 45 independently audited declarations
(31 theorems and 14 definitions). `N.moment` is proved in all finite state
and input/output dimensions, including zero, without minimality or balance.
The native Frobenius symplectic form is alternating, nondegenerate, smooth,
closed in affine coordinates and invariant under unitary gauges. The
fundamental vector field is the actual derivative of the unitary exponential
gauge curve, and the source matrix formula satisfies the Hamiltonian identity.

Hermitian matrices identify bijectively with the real algebraic and continuous
unitary Lie-algebra dual. The convention is omega = Im Frobenius and
Phi(H)(X) = Im Frobenius(X,H)/2, so d<Phi(mu),X>(w) = omega(T(X),w).
The source matrix mu = [A,A^H]+BB^H-C^HC and norm energy are unchanged.
The dual-valued map is smooth and coadjoint-equivariant, and its zero locus
equals the existing MomentZero predicate. The preceding actual Hermitian
gauge-energy derivative and criticality equivalence are retained.

All 45 independent axiom audits, three dependent module builds and the
inventory/provenance preflight passed. That stage had 335 modules and 3,788
declarations; its 206-record inventory had 59 unresolved asserted records.
Whole-project formalization was incomplete.
Full integrated verification passed all twelve commands and all 3,788 axiom audits.
All 339 frozen/reported/current input hashes and nine pinned dependency revisions matched.

The accepted archive is `/tmp/kempf-ness-hamiltonian-checked-v1.lean`,
SHA256 `fc6f4cee51339f9f14497fadabdc23459a041acfe2586c052efaf80b94da9c16`.
All 332 preceding proof modules, 216 research fingerprints, original source
statements, dependencies and correction histories are preserved.

The completed 332-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-hamiltonian-increment.txt`
(SHA256 `5ed48987353c2a4cf1895d1bbc3e395e138838f9a819b44ffd5f6a389dd7b0aa`) and
`/tmp/kempf-ness-claims-before-hamiltonian-increment.txt`
(SHA256 `7cdf65e196ce9dc600d6929f280222f296a1c093c1d7a6a5dac6753e3e0f48be`). Its full verification passed all 3,743 axiom
audits and twelve commands, with all 336 frozen/reported/current input hashes
and nine pinned dependency revisions matched.

The preceding eleven modules integrated 85 independently audited declarations
(57 theorems, 27 definitions and one abbreviation). `R.frame.siso` is proved
in every finite state dimension. For distinct labeled complex poles and
nonzero residues, the canonical normalized realization has the original
rational transfer, and its orbit/lift frame has squared determinant |V|^4.
Native state-adjoint and full ambient gauge matrices have determinant one,
so the identity transports to every invertible gauge.

The fixed-gauge pole/residue family is complex smooth, and its actual
derivatives are the displayed lifts. Its quotient derivative is bijective;
the inverse function theorem constructs a genuine local quotient chart
with smooth inverse. The derivative of that actual chart is identified
explicitly. The complex Hermitian pairing is reconstructed from the
existing intrinsic real quotient metric and proved equal to the full
horizontal Frobenius pairing. Consequently the intrinsic coordinate
metric, evaluated on the chart derivative, is the positive-definite
horizontal Gram and satisfies det_C(T*T) det(h)=|V|^4 at every balanced gauge.

A final theorem supplies a balanced gauge and such a chart from the stated
pole/residue hypotheses. Unique-gauge coverage links every same-order
realization with this rational transfer to the canonical family. No real
residue or phase restriction is introduced. These are local labeled
coordinates; no global ordering of poles is assumed. The separate entropy,
curvature and MIMO consequences retain their existing obligations.

All 85 independent axiom checks, eleven dependent module builds and the
inventory/provenance preflight passed. That stage had 332 modules and 3,743
declarations; its 206-record inventory had 60 unresolved asserted records.
Whole-project formalization was incomplete.
Full integrated verification passed all twelve commands and all 3,743 axiom audits.
All 336 frozen/reported/current input hashes and nine pinned dependency revisions matched.

The accepted archive is `/tmp/kempf-ness-siso-frame-full-checked-v1.lean`,
SHA256 `b78c52f2609c9ab878cb5f31bb6f40b1f009c35a56d8a50883ebfc2fa0e15fee`. It includes the preceding 46-declaration
frame/gauge archive, SHA256
`8cb3ebaf0d9f5629a0bde5d1842682fa196d2fe6adabfec070445ab629be677d`;
those declarations are counted once. All 321 preceding proof modules,
216 research fingerprints, original statements and dependencies are preserved.

The completed 321-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-siso-frame-increment.txt`
(SHA256 `85ec2cb370df3e07312b6fe47303618cf949b88b42d388f800059de48ca1e92a`) and
`/tmp/kempf-ness-claims-before-siso-frame-increment.txt`
(SHA256 `f594f0e371187a6af62884c4433385bc118981972d08206cf9e317fae024cdbb`). Its full verification passed all 3,658
axiom audits and twelve commands, with all 325 frozen/reported/current
hashes and nine pinned dependency revisions matched.

The preceding six modules integrated 72 independently audited declarations
(51 theorems and 21 definitions). `R.frame.mimo` is refuted in independent
actual residue-entry coordinates. A minimal balanced one-state two-port
realization has A=0, B=[2,0], C=[2;0]. Its pole is zero and its rank-one
residue is [[4,0],[0,0]]. The actual quotient metric in coordinates
(lambda,R00,R01,R10) has Hermitian Gram diag(1,1/8,1/4,1/4).
Its determinant is 1/128 and the orbit Gram determinant is 8, so their
product is 1/16 instead of the single-pole Vandermonde term 1.

The family has the stated rational transfer and native derivatives. Its
quotient tangent map is bijective, and the inverse function theorem gives
an actual smooth local quotient chart. A second such chart uses
(lambda,R00,R01/R00,R10); its metric determinant is 1/8 and its product is
1 at the same point. The native coordinate Jacobian diag(1,1,4,1) has
determinant 4, and its squared norm 16 exactly relates the two metric
determinants. The source must specify a MIMO residue chart and its Jacobian.
The refutation does not exclude every normalized-factor-coordinate version,
and it does not refute the separate SISO determinant or MIMO Ricci assertion.
At that stage both records retained their unresolved status; the SISO result
is now proved above, while the MIMO Ricci assertion remains unresolved.

All 72 independent axiom checks, six dependent module builds and the
inventory/provenance preflight passed. That stage had 321 modules,
3,658 declarations and 206 records; 61 asserted records remained
unresolved. Whole-project formalization was incomplete.
Full integrated verification passed all twelve commands and all 3,658 axiom audits.
All 325 frozen/reported/current input hashes and nine pinned dependency revisions matched.

The accepted archive is `/tmp/kempf-ness-mimo-frame-full-checked-v1.lean`,
SHA256 `9e00b7a77b4c87d37375b7dd46b932c6e6673b4bc875a63e2048e5b1bb1040bd`. It includes the preceding 44-declaration
residue-chart archive, SHA256
`fc7f5eb31bec05401aa635842ba7c78e6b2b629155cae1445b594afb5ff70e17`;
those declarations are counted once. All 315 preceding proof modules,
216 research fingerprints, original statements and dependencies are preserved.

The completed 315-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-mimo-frame-increment.txt`
(SHA256 `1f78aad1832f158c0dfbc701cff77d50eea95c6b799ca065492ee2f381be0f71`) and
`/tmp/kempf-ness-claims-before-mimo-frame-increment.txt`
(SHA256 `678644a1c3bd60e947f08fa5069d28da4d7819e8d50853642c8db3b69dfd2ec7`). Its full verification passed all 3,586
axiom audits and twelve commands, with all 319 frozen/reported/current
hashes and nine pinned dependency revisions matched.

The preceding seven modules integrated 53 independently audited declarations
(45 theorems and eight definitions). `R.metric.n2` is proved. The actual
two-state horizontal projector removes one explicit complex skew orbit
direction. Its squared norm is positive, and a nonzero source residue
coupling proves that the correction has exactly complex rank one.

The native matrix exponential and half-exponential gauge are evaluated as
the literal two-by-two cosh/sinh matrices. They give elementary formulas
for the realization, pole/residue lifts, lift Gram and corrected metric.
The full complex horizontal pairings equal that formula, and its real part
is the actual quotient Riemannian metric. The canonical-gauge bridge and
uniqueness of the balanced Gram identify the parameter with one of the two
signs of the nonnegative source root. Existence supplies a balancing sign
for every consistent residue square-root choice. The bundled theorem
includes the original rational transfer, an actual balanced minimal
representative, the quotient metric, exact rank one and a positive denominator.
Zero shear and opposite residues are included; no finite-beta hypothesis
is imposed. The elementary four-coordinate formula is the source SISO
statement; the one-generator projection identity covers every equal-port
two-state symmetric system.

All 53 independent axiom checks, seven dependent module builds and the
inventory/provenance preflight passed. That stage had 315 modules,
3,586 declarations and 206 records; 62 asserted records remained
unresolved. Whole-project formalization was incomplete.
Full integrated verification passed all twelve commands and all 3,586 axiom audits.
All 319 frozen/reported/current input hashes and nine pinned dependency revisions matched.

The accepted archive is `/tmp/kempf-ness-metric-two-full-checked-v1.lean`,
SHA256 `8627c604eedf8348e50edd2e1482a3a4c97ebf7f8970da3576293bb5abbbf3a8`.
It includes the preceding 23-declaration projection/rank archive, SHA256
`d57cda9a8b0d1251c8aa1fd9243e9df023040545fd545a508996f5791bcafef1`;
those declarations are not counted twice. All 308 preceding proof modules,
216 research fingerprints, source assertions and dependencies are preserved.

The completed 308-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-metric-two-increment.txt`
(SHA256 `e10301cb8a3a90787d1a894ce13046e5e2720844d33184ea190f658ead3c066b`) and
`/tmp/kempf-ness-claims-before-metric-two-increment.txt`
(SHA256 `beea27537248c0fc7cbbd811cddd8f432854464e8e929a2faed64aaa99fc15e4`). Its full verification passed all 3,533
axiom audits and twelve commands, with all 312 frozen/reported/current
hashes and nine pinned dependency revisions matched.

The preceding eight modules integrated 53 independently audited declarations
(46 theorems and seven definitions). `R.metric.parity` and `R.metric.formula`
are proved. The native adjoint and inverse orbit operator show that an even
lift at a symmetric realization has a transpose-skew vertical generator.
This identifies the actual full horizontal projection with projection away
from the complex transpose-skew orbit directions. Symmetric generators give
odd tangents orthogonal to even lifts. Native complex derivatives prove
evenness for every locally symmetric holomorphic family. These parity and
projection results include all finite equal-port MIMO dimensions.

The explicit source SISO spectral family has its actual rational transfer
with residues psi_i^2, and native derivatives justify dpsi_i=dR_i/(2 psi_i).
Its lift Gram has exactly the two stated blocks and zero mixed blocks.
A concrete complete frame for the transpose-skew matrices has positive
definite orbit Gram. Its native projector gives the complex Schur formula
for horizontal lift pairings, whose real part is the actual quotient metric.
The half-exponential gauge identifies E with exp(iK), for real skew K.
This proved the source formula. At that stage the separate order-two
specialization remained in `R.metric.n2`; the increment above now resolves it.
Entropy and curvature assertions remain separate obligations.

All 53 independent axiom checks, eight dependent module builds and the
inventory/provenance preflight passed. That stage had 308 modules,
3,533 declarations and 206 records; 63 asserted records remained
unresolved. Whole-project formalization was incomplete.
Full integrated verification passed all twelve commands and all 3,533 axiom audits.
All 312 frozen/reported/current input hashes and nine pinned dependency revisions matched.

The complete accepted archive is `/tmp/kempf-ness-metric-full-checked-v1.lean`,
SHA256 `c6db9b50adff57d89c9130e7b342327341adcbf76170e1af0b3c9ba504dd8d4b`.
It includes the earlier 22-declaration parity archive, SHA256
`ffc3a018fb20826e6bcb45d7354bce4a5498ed9b498461bbbabf29ec8cd806e8`;
those declarations are not counted twice. All 300 preceding proof modules,
216 research fingerprints, original assertions, dependencies and source
history are preserved.

The completed 300-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-metric-increment.txt`
(SHA256 `de41c5e00afa4edc3cf4dea3ab125eebb39b50027beec8ec51b89f3165c2cbfe`) and
`/tmp/kempf-ness-claims-before-metric-increment.txt`
(SHA256 `88b69dcac5823e4d2ab84970123d6ef6a24ce350c5cd5fb041eed6d5eb585a4e`). Its full verification passed all 3,480
axiom checks and twelve commands, and the final check matched all 304
frozen/reported/current input hashes and nine pinned revisions.

Ten further modules integrate 55 independently audited declarations
(46 theorems and nine definitions). Corollary 8.1 is proved using explicit
Vandermonde weights, native outer-product factorization, nonzero global
scaling, and a finite subset of mathlib projective space with at most 64
points. Every actual normalized four-dimensional escape limit belongs to
that set. Exact normalized limits in dimension five also have rank one:
the three moment equations force all two-by-two minors to vanish. The
notebook's finite-precision rank observations are preserved; rank two cannot
be the exact limit under these hypotheses. The unrestricted rank-one wording
for dimensions at least six remains an explicit partial obligation.

The generic weighted quadratic problem has no full critical point on either
component of O(2,C). The exceptional weights are the zero set of the explicit
nonzero polynomial X00+X11-X01-X10. Native curve derivatives and orthogonality
give diagonal or antidiagonal critical matrices, and the full-point set is
empty. This proves the source C2=0 statement without assuming the unproved
larger-dimensional block-counting argument.

The nonreciprocal intertwiner assertion is corrected. Full transpose-gauge
identification forces rational reciprocity in every dimension. The source
script's two equations alone do not: A=0, B=I, C=J^T and U=J, with
J=[[0,-1],[1,0]], form a checked minimal balanced nonreciprocal example.
The third realization equation fails. Requiring a symmetric unitary U
restores the two-equation obstruction. The source script and its measured
outcomes are unchanged; the counterexample has repeated state eigenvalues.

All 55 independent axiom audits, ten dependent module builds and the combined
inventory/provenance preflight passed. That stage had 300 modules, 3,480
declarations and 206 records; 65 asserted records remained unresolved. The
whole-project formalization was incomplete. Full integrated verification passed all twelve commands and all 3,480 axiom audits.
All 304 frozen/reported/current input hashes and nine pinned dependency revisions matched.

The three accepted archives are `/tmp/kempf-ness-escape-five-checked-v1.lean`
(28 declarations; SHA256 `7eaced74d8ab00baba4c325df163a05d033463d4e8fe6d53cfd1ec7f87741d73`),
`/tmp/kempf-ness-weighted-two-checked-v1.lean`
(13; SHA256 `8d88463996b323e3af14f632e94f9a0c6cb73833d94d61d40db17fe560f2f154`), and
`/tmp/kempf-ness-nonreciprocal-checked-v1.lean`
(14; SHA256 `8ec5286a9791a364ba937d4d4cd79808c86fb8fe3d31c9e056b504b42ddd1876`).
The preceding 22-declaration Vandermonde archive is included in the 28;
it is not counted again. All 290 preceding proof modules, 216 research
fingerprints, original statements and notebook history are preserved.

The completed 290-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-escape-directions-audit.json`
(SHA256 `7d10ac7708746ba7a5d05827335fdcec7999654f07736568034d036345614863`) and
`/tmp/kempf-ness-claims-before-escape-directions-audit.json`
(SHA256 `db25429833018d9718c655b1e0d777bce7f0d2fd78772aa586052653408d8cb3`).
That verification passed all 3,425 axiom audits and all twelve commands;
all 294 frozen/reported/current input hashes and nine pinned revisions matched.

Nine SISO Gram and reduced-energy modules integrate 87 checked declarations
(76 theorems and 11 definitions). The actual canonical realization has the
prescribed residues and rational transfer, is minimal for distinct poles and
nonzero residues, and has a unique positive balanced Gram. An actual symmetric
modal factor proves its coninvolution and determinant, including independence
of the poles. Native matrix logarithm and exponential give its representation
using every consistent choice of residue square roots and a real skew matrix.
The Fiedler excess matrix is Hermitian positive semidefinite with zero row sums;
its exact quadratic form is identified with the actual pole-energy excess.

Every skew parameter gives an actual gauge with exactly the displayed source
reduced energy, whose complex expression is proved real. A balanced full-orbit
minimizer belongs to this family, so both energy ranges have the identical
attained least element. The five records `R.coninvolution`, `R.gram.determinant`,
`R.gram.exponential`, `R.fiedler` and `R.reduced.energy` are now proved. Their
original statements, hypotheses, evidence and prior histories are retained.
The separate totally-geodesic slice and dimension claim remains unresolved.
The 87-declaration independent axiom audit, all nine dependent module builds
and inventory/provenance preflight passed. Full integrated verification passed
all twelve commands and all 3,048 axiom audits. All 262 frozen/reported/current
input hashes and nine pinned dependency revisions agreed at completion.

Six further modules integrate 71 checked declarations (59 theorems and 12
definitions). Five Hankel modules prove the spectral entry formula and native
derivative in all finite state and port dimensions, the exact infinite
Hankel-variation decomposition into pole-indexed rank-at-most-two maps, and
the SISO determinant and absolute determinant with the Vandermonde convention
explicit. Actual rational-transfer equality transports the determinant to the
original realization. Local pivots construct the MIMO residue derivatives;
cardinal rank bounds the full infinite range, not only finite truncations.
The three records `N.hankel.spectral`, `N.hankel.rank` and `R.hankel.det` are proved.

The sixth module proves `E.torusinsufficient`. A minimal two-state SISO
realization with poles 1,2 and residues 8/5,8/5 has positive normalized
eigenframe Gram [[1,3/5],[3/5,1]]. The literal torus equations and actual native
profile derivative vanish, and the source script's port energy attains a
global torus minimum there. Nevertheless det(Gamma)=16/25 while the residue
norm product is 64/25. The full realization is not balanced. This proves the
source's negative claim; it does not refute the full balanced determinant
identity. No numerical minimizer is used.

All 71 independent declaration axiom audits, six dependent module builds and
the combined inventory/provenance preflight passed. All four prior claim
histories, 258 preceding proof modules and 216 research fingerprints are
preserved. Full integrated verification passed for all 264 modules and 3,119
declarations. All twelve commands, nine pinned revisions and the final
comparison of 268 frozen/reported/current input hashes passed. The 42-declaration Hankel archive is
`/tmp/kempf-ness-hankel-native-checked-v1.lean`, SHA256
`48aa1932e891d9ac8cba35b6a13f4ab6550c5862ce24d4a5903ee75f2eb5157c`.
The 29-declaration torus archive is
`/tmp/kempf-ness-torus-determinant-checked-v1.lean`, SHA256
`0a3bf9d68753fed818a001e6f2bdc41cba87d5246ba2a270e337c59e5bc1a319`.
The earlier 27 Hankel declarations are included in the 42, not counted again.

Four further modules integrate 27 checked Gramian declarations (23 theorems
and four definitions). The actual infinite sums of forward and dual Krylov
outer products obey gauge congruence whenever the respective series converges.
For arbitrary realization paths satisfying the source gauge velocity equations,
every Krylov outer product and finite partial Gramian has the stated native
derivative in every state and port dimension.

For minimal source-flow paths on an open time interval, conserved Markov
parameters construct a local gauge through identity. A reachable frame proves
its native derivative is the actual generator. The two infinite-Gramian
sandwich laws follow at each time with convergent series, without assuming
a differentiable gauge representation or interchanging differentiation and
infinite sums. Minimality is the reference notes' setup on printed page 2;
normality and simple spectrum are not assumed. `N.flow.gramians` is proved.
All 27 independent axiom audits, four dependent builds and the intermediate
inventory/provenance preflight passed. The archive is
`/tmp/kempf-ness-gramian-source-flow-checked-v1.lean`, SHA256
`0387daf2b6a3e216c5e9aa75f4b590baec26d43b27b90ed44dbbe64f31fae1c8`.
It includes the earlier 23-declaration Gramian archive; those counts are not
added again.

Three Brockett modules integrate 42 checked declarations (38 theorems and
four definitions). The actual source gauge energy equals the trace polynomial
with its specified rank-one coefficients; the script's constant offset is
explicit. Complex skew exponentials belong to the native special orthogonal
group, including determinant one. The polynomial has its native complex
derivative and is holomorphically smooth.

Criticality is defined through vanishing native derivatives along every
differentiable curve in the actual group near the point. Differentiating
orthogonality characterizes every velocity, and exponential curves realize
all skew generators. The trace pairing then proves equivalence with both
`E^T G` and `G E^T` symmetric and with the exact epsilon commutator equation
used in Lemma 7. No stationary equation or tangent characterization is
assumed. `R.brockett.identity` and `R.escape.critical` are proved in every
finite dimension, with no distinct-weight restriction needed for these identities.
The unperturbed count and nondegeneracy are proved in the following increment.
Escape estimates, generic-linear equivalence and Galois claims remain unresolved.

All 42 independent axiom audits, three dependent module builds and the combined
inventory/provenance preflight passed. The archive is
`/tmp/kempf-ness-brockett-critical-checked-v1.lean`, SHA256
`460e2f7ef8547046e141124e580eb9a5f14c64b5b80dd5a4b46d7fb5a32dc048`.
It includes the earlier 24-declaration Brockett archive, SHA256
`7bd3e6035c30a9e96ca8d577c55be85143ac0d92adb525aa2f737318ab75e79e`.
The combined increment adds 69 declarations in seven modules and resolves
three source records, preserving every original statement and prior history.
Full integrated verification passed for 271 modules and 3,188 declarations.
All twelve commands, nine pinned revisions, permitted axiom sets and 275
frozen/reported/current-at-completion input hashes passed the final check.

Independent signed-permutation work passes all 13 declarations (12 theorems
and one definition) and their axiom audits. With both diagonal weight lists
injective, the actual zero-linear-term critical locus is exactly the complex
signed permutation matrices whose permutation sign times the product of row
signs is one. Each nonzero entry is proved to be 1 or -1. The proof constructs
the permutation from nonzero rows and orthogonality; it does not assume that
the diagonalized weight list is already injective. The complete archive is
`/tmp/kempf-ness-brockett-permutation-checked-v1.lean`, SHA256
`aba73e25f5d96e2c6aba5301c5a1d52374fc1847946e76c77c0241aad42511f9`.
The complete independent classification/count increment now passes 29 declarations
(24 theorems and five definitions), including those 13, and every axiom audit.
The determinant character on permutations and integer-unit sign vectors has
the required kernel size. An explicit bijection identifies that kernel with
the actual native critical locus, giving `2^(n-1) * n!` in every finite
dimension, with the zero-dimensional case proved separately. The full archive
is `/tmp/kempf-ness-brockett-count-checked-v1.lean`, SHA256
`e8949bb2afd9c63c875d656ac1945c865d0ff0c67f4f2097f502c1b4721af56a`.
These 29 declarations are included in the integrated 48-declaration increment
below. The native Hessian obligation is discharged there;
`R.brockett.permutations` is now proved in the inventory. No generic-perturbation
count or balanced-solution degree is inferred.

Independent critical-equation linearization passes nine declarations (seven
theorems and two definitions) and all axiom audits. It differentiates the
actual commutator residual along complex realization-matrix curves. At a point
where `E^T D_u E = D_d`, the native derivative along `E exp(tX)` has entry
`(d_i-d_j)(v_j-v_i) X_ij` for skew `X`. Distinct `d` and `v` give zero kernel
on all skew matrices. The archive is
`/tmp/kempf-ness-brockett-linearization-checked-v1.lean`, SHA256
`c38b84b540f01c5f3ba4088f7272c3d28a4ea6a83fbff491e8177dac9e7d4b12`.
These nine declarations are separate from the 29 classification/count
declarations and are included in the integrated 48-declaration increment.

Four new modules integrate 48 declarations (40 theorems, eight definitions),
including those 29 and nine, after every independent axiom audit passed. The
Hessian is the actual iterated native complex derivative of the energy on
`E exp(tX) exp(zY)`. These two-parameter curves lie in the actual special
orthogonal group. Its exact trace formula identifies the second derivative
with the checked critical-equation linearization. At each unperturbed critical
point, the mixed form has zero kernel on all skew generators. The full curve
velocity characterization then proves zero kernel for every differentiable
group-curve velocity, rather than only for a selected list of directions.
The archive is `/tmp/kempf-ness-brockett-hessian-checked-v1.lean`, SHA256
`5b5fdaee20770cc6c2ce5083323eb9f5920077a1b8cd68737369f5266eb7a663`.
The completed 271-module audit and its 275 input hashes were checked before
extraction. All four dependent module builds and the inventory/provenance
preflight passed. `R.brockett.permutations` is proved with its original source
statement, hypotheses, evidence level and previous history preserved.
Its dependency graph now records both proved native energy and criticality
results. Full integrated verification passed for 275 modules and 3,236
declarations. All twelve commands, nine pinned revisions, permitted axiom sets
and 279 frozen/reported/current input hashes matched. The 48 declarations are
counted once; their component archives are not additional results.

Eight Cayley modules integrate 135 checked declarations (110 theorems,
24 definitions and one abbreviation). The complex Cayley transform is a
bijection from skew matrices with nonzero `det(I-X)` onto the actual special
orthogonal matrices with nonzero `det(E+I)`. Both maps have native complex
curve derivatives. Pulling every actual group curve through the inverse
identifies group criticality with the vanishing skew directional derivatives.
The explicit upper-triangle parameter space has cardinality `n(n-1)/2`.

The determinant and adjugate construct the actual source rational numerator,
including its constant offset. Native coordinate partials equal formal
polynomial derivatives. The source equations `D*pderiv(N)-2*N*pderiv(D)=0`
together with `t*D-1=0` are equivalent to native group criticality in the
specified chart; the auxiliary variable is uniquely `1/D`. `R.cayley` is
proved with its original statement, hypotheses, evidence and previous history
retained. This pointwise solution equivalence does not assert an eliminant
degree, coverage of excluded complex points, a generic count or a Galois group.

The newly separated `R.cayley.positive_domain` is corrected. The exact real-skew
matrix `[[0,2],[-2,0]]` has invertible Cayley denominator but gives a Hermitian,
determinant-one orthogonal transform with diagonal entries `-5/3`; it is not
positive definite. The corrected positive domain is exactly positivity of
`I-X`. It maps bijectively onto the full positive-definite special-orthogonal
locus, whose inverse parameter is `iK` with real skew `K`. The source script
comment is preserved, with its checked refutation in `CORRECTIONS.md`.

The newly separated `R.cayley.coefficients` is proved. For arbitrary complex
source data with their true conjugates, numerator and denominator coefficients
are real. Coefficientwise real-part extraction reconstructs the full complex
polynomials and their partial derivatives. For the Gaussian-integer inputs
actually generated by the script, both polynomials have integer coefficients.
Native integer polynomial representatives and their derivative-equation
compatibility are proved. Good reduction and specialization remain separate.

All 135 independent axiom audits, eight dependent module builds and the
inventory/provenance preflight passed. The full archive is
`/tmp/kempf-ness-cayley-full-checked-v1.lean`, SHA256
`5f43d9b10d64f3252311edaccf365a51262f338b5cd49466e342f7db65ecca22`. It includes the preceding 43, 60 and 96-declaration
archives; these counts are not added again. All 275 preceding proof modules
and 216 research-source fingerprints are unchanged. Full integrated
verification passed for 283 modules and 3,371 declarations. All twelve commands,
nine pinned revisions and 287 frozen/reported/current input hashes matched.

Seven escape modules integrate 54 checked declarations (50 theorems and
four definitions). Compactness of normalized matrix/root pairs gives a uniform
spectral norm estimate. The native critical equations then give both source
sandwich bounds, with a fixed positive constant in every finite dimension.
Actual orthogonal conjugation identifies all natural powers with the weighted
moments. These results form the proved `R.escape.normcontrol` subclaim.

`R.escape.moments` is proved. Both native normalized moment families tend to
zero for orders zero, one and two, and every actual convergent normalized
direction has norm one and obeys both source weighted isotropy equations.
Positive two-sided power-law bounds give the full matrix Big-O exponent
`k-g*(k-2)`. The proof derives `g>1` for escaping families and proves the exact
cutoff `k<2*g/(g-1)`. A native positive asymptotic-scale limit supplies the
two-sided bounds, connecting the source asymptotic notation to the theorem.

`R.escape.interpolation` is proved. Actual Lagrange basis polynomials recover
the coordinate projections and each native row outer product. Operator-norm
comparisons give the stated `norm(E)^2 <= C*(norm(epsilon)*norm(E)+1)^(n-1)`
inequality in every finite dimension, including zero.

`R.escape.rate` is proved. The control product `norm(epsilon)*norm(E)` tends
to infinity along escaping critical families. The resulting homogeneous bound
excludes escapes for dimensions at most three. In dimensions at least four it
gives both the integer-power inequality and the exact real-power lower growth
exponent; the deformation parameter is eventually nonzero.

The original composite `R.escape.spectralbound` remains partially proved.
Its norm-control conclusion has the alternative checked proof above; the
source's Gershgorin component-counting and diagonal-proximity assertion remains
an explicit obligation. Its original statement, evidence, hypotheses and
history are preserved. The global continuation/branch-counting arguments,
`d2=4`, `d3=24`, higher-dimensional counts, strata and parity remain unresolved.
The new source dependency graph uses the proved norm-control subclaim; it
does not assume the unresolved component-counting assertion.

All 54 independent declaration axiom audits, seven dependent module builds
and the inventory/provenance preflight passed. The full archive is
`/tmp/kempf-ness-escape-full-checked-v1.lean`, SHA256
`b9757ca450e29cf1dd914aa85b3019c79f78883ce91d52915f7fec1135cb083d`. It includes the preceding 18, 29, 38 and
45-declaration archives; these counts are not added again. All 283 preceding
proof modules and 216 research-source fingerprints are unchanged. Full
integrated verification passed all 3,425 axiom audits and all twelve commands.
The final check matched all 294 frozen/reported/current inputs and nine pinned revisions.

The integrated reduced-minimum source archive is
`/tmp/kempf-ness-reduced-minimum-checked-v1.lean`, SHA256
`80455c2f4da68d65d2d78da9fcd813a7840057032e72aa361d59399fcf285583`.
It includes the earlier 25-declaration Gram, 43-declaration exponential,
13-declaration Fiedler and ten-declaration half-exponential increments;
these overlapping counts are not added again. All checked proof bodies are
preserved in the nine modules, default imports and declaration audit.
The independent commands and archived hashes remain in `VERIFICATION.md`.

Four preceding equipartition modules integrate 56 checked declarations. The
printed per-mode inverse-Gram index in PDF Theorem 3.8 is refuted by a balanced
minimal two-state example with distinct poles and normalized complex eigenvectors:
its left side is `225/128`, while its right side is zero. The corrected index
`(Gamma^-1)_{nu,mu}` and its aggregate trace identity are proved in every state
and port dimension. Explicit residue multipliers satisfy both port stationarity
equations; native energy and residue derivatives establish their normalization.
The contraction equals the original realization B/C energies. The complete
249-module, 2,961-declaration audit passed all twelve commands; all 253
frozen/reported/current-at-completion input hashes and nine dependency pins agree.

Four spectral modules integrate 72 checked declarations and resolve PDF
Theorem 3.2, Corollary 3.3 and the coordinate determinant in Remark 3.5. The
three complex traces equal the actual orbit-tangent energy and operator
pairing in every finite state and port dimension. The normal generators have
the exact source normalization and SISO residue magnitudes. The transformed
skew-Hermitian subspace is characterized by `Gamma eta` being skew-Hermitian.
Its transported operator has the native determinant. For an arbitrary basis,
the quadratic-form determinant includes the positive Frobenius Gram
determinant; dividing by that factor gives the operator determinant. The full
quadratic form is checked on every coordinate vector. No orbit-volume formula
is inferred. All 72 independent axiom audits, four dependent builds and the
inventory/provenance preflight passed.

Four quotient-duality modules now integrate 47 distinct declarations: the real smooth
involutive map on the actual transfer quotient, its actual manifold derivative,
horizontal lift covariance and preservation of the existing quotient Riemannian
metric; equality of the actual restricted real determinant under duality; and
the complexification determinant equality in source Theorem 4.2. A real basis
of skew-Hermitian matrices is proved to be a complex basis of all matrices,
including zero dimension, and the actual operator matrices agree by coefficient
embedding. The complex determinant equals the orbit-tangent Gram determinant,
so controllability gives positivity of both determinants. All printed axiom sets
are permitted. The dependent build and inventory/provenance preflight passed.
Theorem 4.2 is now proved; the metric/entropy record is partially proved.
The orbit-volume/entropy bridge is still unproved and is not replaced by the
determinant identity.

Six further modules integrate 60 checked declarations: 17 general-balancing
theorems and 43 duality declarations. The general results require no minimality:
criticality is equivalent to global minimum, and critical representatives form
one minimizing unitary orbit. The positive polar factor stabilizes a balanced
realization whenever a gauge transform remains balanced. The converse implication
from existence of a critical representative to orbit closedness remains unproved.

Four source duality records are now proved: the actual rational-transfer identity
and real-coefficient SISO fiber corollary; inversion of the positive balancing
gauge and equality of transfer-fiber minima; the exact dual eigenframe and inverse
Gram; and the persymmetric fixed-point identity. The all-realization pointwise
positive-gauge energy identity is proved separately. The entropy-volume bridge
and geodesic claim remain unresolved. Quotient metric preservation is proved
above; the positive-cone geometry below is now integrated.

The default target imports all 332 current modules. The proof tree has
2,949 explicit theorems and 794 other declarations (3,743 declarations).
All 53 new declarations are mapped to two proved metric source records.
All original source statements, dependencies, prior histories, 300 preceding
proof modules and 216 research-source fingerprints are preserved.

The preceding 283-module Cayley verification passed all 3,371 declaration
axiom audits and all twelve commands. Its final check matched all 287
frozen/reported/current-at-completion hashes and nine pinned revisions. Its
report and inventory are preserved in
`/tmp/kempf-ness-verification-before-escape-audit.json` and
`/tmp/kempf-ness-claims-before-escape-audit.json`.

The preceding 275-module signed-permutation/Hessian verification passed all
3,236 declaration axiom audits and all twelve commands. Its final check matched
all 279 frozen/reported/current-at-completion hashes and nine pinned revisions.
Its report and inventory are preserved in
`/tmp/kempf-ness-verification-before-cayley-audit.json` and
`/tmp/kempf-ness-claims-before-cayley-audit.json`.

The preceding 271-module Gramian/Brockett verification passed all 3,188
declaration axiom audits and all twelve commands. Its final check matched all
275 frozen/reported/current-at-completion input hashes and nine pinned revisions.
Its report and inventory are preserved in
`/tmp/kempf-ness-verification-before-brockett-hessian-audit.json` and
`/tmp/kempf-ness-claims-before-brockett-hessian-audit.json`.

The preceding 264-module Hankel/torus verification passed all 3,119 declaration
axiom audits and all twelve commands. Its final check matched all 268
frozen/reported/current-at-completion input hashes and nine pinned revisions.
Its report and inventory are preserved in
`/tmp/kempf-ness-verification-before-gramian-source-flow-audit.json` and
`/tmp/kempf-ness-claims-before-gramian-source-flow-audit.json`.

The preceding 258-module reduced-minimum verification passed all 3,048
declaration axiom audits and all twelve commands. Its final check matched all
262 frozen/reported/current-at-completion input hashes and nine pinned revisions.
Its report and inventory are preserved in
`/tmp/kempf-ness-verification-before-hankel-native-audit.json` and
`/tmp/kempf-ness-claims-before-hankel-native-audit.json`.

The preceding 249-module equipartition verification passed all 2,961 declaration
axiom audits and all twelve commands. Its final check matched all 253
frozen/reported/current-at-completion input hashes and all nine pinned revisions.
Its report and inventory are preserved in
`/tmp/kempf-ness-verification-before-reduced-minimum-audit.json` and
`/tmp/kempf-ness-claims-before-reduced-minimum-audit.json`.

The preceding 245-module spectral verification passed all 2,905 declaration
axiom audits and all twelve commands. Its final check matched all 249
frozen/reported/current-at-completion input hashes and all nine pinned revisions.
Its report and inventory are preserved in
`/tmp/kempf-ness-verification-before-equipartition-audit.json` and
`/tmp/kempf-ness-claims-before-equipartition-audit.json`.

The preceding 241-module positive-cone verification passed all 2,833 declaration
axiom audits and all twelve commands. The final check matched all 245
frozen/reported/current-at-completion input hashes and all nine pinned dependency
revisions. Its report and inventory are preserved in
`/tmp/kempf-ness-verification-before-spectral-elliptic-audit.json` and
`/tmp/kempf-ness-claims-before-spectral-elliptic-audit.json`.

The independent equipartition checks first covered 26 declarations and then
the complete 56-declaration increment, including those 26. All 56 axiom sets
are permitted. Their checked archive is
`/tmp/kempf-ness-equipartition-multipliers-checked-v1.lean`, SHA256
`03061c31e0775626309fa39fe2ccbc2eabe72509f53006f0c3f44427601bb8a4`.
All 56 proof bodies are now extracted into the four current modules and
included in the inventory, default imports and current declaration totals.

The preceding 237-module quotient-duality verification passed all twelve
commands, including the default build and all 2,761 declaration axiom audits.
Its final check verified nine exact pinned dependency revisions and equality
of all 241 frozen/reported/current-at-completion input hashes. Its report and
inventory are preserved in
`/tmp/kempf-ness-verification-before-positive-gradient-audit.json` and
`/tmp/kempf-ness-claims-before-positive-gradient-audit.json`.

The preceding 233-module general-balancing/duality verification passed the
integrated default build, Lean version, all nine pinned dependency checks and
all 2,714 declaration axiom audits. All twelve commands succeeded, and all 237
frozen/reported/current-at-completion input hashes agreed. Its report and
inventory are preserved in
`/tmp/kempf-ness-verification-before-quotient-duality-audit.json` and
`/tmp/kempf-ness-claims-before-quotient-duality-audit.json`.

Four positive-cone modules now integrate 72 checked declarations. They construct
the smooth canonical metric `Re tr(P^-1 X P^-1 Y)` on the actual positive-definite
open manifold, with its inherited topology, and prove inversion preserves that
bundled metric through the native derivative `X ↦ -P^-1 X P^-1`.
The actual positive-gauge energy is smooth, and inversion gives a two-way
correspondence of its native Riemannian gradient trajectories with those for the
dual realization, including the same identity basepoint. At identity the two
gradients are negatives. All state and port dimensions are retained; minimality
is unnecessary. The independent build and axiom audit of all 72 declarations
passed; all dependencies are permitted. The archive is
`/tmp/kempf-ness-positive-gradient-checked-v1.lean`, SHA256
`3cc91fce5136a71253766f284293d26773fe7e9a3608f6beb3c90f0684aecd5b`.
These declarations are included in the current totals and inventory, and
`N.duality.inversion` is now proved. No global trajectory existence, convergence
or gradient/geodesic identification is inferred.

The preceding 227-module Gram/Schur verification passed the integrated default
build, Lean version, all nine pinned dependency checks and all 2,654 declaration
axiom audits. Its final check confirms twelve successful commands and equality
of all 231 frozen/reported/current-at-completion input hashes. Its report and
inventory are preserved in `/tmp/kempf-ness-verification-before-duality-audit.json`
and `/tmp/kempf-ness-claims-before-duality-audit.json`.

The preceding 224-module spectral-chart verification passed the integrated
default build, Lean version, all nine pinned dependency checks and all 2,597
declaration axiom audits. The final check confirms all twelve successful
commands and equality of all 228 frozen, reported and current-at-completion
input hashes. Its report and inventory are preserved in
`/tmp/kempf-ness-verification-before-gram-schur-audit.json` and
`/tmp/kempf-ness-claims-before-gram-schur-audit.json`.
The preceding 219-module modal/source-scope verification passed the integrated default
build, Lean version, all nine pinned dependency checks and all 2,544 declaration
axiom audits. All twelve commands succeeded, and the final check confirms that
all 223 frozen/reported/current input hashes agree.
The preceding actual-fiber verification passed the integrated default
build, version, all nine pinned dependency checks and all 2,517 declaration
axiom audits. All twelve commands succeeded and all 218 frozen/reported/current
input hashes agreed at completion.
The preceding residual-profile verification passed the integrated
default build, version, nine pinned dependency checks and all 2,443 declaration
axiom audits. All twelve commands succeeded and all 212 frozen/reported/current
input hashes agreed at completion.
The preceding 202-module native-profile increment passed its integrated
default build and all 2,345 declaration axiom audits. All twelve verification
commands succeeded and all 206 frozen/reported/current input hashes agree.
The preceding 198-module integrated default build and full
axiom audit passed all 2,276 declarations.
All twelve verification commands succeeded, all nine pinned dependency
revisions match, and all 202 frozen/reported/current input hashes agree.
The preceding 194-module full axiom audit passed
all 2,231 declarations. All twelve verification
commands succeeded, all nine dependency revisions match, and all 198 frozen,
reported and current-at-completion input hashes agree. The preceding complete audit passed
190 modules and 2,131 declarations: all 194 frozen, reported and
current-at-completion input hashes agreed, all twelve commands succeeded,
and all nine pinned dependency revisions matched.
These counts do not measure completed
source claims: many declarations are definitions or intermediate lemmas.

The inventory has 206 records, retaining all 173 initial records and every
record from earlier milestones. Added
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
counterexample to preservation of balance. A newly isolated source subclaim
refutes the necessity of a loss-dependent preconditioner: a fixed positive
operator changes quotient descent for a nonnegative squared Markov-error loss.
The packed costate subclaim is isolated and proved, so the JVP/VJP record
depends on exactly the algorithm that its source calls. The original broad
adjoint record is now also proved, including the separate dense convolution
implementation. The symmetric parameter-gradient and symmetry-preserving
training records are proved, including the continuous-flow uniqueness argument.
The CM source-gradient record now has checked builder, derivative, adjoint,
real-block and flat-array proofs, including the full axiom audit.
The banded natural-gradient interpretation is refuted and the fixed-base local
quotient step is proved. The all-dimension finite-step extrapolation has a
checked MIMO refutation. An independent two-state SISO witness now connects
the actual dense source half-gradient, a decreasing first step, and the next
quotient direction, ruling out every real proportionality factor. Its horizon
is explicit: the routine permits arbitrary K and the witness uses K=4; this
does not reproduce the benchmark harness's K=4N, target distribution or seeds.
The continuous-time parent statement and its requested finite-step and
preconditioner audits are now resolved, with the valid theorem retained.
The Gauss–Newton normal operator, linearized model and capped recurrence also
passed their full audits. The current order-two increment proves the displayed
Gram matrix, its actual balancing gauge and global minimality, the original
minimum-energy value, the finite-beta expression on its correct domain, and
continuity across opposite residues and zero shear. The two source records are
resolved with their original statements and proof histories preserved.
The next increment resolves the separation limits and quartic radical claim.
Four explicit radical candidates are complete, exact real-root selection recovers
exp(tau), and rational reconstruction gives the original positive Gram matrix.
Every Gram entry is in the radical extension of the field generated by the poles,
residues and their conjugates. Both exceptional residue cases remain included.
The shear increment corrects reference Theorem 6.2: the linear energy term
requires conjugating g. Its actual-energy counterexample, corrected Taylor
expansion, unique quadratic minimizer and native stress linearization are
checked, including arbitrary finite port dimensions and normalized source data.
The original source statement and dependency history remain intact.
The conformal increment proves the normalized-Gram balance criterion in all
state and port dimensions, the SISO residue-phase criterion, and the attained
conformal energy on the actual rational-transfer fiber. It also proves the
two-state pole identity and the diagonal torus reduction. Automatic full-master
vanishing at diagonal Gamma is refuted by a minimal normalized example. The
adjacent source rank-deficiency assertion is now explicitly inventoried and
unresolved. These four modules passed the integrated full axiom audit.
The next four modules prove the actual real Gram-energy derivative on the
Hermitian matrix space, its Hermitian stress and exact master congruence, and
the native Wirtinger derivative with the corrected inverse-Gram indices.
The source profile equals actual gauge energy, its complex trace sum is real,
and its residue rescaling preserves each modal residue and the rational
transfer. A bundled theorem constructs a positive gauge for every positive
Gram matrix and identifies both partial stationarity conditions with actual
moment vanishing. The master equation implies the torus equation. At identity
Gram, the diagonal/torus conditions are exactly unit scaling magnitudes, with
the off-diagonal stress equations as the remaining obstruction. All finite
state and port dimensions are included. That increment passed its full audit.
Six new modules now prove openness of the positive Gram domain, the free
residual torus action, and an explicit homeomorphism from its actual topological
quotient to positive Gram matrices. Effective Gram is `T^-* Gamma T^-1`.
The global product coordinate change and its inverse are smooth, as are the
quotient projection and both directions of the quotient homeomorphism.
Actual tangent-space dimensions are `n^2+2n`, `2n` and `n^2` for the profile,
torus and quotient. The source energy is exactly the Gram energy at effective
Gram. These coordinate obligations are isolated as the proved
`N.profile.quotient`. The full transfer-fiber/unitary quotient is now identified
with these coordinates in `N.profile.fiber`, including inherited topology,
smoothness, native derivative and actual unitary-orbit velocities. The fiber
has real tangent dimension `2n^2`, and its quotient has dimension `n^2`.
The normalized source residue factors and minimal reference realization are now
proved as `N.profile.modal`. Unrestricted diagonal-profile coverage is refuted
as `N.profile.global`. The local complex spectral chart is now proved as
`N.spectral.chart`, completing `N.profile` with its explicit simple-spectrum
correction. A normalized minimal phase curve preserves energy and
transfer but has master-entry derivative `-4i` away from a solution. The full
two-state Jacobian rank assertion remains unresolved. All 98 new declarations
passed their targeted checks and integrated full axiom audit.
All 46 historical guess-log rows are preserved. All 216 current research-source
fingerprints are checked; 215 are unchanged, and the existing README edit about
the audit-log location is reviewed with its old and new fingerprints retained. The inventory may expand as proof development
exposes missing subclaims.

| Status | Records |
| --- | ---: |
| Proved | 115 |
| Refuted assertions or extrapolations | 14 |
| Corrected statement proved | 9 |
| Partially proved | 8 |
| Unproved | 47 |
| Explicitly open conjectures | 10 |
| Empirical records | 3 |

The 49-declaration two-state determinant increment is now integrated above.
It supplies the exact native o(2) and u(2) formulas and full source coverage;
the induced orbit-volume interpretation remains unresolved.

## Checked coverage

- Native spectral norm control, both normalized moment families and the exact
  higher-moment exponent threshold; explicit Lagrange reconstruction and the
  source interpolation estimate; absence of low-dimensional escapes and the
  precise higher-dimensional lower growth bound.
- Complex Cayley chart and exact positive domain; native source polynomial
  critical-system equivalence, real-part extraction and integer coefficient
  lifts for the script's Gaussian-integer data.
- Exact native unperturbed Brockett critical locus and count in every finite
  dimension; native mixed Hessian nondegeneracy on the complete frame of
  actual complex special-orthogonal curve velocities.
- Native finite and convergent infinite Gramian laws along source-flow paths;
  the required differentiable local gauge is constructed from minimality.
- Actual Brockett source-energy identity, native special orthogonality and
  complex derivative. All curve velocities yield the two equivalent symmetry
  conditions and the precise commutator equation for criticality.

- Actual infinite spectral Hankel factorization, local native derivatives and
  the full pole-indexed MIMO rank-at-most-two update decomposition. Exact SISO
  determinant, absolute determinant, nonvanishing and rational-transfer bridge.
- Exact positive normalized Gram at a global torus minimum with determinant
  16/25 rather than residue-norm product 64/25, proving torus insufficiency.

- SISO Corollaries 2.1 and 2.2: the actual canonical rational transfer and
  minimality; unique balanced Gram; symmetric modal factor, coninvolution and
  determinant independent of the poles; native exponential representation for
  every consistent root choice; exact real reduced energy; and equality of
  attained reduced and full-orbit minima, in every finite state dimension.
- The Fiedler pole-energy excess identity, with the native positive-square-root
  gauge and Schur bound, Hermitian positive semidefiniteness, zero row sums and
  the constant-vector kernel. Repeated poles are permitted for this inequality.

- The actual Gram congruence and normalized-entry magnitude invariance in all
  dimensions, with a balanced minimal SISO counterexample to literal phase
  invariance. Normality is equivalent to a diagonal eigenvector Gram matrix
  for distinct eigenvalues, and inverse Gram gives the actual biorthogonal
  left-eigenvector frame. Proposition 3.1 is proved for the positive matrix
  square root, including its equality condition. All 57 declarations passed
  their combined probe, three-module build and full declaration axiom audit.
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
  `N.quotient.gradient`. The separate finite-step, band-restriction and
  preconditioner audit is recorded in `A.naturalgradient` and its subclaims.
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
  establishes the gauge-only preconditioner observation.
- Nonnegative squared Markov-error losses have checked actual real Frechet
  derivatives and smooth quotient pullbacks. A general ambient-loss bridge
  identifies their Frobenius gradients with the constructed open-locus gradients
  and projects them to the actual quotient-metric gradients.
- The fixed real-linear operator that doubles the imaginary part of the one-state
  SISO state entry and fixes the ports is positive, self-adjoint and bijective.
  It commutes with all gauge changes and preserves the orbit adjoint at every
  one-state realization. For `A=0, B=C=1` and `L=|CAB+(1+i)/2|^2`, it sends
  the actual gradient `(1+i,0,0)` to `(1+2i,0,0)`. The actual quotient directions
  are not real collinear. Every real preconditioned Euler step is minimal and
  balanced, and every positive step at most one half decreases the loss.
  The universal rescaling assertion is explicitly refuted in Lean, resolving
  `A.preconditioner.necessity`. This makes no optimizer-speed claim.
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
- The order-two Gram matrix has the source phase and magnitude, determinant
  `|r1||r2|`, positive definiteness and normalized shear `tanh(t)`. The canonical
  realization is minimal and has the exact rational transfer. The scalar root
  solves its full matrix moment equation; a positive square-root gauge balances
  it and gives the unique balancing Gram matrix and a global minimum on the
  entire order-two transfer fiber. General moment and energy identities provide
  the Gram-coordinate bridge, with no Hamiltonian or nonminimal closed-orbit
  assumption.
- The actual order-two minimum energy equals the pole norm squares plus
  `D sinh(t)^2 + 2(P cosh(t)-Q sinh(t))`. On `h>0`, the constructed
  `beta=arsinh(Q/h)` satisfies the source identities and bounds the root.
  Opposite residues give the regular port contribution `4|r| exp(-t)`;
  zero shear gives a diagonal Gram matrix. The selected root and the attained
  minimum energy are continuous in pole/residue data wherever the poles are
  distinct, including both exceptional residue cases.
- For fixed residues, infinite pole separation gives root zero in the limit and
  excess minimum energy tending to `2P`. Collision through distinct poles gives
  excess tending to `2|r1+r2|`, including opposite residues. Common phase gives
  exactly zero root and the conformal energy. These use the actual attained
  minimum, with the moving pole-norm contribution subtracted.
- Cardano/Ferrari formulas produce a complete four-candidate quartic list,
  including vanishing-coefficient branches and repeated roots. The source
  quartic has a unique real candidate at least one, selected by exact classical
  comparison. It equals exp(tau), and its logarithm recovers tau. Rational
  reconstruction gives the original positive Gram matrix. Its entries belong
  to the radical extension of the explicit pole/residue/conjugate field; the
  residue norms and Q are justified by squared identities. No radical claim
  is made about tau itself. Hyperbolic geometry remains unproved.
- The normalized two-state Gram energy has an exact trace formula for all
  finite port dimensions. Its corrected quadratic uses
  `2 Re[conj(g)(Psi_b12-Psi_c12)]`. An exact remainder proves the second-order
  approximation, including simultaneous data/shear perturbations with convergent
  coefficients. The quadratic has the unique source minimizer. The shear stress
  is constructed from the actual energy derivative and has derivative Omega
  times identity at zero; normalized residue columns give the source Omega.
  A minimal SISO family approaching a conformal balanced baseline refutes the
  printed un-conjugated term: its normalized error tends to -8. This is the
  fixed-residue partial Gamma derivative, not a joint elimination of T.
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
- Exact-arithmetic matrix and packed-tridiagonal forward passes, including
  finite store-before-advance loops, output order, final state and list length.
  The packed matvec and conjugate-transpose matvec equal the decoded matrix
  operations for every positive state size, including empty off-diagonals.
- Finite entrywise squared-error losses have actual real derivatives in every
  finite SISO/MIMO dimension. A telescoping complex Frobenius identity proves
  the reverse costate is the complex adjoint; twice the pass is the real
  gradient. Orthogonal band projection and its actual chain-rule derivative
  are checked, and projecting each reverse accumulator equals projecting the
  full pass. The packed slices and reversed finite loop agree with extraction
  of that banded pass, including zero horizon.
- The five packed parameter blocks embed complex-linearly in native realization
  coordinates. The actual complex Frechet Jacobian agrees with the packed JVP
  and its finite output loop. The source VJP residual substitution is checked,
  and its full complex pairing is the adjoint of that JVP. The actual packed
  real loss derivative equals twice the real pairing with the costate result.
  Floating-point behavior and optimizer guarantees are separate from these
  mathematical recurrence proofs.
- The dense Krylov-convolution expression is the complex adjoint in arbitrary
  finite state and port dimensions. The source's stored P/Q arrays, bounded
  prefix and reversed-prefix products, skipped zero term, both port sums and
  scalar loss are connected to that expression. Its returned gradient is the
  Wirtinger half-gradient, including empty and one-term horizons.
- For the symmetric source parameters `(A,B)`, the backward rows equal forward
  transposes and the forward-only convolution is the dense one. The actual real
  derivative uses the source's unweighted parameter pairing and doubled B
  half-gradient. The ambient-induced pairing instead weights B twice; its
  different half-gradient is also proved. The source symmetrization and every
  finite update preserve `A=Aᵀ, C=Bᵀ`.
- For every smooth transpose-invariant loss in arbitrary equal port dimensions,
  the actual Frobenius gradient is equivariant. All gradient-step iterates from
  the fixed locus stay fixed, with arbitrary real step sizes. Positive metric
  duality constructs the gradient field and proves its regularity. Compact
  trajectory and derivative bounds give ODE uniqueness without a global
  Lipschitz assumption, proving preservation along any existing gradient flow
  on a convex time interval. SISO finite Markov fitting losses satisfy the
  invariance hypothesis. Global existence and convergence remain separate.
- The CM source builder equals the native realization. At distinct real `x`,
  its rational parameter map is smooth with the stated actual Frechet derivative.
  The complex adjoint gives all four source real gradient blocks, including the
  inverse-gap diagonal mask, conjugations, row/column signs and factors of two.
  A proved block-order bijection with `Fin (4*n)` connects input splitting and
  output concatenation to the actual real derivative of the flat-array fitting
  loss. This holds in every state dimension and finite horizon. Numerical
  rounding, chart-collision avoidance and optimizer convergence are separate.
- At a balanced minimal three-state SISO realization, the actual packed banded
  costate direction is not any real multiple of the quotient-metric gradient.
  The witness uses the source finite fitting loss and horizon `K=2N=6`, with
  the actual stored arrays and half-gradient convention. Its moment derivative
  has entry `(0,2)=-i/4`. The banded routine still computes the correct restricted
  parameter derivative; its claimed equivalence to the full quotient metric
  is refuted. The explicit universal claim and its negation are compiled.
- At each fixed minimal representative, horizontal lifting, ambient addition
  and quotient projection give a smooth local map on an open neighborhood of
  zero, with the correct base value and identity derivative. At a balanced
  representative, every sufficiently small unrestricted Euler step stays
  minimal and projects to this map applied to minus the quotient gradient
  times the step size. This is a fixed-base construction in all SISO/MIMO
  dimensions, not a global family or a whole-trajectory equivalence.
- A full finite MIMO fitting loss has a balanced two-state start and a positive
  loss-decreasing Euler step whose next actual quotient gradient direction is
  not any real multiple of the balanced quotient-metric gradient. An explicit
  balancing gauge, both actual gradients, quotient-point equality and the
  Markov-derivative contradiction are checked. This refutes an all-dimension
  extrapolation; an independent SISO witness resolves the unrestricted reading.
- The exact dense source routine has a two-state, horizon-four counterexample
  to universal finite-step quotient-gradient equivalence. The start is balanced
  and minimal; a source step of 1/32 strictly decreases the full fitting loss
  and remains minimal. A checked explicit gauge balances the new representative.
  The actual gradients and quotient Markov chain rule rule out every real
  rescaling of the next projected source direction. The source's half-gradient
  convention is proved through gradient uniqueness. No benchmark seed or
  selected-backtracking-step assertion is inferred.
- The five Gauss–Newton parameter blocks are bijective with a flat complex
  array of length `5N-2`, preserving the source offsets and pairing. The actual
  JVP/VJP normal operator is complex linear and self-adjoint. Positive damping
  gives a positive quadratic form and a unique normal-equation solution, which
  is the unique global minimizer of the linearized squared-error model.
- The capped CG recurrence follows the source update and stopping order. A
  nonzero initial gradient and positive damping imply every executed division
  is safe. The returned residual is exactly `-g-Hx`, the number of steps respects
  the cap, and a reported stop satisfies the source residual threshold. Each
  running step minimizes the quadratic on its search line; every nonempty run
  decreases the linearized model. Parameter addition and positivity of both
  damping branches are checked. No tolerance guarantee within the cap or
  nonlinear fitting-loss decrease without its acceptance test is inferred.
- Checked refutations and corrections include the unrestricted finite-beta formula, gradient
  normalization, nonminimal/nonclosed equivalence, critical/minimal equivalence,
  negative Lie-algebra pairing, claimed Kirwan transfer motion, and general-polar
  log-convexity, the necessity of a loss-dependent preconditioner, and the
  banded and unrestricted SISO/MIMO finite natural-gradient interpretations. See
  `CORRECTIONS.md` for exact counterexamples and corrections.

The Calogero–Moser constructor proves moment-map vanishing, not minimality of
arbitrary port data. The order-two scalar minimum is now identified with
the global minimum over the minimal realization fiber. The quotient metric proof
additionally uses the actual quotient, local balanced sections and tangent-bundle
calculus. Kinematic flow identities do not prove global flow existence or
convergence. These obligations remain visible.

## Remaining work

There are 60 unresolved asserted results or proposed corrections: 53 unproved
and seven partially proved. The inventory also has 111 proved, 14 refuted and eight
corrected records. The full
register is `REGISTER.md`; exact source locators, hypotheses, dependencies,
proof references and obligations are in `claims.json`. The ten source-designated
open conjectures still need precise Lean propositions; they are not axioms or
completed proofs. Empirical records retain their evidence limits.

The conformal/master increment now contributes 45 directly imported declarations,
including normalization bridges and a bundled minimal counterexample beyond
the 39-declaration independent probe. All 45 are mapped to source records and
included in the new audit. The p6 eight-equation, six-unknown count and claimed
two-dimensional phase-gauge rank deficiency are recorded as `N.master.n2.rank`.
The displayed pole identity does not prove that rank assertion. The general
native Gram and torus derivatives are now proved in the four new modules,
together with their actual profile and realization links. The rank assertion
still requires an actual equation-map derivative, phase action, and a precise
stationary-point or genericity quantifier. The profile energy identity is
isolated as proved `N.profile.energy`. The residual-coordinate quotient and
dimensions are now proved as `N.profile.quotient`. The actual transfer-fiber/unitary
quotient bridge is proved as `N.profile.fiber`, and the normalized rank-one
residue construction is proved as `N.profile.modal`. Local spectral-chart
regularity and simple-spectrum coverage are now proved as `N.spectral.chart`.
The profile is complete with its explicit simple-eigenvalue correction; its
unrestricted global diagonal-profile reading remains refuted by `N.profile.global`.
The independent rational-function-stratum identification and topology in
`N.setup.dimension` remain unresolved and unchanged.

The 19-declaration phase follow-up proves the actual residual diagonal
gauge action, minimality preservation, scaling composition and profile-energy
invariance. It also checks a source-valid minimal opposite-residue phase
curve: Gamma remains the identity, the rational transfer and energy stay
fixed, and dagger holds, but the upper-right master entry has derivative
`-4i` at zero. Thus the master residual is not constant along every phase
orbit away from its zero set. This does not
prove a full Jacobian rank or settle the stationary-point nullity. These
declarations are now integrated in `ProfileGauge` and `ProfilePhaseAudit` and
included in the current frozen audit; the rank record remains unresolved.
The checked file and metadata are preserved
as `/tmp/kempf-ness-profile-gauge-checked-v1.lean` and the matching `.json`.

The 36-declaration topological follow-up constructs the full actual
rational-transfer fiber with its inherited ambient topology. Its unique gauge
coordinate is a homeomorphism to invertible matrices, proved continuous through
the actual reachable frame. Equal Gram coordinates are equivalent to an actual
unitary gauge between realizations. The Gram map is an open continuous surjection,
so the genuine fiber/unitary quotient is homeomorphic to positive Gram matrices.
Composing with the checked residual-profile quotient gives a homeomorphism
between the two quotients. It is identified with the actual source realization
`g*(T^-1)` whenever `g* g=Gamma`, preserves the displayed energy, and covers every
fiber class. The checked file is
`/tmp/kempf-ness-profile-fiber-checked-v3.lean`, with matching metadata.
The smooth follow-up, archived as
`/tmp/kempf-ness-profile-fiber-smooth-checked-v2.lean`, extended this to 67
checked declarations. It constructs genuine manifold structures in the inherited
topologies, smooth quotient identifications, a smooth ambient inclusion with
injective native derivative, and a smooth quotient projection with surjective
native derivative and kernel dimension `n^2`.
Two Gram-kernel lemmas and five native tangent bridges complete the current
74-declaration increment. The inclusion derivative sends `X*g` to the actual
realization gauge tangent; the quotient derivative vanishes exactly on velocities
of actual unitary gauge curves. The final four-lemma probe is archived as
`/tmp/kempf-ness-profile-fiber-velocity-checked-v1.lean`.
All six extracted modules passed their dependent builds and are now directly
imported and included in the current audit and totals. The source spectral-chart
and residue-factor coverage remain; the parent inventory record is not complete.

`python3 /tmp/kempf-ness-profile-fiber-preflight.py` passed: 214 direct imports,
2,517 declarations, an acyclic 200-record graph, all 74 new declarations mapped,
all 199 original source statements/evidence/hypotheses retained and both revised
records' prior histories preserved. All 208 previous proof modules and all 216
research hashes and sizes are unchanged. The 208-module completed report and
inventory are preserved as `/tmp/kempf-ness-verification-before-profile-fiber-audit.json`
and `/tmp/kempf-ness-claims-before-profile-fiber-audit.json`.

An independent five-lemma follow-up proves minimality of a diagonal realization
with distinct poles and nonzero modal residues in all state and port dimensions.
Lagrange polynomials show that every coordinate basis vector lies in the reachable
span when each input row is nonzero; transpose duality proves observability.
Nonzero outer-product residues supply both required port conditions. The checked
file is `/tmp/kempf-ness-modal-minimal-checked-v1.lean`, with matching metadata.
These five lemmas are now integrated as `ModalMinimality`. The subsequent
six-declaration factor construction derives normalized unit factors and their
positive Frobenius scale directly from matrix rank one. `ModalSource` combines
them into the actual square-root-scaled minimal realization, proves its exact
residues and rational partial-fraction transfer, and checks its row/column magnitudes.
The sixteen-declaration combined probe is archived as
`/tmp/kempf-ness-modal-source-checked-v1.lean`, with three permitted printed axiom
sets. All three extracted modules are now included in the current audit and totals.
The PDF limits its section-3 spectral coordinates to simple
eigenvalues on printed page 4, but uses the unqualified phrase "every point" in
Theorem 3.6 on page 5. A separate nine-declaration checked counterexample now
refutes extension of the diagonal profile to the whole transfer space: a minimal
two-state Jordan realization has transfer `1/X^2`, and its entire transfer fiber
has no diagonal realization. A balanced minimal representative exists in that
same fiber. The checked file is `/tmp/kempf-ness-jordan-profile-checked-v1.lean`.
Its two printed axiom sets are permitted; all nine declarations are now integrated
as `ProfileScope`, included in the current audit and counts, and mapped to the
refuted `N.profile.global` interpretation. The following increment proves the
local chart and completes the corrected simple-spectrum interpretation; see
`CORRECTIONS.md`.

`SpectralSlice` adds two checked infinitesimal prerequisites. In a minimal
diagonal realization with distinct eigenvalues, fixing one input entry in each
row to one eliminates every gauge direction tangent to that diagonal slice.
Zero rational transfer variation on the slice then forces zero ambient variation.
This infinitesimal step alone did not construct the source complex chart or its
smooth local inverse; the following increment now supplies both.

An independent spectral-model increment now supplies a local complex quotient
chart for a minimal diagonal realization with distinct labeled eigenvalues and
one input entry per mode fixed to one. Its free coordinate model has complex
dimension `n(m+p)`. The actual quotient derivative on that model is bijective;
the complex inverse function theorem gives open domains and smooth forward and
inverse maps. The forward map is proved equal to the original quotient
projection, not merely to an auxiliary coordinate function. All 27 declarations
passed `lake env lean /tmp/kempf-ness-spectral-model-probe.lean`, and all four
printed axiom sets are permitted. The checked archive is
`/tmp/kempf-ness-spectral-model-checked-v1.lean`, with matching metadata.
Those 27 declarations were outside the completed 219-module audit. They are now
integrated with 26 further declarations in `SpectralModel`, `SpectralCharts`,
`SpectralResidues`, `SpectralResidueDomains` and `SpectralCoverage`. The polynomial
residue map and rational reconstruction are mutual inverses on explicit
nonzero-entry patches, with their inherited matrix topology and complex smooth
coordinate changes. Every rank-one residue datum has such a patch. Distinct
eigenvectors construct a diagonalizing gauge for an arbitrary minimal realization
with simple spectrum; its actual quotient point lies in the resulting chart.
The 53-declaration combined probe passed with eleven permitted printed axiom sets
and is archived as `/tmp/kempf-ness-spectral-chart-checked-v1.lean`.

The source defines `Sigma` as the minimal-triple quotient on printed page 2 and
explicitly assumes simple eigenvalues for these coordinates on printed page 4.
The local chart therefore uses the already proved actual quotient manifold.
The old umbrella dimension dependency is preserved in the claim history and
refined to its proved quotient-manifold component. The separately stated
identification with an independent rational-function stratum stays unresolved
in the unchanged `N.setup.dimension` record.

`lake build KempfNess.SpectralCoverage` passed all five extracted modules.
`python3 /tmp/kempf-ness-spectral-chart-preflight.py` passed: 224 direct imports,
2,597 declarations, an acyclic 202-record graph, all 53 new declarations mapped,
all original statements/evidence/hypotheses and five revised histories retained.
All 219 preceding proof modules and all 216 research hashes/sizes are unchanged.
The integrated default build, all dependency checks and all 2,597 declaration
axiom audits passed. The final check confirms all twelve successful commands,
nine exact pinned revisions and equality of all 228 frozen/reported/current
input hashes. The completed preceding
report and inventory are preserved as
`/tmp/kempf-ness-verification-before-spectral-chart-audit.json` and
`/tmp/kempf-ness-claims-before-spectral-chart-audit.json`.

`python3 /tmp/kempf-ness-modal-source-preflight.py` passed: 219 direct imports,
2,544 declarations, an acyclic 202-record graph, all 27 new declarations mapped,
all 200 original statements/evidence/hypotheses retained and all three revised
histories preserved. All 214 preceding proof modules and 216 research hashes
and sizes are unchanged. The initial preflight rejected an ordinary English
word in a new module comment because it matched the forbidden-placeholder scan;
the comment was reworded without changing its proof. The completed 214-module
report and inventory are preserved as
`/tmp/kempf-ness-verification-before-modal-source-audit.json` and
`/tmp/kempf-ness-claims-before-modal-source-audit.json`.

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
geometric interpretation in Gram coordinates. The converse from a critical
representative to a closed orbit remains unproved; unitary uniqueness for
nonminimal critical representatives is now proved.
Further dependencies include the symplectic/
Hamiltonian moment-map interpretation and order-two hyperbolic geometry.
The separation limits, common-phase case and explicit radical reconstruction
are now integrated and passed their full-project axiom audit. Reference
Theorem 6.2 now has an integrated checked correction: the general conjugated
expansion, quadratic optimum and native shear-stress linearization, together
with a source-valid counterexample to the printed term. Its full audit passed.
The full profile parameterization and all-dimension matrix stress
remain separate unresolved claims; joint optimization of T is not inferred.
The order-two scalar-to-matrix
minimum-energy bridge is now proved. Operation counts remain
unfinished. The CG operator, model and capped recurrence are now checked.
The all-dimension MIMO extrapolation, unrestricted SISO routine interpretation
and banded interpretation are refuted, while the continuous-time theorem and
fixed-base local-step correction are proved. The exact
packed forward, costate, JVP and VJP proofs, dense convolution, symmetric
parameter-gradient and symmetry-preserving gradient-flow proofs are now checked.
The CM parameter-gradient and its flat-array source bridge are now checked as well.
Determinants, entropy, Ricci geometry, asymptotics,
degeneration, exact solution counts, Galois certificates and algorithmic
guarantees remain in scope. MIMO curvature and coordinate consequences, global Newton convergence,
and numerical rank/count certificates remain unresolved audit concerns.

## Verification

`lake env lean /tmp/kempf-ness-master-combined-probe.lean` passed all 69 new
declarations and five inspected permitted axiom sets. Initial draft errors
in finite sums, function coercions, source ordering and native derivative
composition were fixed. A `fun_prop` recursion failure was replaced by
explicit finite-sum smoothness proofs. Explicit realization and port-Gram
types resolved a normalization elaboration timeout without raising limits.
`lake build KempfNess.MasterStress KempfNess.ProfileEnergy KempfNess.TorusCalculus KempfNess.ProfileStationarity`
passed all four extracted modules. `python3 /tmp/kempf-ness-master-preflight.py`
passed: 202 direct imports, 2,345 declarations, acyclic 198-record graph,
all 69 new declarations mapped, all 197 original source statements/evidence/
hypotheses preserved, six revised histories retained, all 198 preceding proof
modules unchanged, and all 216 research hashes/sizes and provenance unchanged.
The integrated full verification passed its default build, version, nine
dependency checks and all 2,345 axiom sets. The final check
`python3 /tmp/kempf-ness-master-finalcheck.py` passed all twelve command results,
nine exact pinned revisions and equality of all 206 frozen/reported/current inputs.
The completed 198-module baseline
is preserved in `/tmp/kempf-ness-verification-before-master-audit.json` and
`/tmp/kempf-ness-claims-before-master-audit.json`.

`lake build KempfNess.ConformalBalance KempfNess.ConformalEnergy KempfNess.MasterGram KempfNess.MasterCounterexample`
built the first three modules; the new bundled counterexample initially used
the unavailable name `Matrix.posDef_one`. Replacing it by the pinned library's
`Matrix.PosDef.one` fixed that introduced error, and
`lake build KempfNess.MasterCounterexample` passed. The new normalization
bridges also passed. `python3 /tmp/kempf-ness-conformal-preflight.py` passed:
198 direct imports, 2,276 declarations, an acyclic 197-record graph, all 45 new
declarations mapped, all 195 original source statements/evidence/hypotheses
retained, four revised proof histories preserved, all 194 preceding modules
unchanged, and all 216 research hashes/sizes and provenance unchanged.
`python3 scripts/verify.py` passed the integrated build and all 2,276 axiom
sets. `python3 /tmp/kempf-ness-conformal-finalcheck.py` passed: all twelve
commands succeeded, all nine revisions match, and all 202 frozen, reported
and current-at-completion inputs agree. `git diff --check` passed.

`lake env lean /tmp/kempf-ness-shear-general-probe.lean` passed: 48 theorems,
12 definitions and fifteen printed axiom sets using only permitted foundational
axioms. New draft failures involved a natural-number scalar inferred where a
real scalar was intended, derivative API usage, function composition reduction,
and redundant tactics after closed goals. All were fixed before extraction.
`lake build KempfNess.ShearGram KempfNess.ShearQuadratic KempfNess.ShearStress KempfNess.ShearCounterexample`
passed all four modules. `python3 /tmp/kempf-ness-shear-preflight.py` passed:
194 direct imports, 2,231 declarations, an acyclic 195-record graph, all 100
new declarations mapped, all original source statements and history preserved,
and all 190 prior modules plus 216 research hashes/sizes unchanged.
`python3 scripts/verify.py` passed the version, nine pinned dependency revisions,
integrated default build and all 2,231 axiom sets.
`python3 /tmp/kempf-ness-shear-finalcheck.py` passed: all twelve commands
succeeded, all nine revisions match, and all 198 frozen/reported/current inputs
agree. The completed baseline and inventory are preserved in
`/tmp/kempf-ness-verification-before-conformal-audit.json` and
`/tmp/kempf-ness-claims-before-conformal-audit.json`.

`lake env lean /tmp/kempf-ness-shear-expansion-probe.lean` passed independently
while all 194 preceding audit inputs remained fixed. Its 32 theorems and eight
definitions are now integrated in `ShearCounterexample`. PDF pages 6 and 11 were rendered and inspected
to check the placement of g and the missing conjugate. New draft failures
involved complex extensionality, finite vector products, cast normalization
and a real-part lemma name; all were fixed. Nine printed axiom sets are permitted.

`lake env lean /tmp/kempf-ness-quartic-radical-probe.lean` passed, including nine
printed axiom sets using only the permitted foundational axioms. New draft
failures involved matrix-let reduction, the complex positivity scope and
conjugation/cast normalization. They were corrected before extraction; no
previous module changed. `lake build KempfNess.QuarticRadicals`,
`lake build KempfNess.OrderTwoRadicalGram`, and
`lake build KempfNess.OrderTwoLimits` passed.

`python3 /tmp/kempf-ness-radical-preflight.py` passed: 190 direct imports,
2,131 declarations, an acyclic 195-record graph, all 86 new declarations mapped,
all original source statements/evidence/hypotheses preserved, and all three
updated records retain their prior proof history. All 186 prior proof modules,
216 source hashes/sizes and historical provenance are unchanged.

The preceding `python3 scripts/verify.py` passed the version, nine dependency revisions,
integrated default build and all 2,131 axiom sets.
`python3 /tmp/kempf-ness-radical-finalcheck.py` passed: all 194 frozen, reported
and current-at-completion inputs agree, all twelve commands succeeded and all
nine dependency revisions match. The completed 190-module baseline is preserved
in `/tmp/kempf-ness-verification-before-shear-audit.json` and
`/tmp/kempf-ness-claims-before-shear-audit.json`. The earlier completed 186-module
report and inventory are preserved in
`/tmp/kempf-ness-verification-before-radical-audit.json` and
`/tmp/kempf-ness-claims-before-radical-audit.json`.

`lake env lean /tmp/kempf-ness-order-two-gram-probe.lean` passed, including seven
permitted printed axiom sets. The initial new drafts required explicit matrix-unit
coercions, correct cyclic-trace order, finite matrix/vector expansions, targeted
complex casts, a parenthesized matrix inverse, and the current continuity API.
No preceding proof was changed. The extracted build initially found an unused
matrix-norm scope without an import in `OrderTwoGram`; removing that unused scope
fixed it. `lake build KempfNess.OrderTwoBoundary KempfNess.OrderTwoContinuity`
then passed all nine new modules, and the integrated default build passed.

`python3 /tmp/kempf-ness-ordertwo-preflight.py` passed: 186 direct imports,
2,045 declarations, an acyclic 195-record graph, all 81 new declarations mapped,
all original statements/evidence/hypotheses retained, and both changed records'
previous statuses, obligations, dependencies and proof references preserved.
All 177 prior proof modules and 216 research hashes and sizes are unchanged.
The refined Gram dependencies use proved minimal-fiber results; the broader
Hamiltonian and nonminimal closed-orbit obligations remain in the inventory.

The preceding `python3 scripts/verify.py` passed for 186 modules and all
2,045 axiom sets. `python3 /tmp/kempf-ness-ordertwo-finalcheck.py` passed:
all 190 frozen/reported/current-at-completion input hashes agree, all twelve
commands succeeded, and all nine pinned dependency revisions match.
The preceding completed 177-module report and 195-record inventory are preserved
in `/tmp/kempf-ness-verification-before-ordertwo-audit.json` and
`/tmp/kempf-ness-claims-before-ordertwo-audit.json`.

`lake env lean /tmp/kempf-ness-order-two-limits-probe.lean` also passed while all
190 audit inputs remained fixed. It proves both separation limits for the actual
attained minimum-energy function, root convergence at large separation and the
common-phase identities. It is now integrated as `OrderTwoLimits` and included
in the current default target and counts.

`lake env lean /tmp/kempf-ness-siso-step-probe.lean` passed, including five
permitted printed axiom sets. Its initial new drafts required splitting the
large exact calculations, correcting power/transpose-table elaboration and
reducing singleton port sums in the loss. `lake build KempfNess.SISONaturalGradient`
passed for all five extracted modules, including the explicit arbitrary-horizon
routine-level proposition. All previous proof modules are unchanged.

`python3 /tmp/kempf-ness-siso-preflight.py` passed: 177 direct default imports,
1,964 declarations, an acyclic 195-record graph, all 90 new declarations mapped,
and preservation of all 194 preceding source statements, hypotheses and evidence
levels. The continuous-time parent advances to proved with its original hypothesis;
its discrete interpretations have explicit checked refutations. Both updated
records retain their previous status, obligations, dependencies and proofs in history.
All 172 prior proof-module hashes and 216 research hashes and sizes are unchanged.

`python3 scripts/verify.py` and `python3 /tmp/kempf-ness-siso-finalcheck.py`
passed all twelve commands, nine exact dependency revisions, 1,964 permitted
axiom sets and 181 matching frozen/reported/current input hashes. The preceding complete
172-module/1,874-declaration audit and
`python3 /tmp/kempf-ness-training-finalcheck.py` passed all twelve commands,
nine exact dependency revisions, permitted axiom sets and 176 matching hashes.
No dependencies were installed or downloaded. The whole project remains incomplete.

The preceding preconditioner provenance preflight detected the existing README change in
commit `17fcbdc`: only the audit-log location row changed. Its prior hash matches
`665effb:README.md`, and exact comparison proves the rest of the file unchanged.
The inventory records both hashes and sizes. The first full run at that stage was
interrupted during the build to synchronize that byte-count metadata before
freezing its inputs; its subsequent full run used the corrected inventory.
The current increment preserves all 216 research hashes and sizes, the entire
source-revision history and all notebook provenance.
No research file or raw output was edited by this increment.
See `VERIFICATION.md`.
