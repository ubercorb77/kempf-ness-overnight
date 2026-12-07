# Verification report

Run commands from `lean/` unless otherwise stated.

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

The preceding escape increment integrates 54 independently audited declarations
(50 theorems and four definitions) in seven modules. The native spectral
control, both complete moment estimates, Lagrange interpolation and escape-rate
proof chain is checked. The moment, interpolation and rate records are proved,
as is the new norm-control subclaim. The original composite spectral record
retains its unresolved Gershgorin component-counting assertion and is only
partially proved. All original source statements, evidence, hypotheses and
histories are retained, along with all 283 preceding modules and 216 research
fingerprints. At that stage there were 290 modules, 3,425 declarations and 205 records;
68 asserted records remained unresolved. Full integrated verification passed all 3,425
axiom audits and all twelve commands. The final check matched all 294
frozen/reported/current input hashes and nine pinned revisions.

The completed 283-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-escape-audit.json`
(SHA256 `3b373093c1985221fa97e6fc3dcc572fa89cc3f966ebd60979f7d5208fb5d0ed`) and
`/tmp/kempf-ness-claims-before-escape-audit.json`
(SHA256 `96d0bf9ded3efe64d1f442c61643a15485842f50818f27613cab7c0c4613b7d1`).

The preceding Cayley increment integrates 135 independently audited declarations
(110 theorems, 24 definitions and one abbreviation) in eight modules. The source
critical-system equivalence is proved; two newly separated source records
preserve the checked positive-domain correction and integer-coefficient proof.
The original claim statement, hypotheses, evidence and history are unchanged.
All 275 preceding proof modules and 216 research fingerprints are preserved.
The tree at that stage had 283 modules, 3,371 declarations and 204 records;
71 asserted records remained unresolved. Full integrated verification passed all 3,371 axiom audits and all twelve commands.
The final check matched all 287 frozen/reported/current inputs and nine pinned revisions.
The completed 275-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-cayley-audit.json`
(SHA256 `3b4fa7c898dfb7a0cebb6e4fa4f3f327aaf00a4dc2e72cb2f4033dd8ec12edea`) and
`/tmp/kempf-ness-claims-before-cayley-audit.json`
(SHA256 `179e4e916d67574efe44493712097eb02bfa076c41f30f71aeadcfe44457f2ce`).

The preceding signed-permutation/Hessian increment integrates 48 independently
audited declarations (40 theorems, eight definitions) in four modules.
The unperturbed native critical locus, exact count and nondegeneracy are proved.
Its original statement, evidence, hypotheses and proof history are preserved,
as are all 271 preceding proof modules and 216 research fingerprints. The
tree at that stage had 275 modules, 3,236 declarations and 202 source records;
72 asserted records remained unresolved. Full integrated verification passed all
twelve commands and every declaration axiom audit. The final check matched
all 279 frozen/reported/current hashes and nine pinned revisions.
The completed 271-module report and inventory
are preserved in `/tmp/kempf-ness-verification-before-brockett-hessian-audit.json`
(SHA256 `4249e28000cd470ccf98bf9bcc019d079ce78973582fd48da7f04a2f865aee0c`)
and `/tmp/kempf-ness-claims-before-brockett-hessian-audit.json`
(SHA256 `92c31703188011affe6e8356a779ea487fd328f038c611da0a499b1c64b40fc7`).

The preceding Gramian/Brockett increment integrates 69 independently audited
declarations (61 theorems, eight definitions) in seven modules. Native source
Gramian flow, the actual Brockett identity and the native criticality conditions
are proved. The three prior histories and all original mathematical statements,
hypotheses and evidence levels are retained. All 264 preceding proof modules
and 216 research fingerprints are unchanged. That tree had 271 modules,
3,188 declarations and 202 records; 73 asserted records remained unresolved.
Full integrated verification passed all twelve commands and every axiom audit.
Its final check matched all 275 input hashes and nine pinned revisions.
The completed 264-module report and
inventory are preserved in
`/tmp/kempf-ness-verification-before-gramian-source-flow-audit.json`
(SHA256 `7f59d29372139e954cc51028959add983aa01ecd024bd0a17dada3fc30e1f424`)
and `/tmp/kempf-ness-claims-before-gramian-source-flow-audit.json`
(SHA256 `5261e78b48e29b4b8c368525a5e49278a39d7d801431c0046e8a32544c049571`).

The preceding Hankel/torus increment integrates 71 independently audited
declarations in six modules. The three Hankel records and the torus-insufficiency
record are proved, with all original statements, assumptions, evidence and
proof histories retained. All 258 preceding modules and 216 research-source
fingerprints are unchanged. That tree had 264 modules, 3,119 declarations
and 202 records; 76 asserted records remained unresolved. Full integrated
verification passed all twelve commands and all 3,119 declaration axiom audits.
The final check matched all 268 input hashes and nine pinned revisions. The completed 258-module report and inventory are
preserved in `/tmp/kempf-ness-verification-before-hankel-native-audit.json`
(SHA256 `87febeb530b76456f78345ccd895a2122ee215cff7e5f86dbb218ac6d79afd7e`)
and `/tmp/kempf-ness-claims-before-hankel-native-audit.json`
(SHA256 `e9c0c11e31e963edfb44dcecf0b45666f5169cb60db70e8e9e1c6fd4f27d15fa`).

The preceding SISO Gram/reduced-minimum increment passed all 87 independent
axiom audits, nine dependent module builds and inventory/provenance preflight:
258 modules, 3,048 declarations and 202 source records. Five source claims are
proved, with all original statements, hypotheses, evidence and prior histories
preserved. All 249 preceding proof modules and all 216 research fingerprints
remain unchanged. The separate slice geometry/dimension claim is unresolved.
Full integrated verification passed all twelve commands and all 3,048 declaration
axiom audits. The final check matched all 262 frozen/reported/current input hashes
and all nine pinned dependency revisions. The successful
249-module baseline report and inventory are preserved in
`/tmp/kempf-ness-verification-before-reduced-minimum-audit.json` (SHA256
`7eb52f978b9be8fe5983a79c050a5cfdd9e2de8fee7bcaaccad9e4deb870d07b`) and
`/tmp/kempf-ness-claims-before-reduced-minimum-audit.json` (SHA256
`173f6c682d0db10f575a02f6f3bbe1137ec4b46a3ea9b9aea39a2bbc7757542b`).

The preceding equipartition increment passed its independent 56-declaration axiom
audit, all four dependent builds and inventory/provenance preflight: 249 modules,
2,961 declarations and 202 records. The per-mode formula is corrected, with a
checked counterexample to the original, and the full aggregate multiplier
identity is proved. Both prior histories, all original source statements,
all 245 preceding proof modules and all 216 research fingerprints are preserved.
Full integrated verification passed all twelve commands and all 2,961 declaration
axiom audits. The final check matched all 253 frozen/reported/current input hashes
and all nine exact dependency revisions.

The preceding spectral increment passed its independent 72-declaration axiom
audit, all four dependent module builds and inventory preflight: 245 modules,
2,905 declarations and 202 records. Three source claims advance to proved;
their previous histories and all original statements remain intact. All 241
preceding proof modules and all 216 research fingerprints are unchanged.
Full integrated verification passed all twelve commands and all 2,905 declaration
axiom checks. The final check matched all 249 frozen/reported/current inputs
and all nine pinned dependency revisions.

The preceding positive-cone increment passed its independent 72-declaration axiom
audit, all four dependent module builds, integrated default build and inventory
preflight: 241 modules, 2,833 declarations and 202 records. All 72 declarations
are mapped; all original source statements and the revised inversion history
are retained. All 237 preceding proof modules and all 216 research fingerprints
are unchanged. Full verification passed all twelve commands and all 2,833
declaration axiom audits. The final check matched all 245 frozen/reported/current
input hashes and all nine pinned dependency revisions.

The preceding quotient-duality increment passed all four dependent module builds
and inventory/provenance preflight: 237 modules, 2,761 declarations and 202
records. All 47 new declarations are mapped; all original statements and both
revised histories are retained. All 233 preceding proof modules and all 216
research fingerprints are unchanged. The integrated default build, Lean
version, nine pinned dependency checks and all 2,761 declaration axiom audits
passed. Its final check verified all twelve successful commands and equality
of all 241 frozen/reported/current-at-completion input hashes. The successful
report and inventory are preserved before the positive-cone increment.

The preceding general-balancing/duality increment passed all six dependent module
builds and inventory/provenance preflight: 233 modules, 2,714 declarations and
202 records. All 60 new declarations are mapped; all original statements and six
revised histories are retained. All 227 preceding proof modules and 216 research
fingerprints are unchanged. Full verification passed the integrated default
build, Lean version, nine pinned dependency checks and all 2,714 declaration
axiom audits. All twelve commands succeeded and all 237 frozen/reported/current
input hashes agreed. The successful report and inventory are preserved before
the current increment, and the integration script rechecked that baseline.

The preceding Gram/Schur increment passed its combined proof probe, all three
dependent module builds and inventory/provenance preflight: 227 modules, 2,654
declarations and 202 records. All 57 new declarations are mapped, all three
revised claim histories are retained, and all 224 preceding proof modules and
216 research fingerprints are unchanged. The integrated default build, Lean
version, nine pinned dependency checks and all 2,654 declaration axiom audits
passed. The final check confirms all twelve successful commands and equality of
all 231 frozen/reported/current input hashes.

The preceding spectral-chart increment passed its five dependent module builds and
inventory/provenance preflight: 224 modules, 2,597 declarations and 202 records.
All 53 new declarations are mapped; all original source statements and five
revised histories are retained. All 219 preceding proof modules and 216 research
fingerprints are unchanged. The actual local spectral chart is proved and the
profile is complete with its explicit simple-spectrum correction. The separate
rational-stratum and source rank obligations remain unchanged. The integrated
default build, Lean version, nine pinned dependency checks and all 2,597
declaration axiom audits passed. The final check confirms all twelve successful
commands and equality of all 228 frozen/reported/current input hashes.

The preceding modal/source-scope increment passed its five targeted module builds
and inventory/provenance preflight: 219 modules, 2,544 declarations and 202 claim
records. All 27 new declarations are mapped, all 200 original statements and
three revised histories are retained, and all 214 preceding proof modules and
216 research fingerprints are unchanged. Full verification passed the integrated
default build, Lean version, nine pinned dependency checks and all 2,544
declaration axiom audits. The final check confirms all twelve successful
commands and equality of all 223 frozen/reported/current input hashes.

The preceding actual-fiber increment passed all six dependent module builds and
its inventory/provenance preflight: 214 modules, 2,517 declarations and 200 claim
records. All 74 new declarations are mapped; all 208 preceding proof modules,
199 source statements and 216 research fingerprints are preserved. Full
verification passed its integrated default build, version, nine dependency
checks and all 2,517 declaration axiom audits. The final check confirms all
twelve successful commands, nine exact pinned revisions and equality of all
218 frozen/reported/current input hashes.

The preceding residual-profile increment passed all six dependent module builds
and its inventory/provenance preflight: 208 modules, 2,443 declarations and
199 claim records. All 98 new declarations are mapped; all 202 preceding proof
modules, 198 source statements and 216 research fingerprints are preserved.
The full verification passed the integrated default build, version, nine
dependency checks and all 2,443 declaration axiom audits. The final check confirms
all twelve successful commands, nine exact pinned revisions and equality of all
212 frozen/reported/current input hashes.

The preceding native-profile increment passed all four dependent module builds
and the inventory/provenance preflight. Its integrated 202-module default
build, version, nine dependency checks and 2,345-declaration axiom audit passed.
The final check confirms all twelve successful commands, nine exact pinned
revisions and equality of all 206 frozen/reported/current input hashes.

The preceding conformal/master increment passed all four dependent module builds,
the inventory/provenance preflight, its integrated 198-module build and the
2,276-declaration axiom audit. All twelve commands succeeded, all nine pinned
dependency revisions match, and all 202 frozen/reported/current input hashes
agree.

The preceding shear increment passed its independent proofs, all four dependent
module builds, integrated default build, version, nine dependency checks and
full axiom audit for 194 modules and 2,231 declarations. All 198 frozen,
reported and current-at-completion input hashes agree.

The preceding radical/limit increment passed all four dependent module builds,
its integrated default build and its full 2,131-declaration axiom audit. All 194
frozen/reported/current-at-completion input hashes agree. The preceding
order-two Gram/energy increment passed its full audit and exact check of all
190 frozen inputs. The earlier unrestricted SISO increment passed its full audit
and exact check of all 181 frozen inputs. The earlier MIMO and
Gauss–Newton/CG increment passed its default build, full axiom audit and exact
frozen-input check. Historical rows do not certify later source revisions.

| Command or check | Outcome |
| --- | --- |
| `lake env python3 /tmp/kempf-ness-invariant-finite-accept.py` | Passed all 32 declarations, their axiom sets and two exact modules without warnings |
| `python3 /tmp/kempf-ness-invariant-finite-integrate.py` and `python3 /tmp/kempf-ness-invariant-finite-preflight.py` | Passed exact extraction, source fidelity/history, 450 imports, 4,990 declarations, preserved 448 modules and 205 other records, and 454 frozen inputs |
| `python3 /tmp/kempf-ness-invariant-finite-build.py` | Passed `lake build KempfNess.PolynomialInvariantCoefficientRows`, including both new modules |
| `python3 scripts/verify.py` (finite-basis increment) | Running with all 454 inputs frozen |
| `python3 /tmp/kempf-ness-invariant-accept.py` and `lake env python3 /tmp/kempf-ness-invariant-module-probe.py` | Passed 39 declarations, their axioms and four exact modules; lower-bound family only |
| `lake env python3 /tmp/kempf-ness-invariant-semantics-accept.py` | Passed 73 declarations, all axiom sets and eight exact modules without warnings; the first isolated import-path attempt failed before acceptance and was repaired |
| `lake env python3 /tmp/kempf-ness-invariant-reduction-accept.py` | Passed 20 coefficient/parity declarations, all axiom sets and two exact modules without warnings; temporary draft elaboration errors repaired |
| `python3 /tmp/kempf-ness-invariant-integrate.py` and `python3 /tmp/kempf-ness-invariant-preflight.py` | Passed exact extraction, original statement/history, 448 imports, 4,958 declarations, acyclic 206-record graph and 452 frozen inputs |
| `python3 /tmp/kempf-ness-invariant-build.py` | Passed all fourteen extracted modules; the recorded command builds PolynomialInvariantSpace, PolynomialIntegerCoefficients, PolynomialLieCoefficients and PolynomialInvariantParity |
| `python3 scripts/verify.py` (invariant increment) | Passed all 4,958 axiom audits, twelve commands, nine pins and 452 matching frozen/reported/current hashes |
| `python3 /tmp/kempf-ness-invariant-finalcheck.py` | Passed current inputs, exact extraction, source statement/history, preserved baseline, graph and complete axiom coverage |
| `lake env lean /tmp/kempf-ness-speed-equality-complete-probe.lean` and `python3 /tmp/kempf-ness-speed-equality-accept.py` | Passed all 59 declarations and transitive axiom sets without warnings; new-draft failures repaired |
| `lake env python3 /tmp/kempf-ness-speed-equality-module-probe.py` | Passed seven exact module bodies with their own imports and no warnings |
| `python3 /tmp/kempf-ness-speed-equality-integrate.py` and `python3 /tmp/kempf-ness-speed-equality-preflight.py` | Passed exact extraction, original statement/history, 434 imports, 4,826 declarations, acyclic 206-record graph and 438 frozen inputs |
| `lake build KempfNess.ConstantSpeedCounterexample KempfNess.SpeedEquality` | Passed all seven extracted modules; saved log records any replayed dependency warnings |
| `python3 scripts/verify.py` (equality-correction increment) | Passed all 4,826 axiom audits, twelve commands, nine pins and 438 frozen/reported/current hashes |
| `python3 /tmp/kempf-ness-speed-equality-finalcheck.py` | Passed exact extraction, source statement and correction, history, dependency graph, axioms and current-input audit |
| `lake env lean /tmp/kempf-ness-spectral-closure-complete-probe.lean` and `python3 /tmp/kempf-ness-spectral-closure-accept.py` | Passed all 30 declarations and transitive axiom sets without warnings; new-draft failures repaired |
| `lake env python3 /tmp/kempf-ness-spectral-closure-module-probe.py` | Passed four exact module bodies with their own imports and no warnings |
| `lake env lean /tmp/kempf-ness-speed-complete-probe.lean` and `python3 /tmp/kempf-ness-speed-bound-accept.py` | Passed all 18 native speed-bound declarations and axiom sets without warnings |
| `lake env python3 /tmp/kempf-ness-speed-bound-module-probe.py` | Passed all three exact speed-bound modules with their own imports and no warnings |
| `python3 /tmp/kempf-ness-spectral-speed-integrate.py` and `python3 /tmp/kempf-ness-spectral-speed-preflight.py` | Passed exact extraction, source statements/history, 427 imports, 4,767 declarations, acyclic 206-record graph and 431 frozen inputs |
| `lake build KempfNess.SpectralLearningGram KempfNess.SpectralPolynomialSystem KempfNess.LearningSpeedBound` | Passed all seven extracted modules; saved log records any replayed dependency warnings |
| `python3 scripts/verify.py` (spectral-closure/speed-bound increment) | Passed all 4,767 axiom audits, twelve commands, nine pins and 431 frozen/reported/current hashes |
| `python3 /tmp/kempf-ness-spectral-speed-finalcheck.py` | Passed exact extraction, source statements, history, dependency graph, axioms and current-input audit |
| `lake env lean /tmp/kempf-ness-helmke-complete-probe.lean` and `python3 /tmp/kempf-ness-helmke-balancing-accept.py` | Passed all 35 declarations and transitive axiom sets without warnings |
| `lake env lean /tmp/kempf-ness-elastic-probe.lean` and `python3 /tmp/kempf-ness-elastic-accept.py` | Passed all 32 declarations and transitive axiom sets without warnings; earlier new-draft failures repaired |
| `python3 /tmp/kempf-ness-helmke-elastic-integrate.py` and `python3 /tmp/kempf-ness-helmke-elastic-preflight.py` | Passed six exact modules, source statements/history, 420 imports, 4,719 declarations, the acyclic 206-record graph and 424 frozen inputs |
| `lake build KempfNess.HelmkeBalancing KempfNess.ElasticFoundation` | Passed all six extracted modules; saved log records any replayed dependency warnings |
| `python3 scripts/verify.py` (Helmke-Moore/elastic increment) | Passed all 4,719 axiom audits, twelve commands, nine pins and 424 frozen/reported/current hashes |
| `python3 /tmp/kempf-ness-helmke-elastic-finalcheck.py` | Passed exact extraction, source statements, history, dependency graph, axioms and current-input audit |
| `lake env lean /tmp/kempf-ness-circulant-complete-probe.lean` | Passed without warnings: all 33 circulant declarations |
| `python3 /tmp/kempf-ness-circulant-accept.py` | Passed all 33 independent axiom sets; 414 prior inputs, 216 sources and nine pins preserved |
| `python3 /tmp/kempf-ness-markov-multipliers-accept.py` | Passed all 22 independent multiplier axiom sets; the same prior inputs, sources and pins preserved |
| `python3 /tmp/kempf-ness-markov-circulant-accept.py` | Passed the exact combined 55 declarations and axiom sets; both parent archives preserved |
| `python3 /tmp/kempf-ness-markov-circulant-integrate.py` and `python3 /tmp/kempf-ness-markov-circulant-preflight.py` | Passed four exact module bodies, statement/history checks, 414 imports, 4,652 declarations, an acyclic 206-record graph and 418 frozen inputs |
| `lake build KempfNess.MarkovMultiplierStationarity KempfNess.CirculantSource` | Passed all four extracted modules; the saved build log records any replayed dependency warnings |
| `python3 scripts/verify.py` (multiplier/circulant increment) | Passed all 4,652 axiom audits, twelve commands, nine pins and 418 frozen/reported/current hashes |
| `python3 /tmp/kempf-ness-markov-circulant-finalcheck.py` | Passed full extraction, statement, history, source, axiom and input audit |
| `lake env lean /tmp/kempf-ness-conformal-counterexamples-source-probe.lean` | Passed without warnings: exact composition of both parent proofs, all 60 declarations |
| `python3 /tmp/kempf-ness-conformal-counterexamples-accept.py` | Passed all 60 axiom sets; 410 prior inputs, 216 research fingerprints, both parents and nine pins preserved |
| `python3 /tmp/kempf-ness-conformal-counterexamples-integrate.py` and `python3 /tmp/kempf-ness-conformal-counterexamples-preflight.py` | Passed four exact module bodies, all source/history checks, 410 imports, 4,597 declarations, an acyclic 206-record graph and 414 frozen inputs |
| `lake build KempfNess.CollidingOrbitLimit KempfNess.NormalMetricSource` | Passed all four dependent modules without new warnings; existing metric/entropy dependencies replayed prior linter warnings |
| `python3 scripts/verify.py` (conformal-counterexample increment) | Passed all 4,597 axiom audits, twelve commands, nine pins and 414 frozen/reported/current hashes |
| `python3 /tmp/kempf-ness-conformal-counterexamples-finalcheck.py` | Passed the full extraction, statement, history, source, axiom and input audit |
| `lake env lean /tmp/kempf-ness-horizontal-bundle-complete-probe.lean` | Passed without warnings: all 88 declarations. New draft alias, scalar-restriction, coordinate-rewriting, extensionality and field-notation errors repaired; no prior integrated proof changed |
| `python3 /tmp/kempf-ness-horizontal-bundle-accept.py` | Passed all 88 axiom sets; 402 prior inputs, 216 research fingerprints and nine dependency pins preserved |
| `python3 /tmp/kempf-ness-horizontal-bundle-integrate.py` and `python3 /tmp/kempf-ness-horizontal-bundle-preflight.py` | Passed: eight exact module bodies, 406 imports, 4,537 declarations, 206 acyclic records and 410 frozen inputs; N.horizontal proved with source assertion and history preserved |
| `lake build KempfNess.HorizontalSubbundle` | Passed: all eight dependent modules |
| `python3 scripts/verify.py` (completed horizontal-bundle increment) | Passed: 406 modules, all 4,537 axiom audits and twelve commands; 410 frozen/reported/current hashes and nine pins matched |
| `python3 /tmp/kempf-ness-horizontal-bundle-finalcheck.py` | Passed: exact extraction, source scope/history, all axiom sets, commands, pins and input hashes checked |
| `lake env lean /tmp/kempf-ness-rational-degree-probe.lean` | Passed without warnings: 18 declarations including the preceding seven; initial new notation, nonzero-map, exponent-order and coefficient-namespace errors repaired |
| `python3 /tmp/kempf-ness-rational-degree-accept.py` | Passed all 18 axiom sets; 396 inputs, 216 research fingerprints and nine pins preserved |
| `lake env lean /tmp/kempf-ness-hankel-recurrence-probe.lean` and `lake env lean /tmp/kempf-ness-rational-realizability-probe.lean` | Passed without warnings: finite recurrence implies finite Hankel rank; common denominators give the required recurrence. Initial new matrix-sum and equality elaboration errors repaired |
| `lake env lean /tmp/kempf-ness-mcmillan-probe.lean` and `lake env lean /tmp/kempf-ness-rational-stratum-probe.lean` | Passed without warnings: exact minimal realization, least-order/Hankel-rank equality and the actual rational-transfer homeomorphism onto the entire stratum |
| `python3 /tmp/kempf-ness-rational-stratum-accept.py` | Passed all 55 axiom sets, exact six-module components and both parent hashes; 396 prior inputs, 216 sources and nine pins preserved |
| `python3 /tmp/kempf-ness-rational-stratum-integrate.py` and `python3 /tmp/kempf-ness-rational-stratum-preflight.py` | Passed: six exact bodies, 398 imports, 4,449 declarations, 206 acyclic records and 402 frozen inputs; N.setup.dimension proved without changing its original assertion |
| `lake build KempfNess.RationalStratum` | Passed: all six dependent modules |
| `python3 scripts/verify.py` (completed rational-stratum increment) | Passed: 398 modules, all 4,449 axiom audits and twelve commands; 402 frozen/reported/current hashes and nine pins matched |
| `python3 /tmp/kempf-ness-rational-stratum-finalcheck.py` | Passed: exact extraction, full source scope/history, all axiom sets, commands, pins and input hashes checked |
| `lake env lean /tmp/kempf-ness-proper-transfer-data-probe.lean` | Passed: all seven native rational-transfer/data declarations, no warnings |
| `python3 /tmp/kempf-ness-proper-transfer-data-accept.py` | Passed: all seven independent axiom sets; 396 inputs, 216 research sources and nine pins preserved; integration pending |
| `lake env lean /tmp/kempf-ness-hankel-state-realization-probe.lean` | Passed: 31 constructive realization/rank declarations, no warnings; initial local noncomputability, arithmetic and API errors repaired |
| `python3 /tmp/kempf-ness-hankel-state-realization-accept.py` | Passed: all 31 independent axiom sets; 392 inputs, 216 research fingerprints and nine pins preserved |
| `lake env lean /tmp/kempf-ness-hankel-stratum-probe.lean` | Passed: all 66 declarations, no warnings; the stratum uses the inherited subtype topology |
| `python3 /tmp/kempf-ness-hankel-stratum-accept.py` | Passed: all 66 independent axiom sets; both immutable parents, all 392 prior inputs, 216 research fingerprints and nine pins preserved |
| `python3 /tmp/kempf-ness-hankel-stratum-integrate.py` and `python3 /tmp/kempf-ness-hankel-stratum-preflight.py` | Passed: four exact bodies, 392 imports, 4,394 declarations, all 206 acyclic records and 396 frozen inputs; source scope and remaining obligations preserved |
| `lake build KempfNess.HankelStratum` | Passed: all four dependent modules |
| `python3 scripts/verify.py` (completed Hankel-stratum increment) | Passed: 392 modules, all 4,394 axiom audits and twelve commands; 396 frozen/reported/current hashes and nine pins matched |
| `python3 /tmp/kempf-ness-hankel-stratum-finalcheck.py` | Passed: exact extraction, source history, remaining obligations, all axiom sets, commands, pins and input hashes checked |
| `lake env lean /tmp/kempf-ness-markov-reconstruction-probe.lean` | Passed: 17 exact finite reconstruction declarations, no warnings |
| `lake env lean /tmp/kempf-ness-markov-topology-probe.lean` | Passed: all 31 declarations, no warnings; earlier local continuity API errors repaired before acceptance |
| `python3 /tmp/kempf-ness-markov-topology-accept.py` | Passed: all 31 independent axiom sets; native quotient topology, 392 inputs, 216 source fingerprints and nine pins preserved; subsequently integrated in the 66-declaration Hankel increment |
| `python3 /tmp/kempf-ness-balanced-orbit-closed-integrate.py` and `python3 /tmp/kempf-ness-balanced-orbit-closed-preflight.py` | Passed: ten exact bodies, all 67 declarations, 388 imports, 206 acyclic records, 54 unresolved assertions and 392 frozen inputs; original scope and history preserved |
| `lake build KempfNess.BalancedOrbitClosed` | Passed: all ten dependent modules |
| `python3 scripts/verify.py` (completed closed-orbit increment) | Passed: 388 modules, all 4,328 axiom audits and twelve commands; 392 frozen/reported/current hashes and nine pins matched |
| `python3 /tmp/kempf-ness-balanced-orbit-closed-finalcheck.py` | Passed: original scope, exact source history, all axiom sets, commands, pins and input hashes checked |
| `lake env lean /tmp/kempf-ness-balanced-orbit-closed-probe.lean` | Passed: all 67 declarations, no warnings |
| `python3 /tmp/kempf-ness-balanced-orbit-closed-accept.py` | Passed: all 67 independent axiom sets, exact immutable parents, 382 inputs, 216 source fingerprints and nine pins preserved; subsequently integrated in the complete closed-orbit increment |
| `lake env lean /tmp/kempf-ness-patched-realization-probe.lean` | Passed: two matrix-patching statements and both axiom audits, no warnings; autonomous-conjugacy construction subsequently checked in the complete 67-declaration proof |
| `lake env lean /tmp/kempf-ness-finite-frame-closure-probe.lean` | Passed: 27 declarations, empty final log; preceding draft failed on a dual-coordinate definitional-elaboration timeout, repaired by an explicit coordinate identity |
| `lake env lean /tmp/kempf-ness-semisimple-matrix-probe.lean` | Passed: nine declarations, empty final log; preceding draft API/instance elaboration failures were repaired |
| `lake env lean /tmp/kempf-ness-matrix-orbit-closure-probe.lean` | Passed: all 16 semisimple/matrix declarations, empty final log; preceding draft rewrite and closed-set lemma-name errors were repaired |
| `python3 /tmp/kempf-ness-orbit-structure-accept.py` | Passed: all 43 independent axiom sets; all 382 integrated inputs, 216 research fingerprints and nine pins preserved; subsequently integrated in the complete closed-orbit increment |
| `lake env lean /tmp/kempf-ness-patched-gauge-probe.lean` and `lake env lean /tmp/kempf-ness-patched-gauge-axioms.lean` | Passed: explicit invertible patched gauge, permitted axioms only; integration pending |
| `python3 /tmp/kempf-ness-reachable-decomposition-accept.py` | Passed: all 69 independent axiom sets, including 34 new declarations and the immutable 35-declaration prefix; 375 inputs, 216 research fingerprints and nine pins preserved |
| `python3 /tmp/kempf-ness-balanced-decomposition-consolidate.py` | Passed: byte-identical 69-declaration source/audit archive, seven components and both parent archives preserved |
| `python3 /tmp/kempf-ness-balanced-decomposition-integrate.py` and `python3 /tmp/kempf-ness-balanced-decomposition-preflight.py` | Passed: seven exact bodies, all 69 new declarations, 378 imports, 206 acyclic records and 382 frozen inputs; 371 prior modules, claim statuses and 216 research fingerprints preserved |
| Initial combined extraction guard | Rejected the proposed `BalancedProjection` filename because that module already existed; stopped before writes. The new module was renamed `BalancedInvariantProjection`, then extraction passed. This was an integration-helper error, not a failure of an existing proof. |
| `lake build KempfNess.NormalSemisimple` | Passed: all seven dependent modules |
| `python3 scripts/verify.py` (completed balanced decomposition increment) | Passed: 378 modules, all 4,261 axiom audits and twelve commands; all 382 frozen/reported/current hashes and nine pins matched |
| `python3 /tmp/kempf-ness-balanced-decomposition-finalcheck.py` | Passed: complete provenance/source-history checks, twelve successful commands, nine pins and all 382 input hashes matched |
| `lake env lean /tmp/kempf-ness-balanced-reachable-probe.lean` | Passed: all 35 structural declarations; earlier draft-only coercion/API errors repaired before acceptance |
| `python3 /tmp/kempf-ness-balanced-reachable-accept.py` | Passed: all 35 independent axiom sets; 375 integrated inputs, 216 research fingerprints and nine pins unchanged at that stage; now integrated within the 69-declaration decomposition |
| `python3 /tmp/kempf-ness-ho-kalman-integrate.py` and `python3 /tmp/kempf-ness-ho-kalman-preflight.py` | Passed: seven exact extracted bodies, all 80 new declarations, 371 imports, 206 acyclic records and 375 frozen inputs; 364 prior modules, original statements and 216 research fingerprints preserved |
| `lake build KempfNess.HoKalmanSource KempfNess.HoKalmanOrderedSVD` | Passed: all seven dependent modules |
| `python3 scripts/verify.py` (completed Ho--Kalman increment) | Passed: 371 modules, all 4,192 axiom audits and twelve commands; all 375 frozen/reported/current hashes and nine pins matched |
| `python3 /tmp/kempf-ness-ho-kalman-finalcheck.py` | Passed: full provenance and source-history checks, twelve successful commands, nine pins and all 375 frozen/reported/current hashes matched |
| `lake env lean /tmp/kempf-ness-ho-kalman-full-probe.lean` | Passed: all 80 declarations, including full ordered SVD existence and actual source recovery |
| `python3 /tmp/kempf-ness-ho-kalman-accept.py` (`lake env lean /tmp/kempf-ness-ho-kalman-all-axioms.lean`) | Passed: 80 explicit axiom checks, only standard permitted foundations; all 368 inputs, 216 research fingerprints and nine pins unchanged at that stage; now integrated |
| `python3 -m py_compile /tmp/kempf-ness-ho-kalman-integrate.py` | Passed: syntax check only. Guarded integration subsequently ran after successful full verification of the unchanged 364-module tree |
| `python3 /tmp/kempf-ness-banded-transient-integrate.py` and `python3 /tmp/kempf-ness-banded-transient-preflight.py` | Passed: three exact extracted bodies, all 44 new declarations, 364 imports, 206 acyclic records and all 368 frozen inputs; 361 prior modules, source statements and 216 research fingerprints preserved |
| `lake build KempfNess.BandedTransientSimple KempfNess.BandedInitialization` | Passed: all three dependent modules |
| `python3 scripts/verify.py` (completed sampler increment) | Passed: 364 modules, all 4,112 axiom audits and twelve commands; all 368 frozen/reported/current hashes and nine pins matched |
| `python3 /tmp/kempf-ness-banded-transient-finalcheck.py` | Passed: full provenance, source-history and axiom checks; twelve successful commands, nine pins and all 368 frozen/reported/current hashes matched |
| `python3 /tmp/kempf-ness-banded-transient-audit.py` | Passed: all 44 sampler, native-spectrum, Euclidean-amplification and arbitrary-dimensional initialization declarations; only permitted axioms; all 365 inputs, 216 research fingerprints and nine pins unchanged at that stage; now integrated |
| `lake env lean /tmp/kempf-ness-banded-transient-probe.lean`, `lake env lean /tmp/kempf-ness-banded-transient-full-probe.lean`, `lake env lean /tmp/kempf-ness-banded-initialization-probe.lean` and the first all-44 audit | Initial introduced drafts failed on a matrix API name, a missing notation scope, dependent finite-index inference, a matrix-vector rewrite direction and extended-nonnegative rational inequalities. Explicit motives and library cancellation/order lemmas resolved them before the successful all-44 audit. No failed draft was accepted |
| `python3 -m py_compile /tmp/kempf-ness-banded-transient-audit.py /tmp/kempf-ness-banded-transient-integrate.py` | Passed: syntax checks. Guarded integration subsequently ran after successful full verification of the unchanged 361-module tree |
| `python3 /tmp/kempf-ness-entropy-native-hessian-integrate.py` and `python3 /tmp/kempf-ness-entropy-native-hessian-preflight.py` | Passed: nine exact extracted module bodies, all 95 new declarations, 361 imports, 206 acyclic claim records and all 365 frozen inputs; 352 preceding modules and 216 research fingerprints preserved |
| `lake build KempfNess.EntropyChartComplete` | Passed: all nine dependent modules |
| `python3 scripts/verify.py` (completed native Hessian increment) | Passed: 361 modules, all 4,068 axiom audits and twelve commands; all 365 frozen/reported/current hashes and nine pins matched |
| `python3 /tmp/kempf-ness-entropy-native-hessian-finalcheck.py` | Passed: full provenance and statement-history preflight; all 4,068 permitted axiom sets, twelve successful commands, nine pins and all 365 frozen/reported/current hashes |
| `python3 /tmp/kempf-ness-entropy-hessian-audit.py` | Passed: all 27 source mixed-derivative, Gram-velocity and normalization declarations; only permitted foundational axioms; all 356 current inputs unchanged |
| `python3 /tmp/kempf-ness-entropy-chart-audit.py` | Passed: all 46 smooth chart, open-domain, bijection, normalized derivative and native critical-Hessian chain-rule declarations; only permitted axioms; all 356 inputs unchanged |
| `python3 /tmp/kempf-ness-entropy-native-hessian-audit.py` | Passed: all 95 declarations, including both preceding archives, with native second Frechet derivative, actual source bridges, unique restricted operator, native determinant, positivity and balanced source coverage; all 356 inputs and nine pins unchanged at that stage; now integrated |
| `lake env lean /tmp/kempf-ness-entropy-chart-probe.lean`, `lake env lean /tmp/kempf-ness-entropy-chart-full-probe.lean`, `lake env lean /tmp/kempf-ness-hessian-chain-probe.lean` and `lake env lean /tmp/kempf-ness-entropy-native-hessian-probe.lean` draft runs | Initial introduced drafts failed on matrix-entry simplification, a recursive smoothness tactic, omitted imports, library names, inferred base points and a pair-curve inference timeout. Explicit finite sums, typed base points and explicit curve arguments fixed these before the successful all-95 audit. Failed draft declarations were not accepted |
| `python3 -m py_compile /tmp/kempf-ness-entropy-native-hessian-audit.py` and `python3 -m py_compile /tmp/kempf-ness-entropy-native-hessian-integrate.py` | Passed: syntax checks; guarded integration subsequently ran after the completed 352-module verification |
| `git diff --check` (repository root) | Passed after the independent native Hessian proof; no whitespace errors |
| `python3 /tmp/kempf-ness-symmetric-frame-full-audit.py` | Passed: 112 declarations and permitted axiom sets, native symmetric determinant, spectral and unitary source coverage; integrated above |
| `python3 /tmp/kempf-ness-entropy-two-full-audit.py` | Passed: all 161 axiom checks, including 49 new two-state declarations with full balanced source coverage; integrated above |
| `python3 /tmp/kempf-ness-entropy-split-audit.py` | Passed: all 174 axiom checks, including 13 new native real determinant/logarithm declarations; all 339 prior proof/control inputs unchanged |
| `lake env lean /tmp/kempf-ness-hankel-pluriharmonic-probe.lean` and `python3 /tmp/kempf-ness-hankel-pluriharmonic-audit.py` | Passed: 11 declarations, all permitted axiom sets, local C2 and native complex-line harmonicity on a common neighborhood, actual Markov-Hankel bridge; 335 prior modules and all 339 inputs unchanged |
| `python3 /tmp/kempf-ness-entropy-integrate.py` and `python3 /tmp/kempf-ness-entropy-preflight.py` | Passed: 17 exact extracted proof bodies, 352 imports, 3,973 declarations, acyclic 206-record graph and all 356 frozen inputs; 335 prior modules and 216 research fingerprints preserved |
| `lake build KempfNess.EntropyLog KempfNess.HankelPluriharmonic` | Passed: all 17 new dependent modules |
| Initial extracted entropy build | Failed in the newly added `EntropyTwoBalance` because its `OrderTwoBoundary` import was omitted during extraction. The import already existed in the accepted independent archive and was restored. All proof bodies and the other 355 proof/control inputs were unchanged; hashes were refreshed and preflight passed before rerunning the build |
| `python3 scripts/verify.py` (completed entropy increment) | Passed: 352 modules, all 3,973 axiom audits and twelve commands; nine pinned revisions and all 356 frozen/reported/current hashes matched |
| `python3 /tmp/kempf-ness-entropy-finalcheck.py` | Passed: complete registration/provenance preflight, all 3,973 permitted axiom sets, twelve successful commands and exact match of all 356 frozen/reported/current hashes |
| Earlier symmetric determinant prototype | A dependent realization rewrite failed; substitution resolved it before the successful audit. Accepted proofs were unchanged |
| Earlier real-split prototypes | Two rewrites failed because the subtype property used star notation while the target used conjugate transpose. Explicit typed equalities resolved them before the successful audit. These were new-draft failures |
| Earlier pluriharmonicity prototypes | The predicate was strengthened to a common neighborhood before acceptance. Analytic composition arguments and eventual-equality types then needed explicit annotations; the corrected proof compiled and all axioms passed. These were new-draft failures |
| `python3 /tmp/kempf-ness-hamiltonian-audit.py` | Passed: all 45 declarations and permitted axioms; explicit symplectic normalization, actual unitary velocity, bijective dual identification and smooth equivariant moment map; all 336 integrated inputs unchanged |
| `lake build KempfNess.HamiltonianMoment` | Passed: all three extracted proof modules |
| `python3 /tmp/kempf-ness-hamiltonian-integrate.py` and `python3 /tmp/kempf-ness-hamiltonian-preflight.py` | Passed: 335 imports, 3,788 declarations, N.moment proved with all 50 associated declarations, acyclic 206-record graph and 59 unresolved assertions; original statements, dependencies, 332 prior modules and 216 research fingerprints preserved |
| `python3 scripts/verify.py` (completed Hamiltonian increment) | Passed: 335 modules, all 3,788 axiom audits and twelve commands; nine pinned revisions and all 339 frozen/reported/current input hashes matched |
| `python3 /tmp/kempf-ness-hamiltonian-finalcheck.py` | Passed: complete registration/provenance preflight, all 3,788 permitted axiom sets, twelve successful commands and exact match of all 339 frozen/reported/current hashes |
| `python3 /tmp/kempf-ness-siso-frame-audit.py` | Passed: all 46 declarations and permitted axioms; canonical frame determinant, native full horizontal Gram and exact gauge transport; all 315 preceding proof inputs and pinned configuration unchanged |
| `lake env lean /tmp/kempf-ness-siso-frame-metric-probe.lean` | Passed: all 81 declarations then present, including the actual local chart, its derivative and intrinsic complex quotient metric |
| `python3 /tmp/kempf-ness-siso-frame-full-audit.py` | Passed: all 85 declarations and permitted axioms, including the preceding 46; actual chart metric determinant, balanced existence and native gauge coverage; all 325 integrated inputs and pinned configuration unchanged |
| `lake build KempfNess.SISOFrameComplete` | Passed: all eleven dependent modules |
| `python3 /tmp/kempf-ness-siso-frame-extract.py`, `python3 /tmp/kempf-ness-siso-frame-integrate.py`, and `python3 /tmp/kempf-ness-siso-frame-preflight.py` | Passed: 332 imports, 3,743 declarations, all 85 mapped to R.frame.siso, acyclic 206-record graph and 60 unresolved assertions; original statements, dependencies, 321 prior modules and 216 research fingerprints preserved |
| `python3 scripts/verify.py` (completed SISO coordinate increment) | Passed: 332 modules, all 3,743 axiom audits and twelve commands; nine pinned revisions and all 336 frozen/reported/current input hashes matched |
| `python3 /tmp/kempf-ness-siso-frame-finalcheck.py` | Passed: complete registration/provenance preflight, all 3,743 permitted axiom sets, twelve successful commands and exact match of all 336 frozen/reported/current hashes |
| Introduced SISO draft failures | Native finite-matrix, complex-conjugation, gauge and determinant rewrites; smoothness of index-conditioned entries; projections of finite sums; dimension arithmetic; explicit derivative arguments and chart inverse/coercion rewrites were repaired before the complete audit. Failed drafts were rejected; no preceding accepted proof failed. No placeholder or added axiom was accepted |
| `python3 /tmp/kempf-ness-mimo-frame-audit.py` | Passed: all 44 declarations and permitted axioms; actual native quotient metric, residue family and derivatives, bijective tangent map and smooth local quotient chart; all 319 accepted inputs unchanged |
| `python3 /tmp/kempf-ness-mimo-frame-full-audit.py` | Passed: all 72 declarations and permitted axioms, including the earlier 44; second quotient chart, native coordinate Jacobian and exact metric determinant correction; all 319 accepted inputs unchanged |
| `lake build KempfNess.MIMOFrameJacobian` | Passed: all six dependent modules |
| `python3 /tmp/kempf-ness-mimo-frame-extract.py`, `python3 /tmp/kempf-ness-mimo-frame-integrate.py`, and `python3 /tmp/kempf-ness-mimo-frame-preflight.py` | Passed: 321 imports, 3,658 declarations, all 72 mapped to R.frame.mimo, acyclic 206-record graph and 61 unresolved assertions; all original assertions, dependencies, 315 preceding modules and 216 research fingerprints preserved |
| `python3 scripts/verify.py` (completed MIMO coordinate increment) | Passed: 321 modules, all 3,658 axiom audits and twelve commands; nine pinned revisions and all 325 frozen/reported/current input hashes matched |
| `python3 /tmp/kempf-ness-mimo-frame-finalcheck.py` | Passed: complete registration/provenance preflight, all 3,658 permitted axiom sets, twelve successful commands and exact match of all 325 frozen/reported/current hashes |
| Introduced MIMO draft failures | Finite-matrix reductions, complex-star simplification, dependent single-vector elaboration, derivative-map extensionality, scalar cancellation, smooth finite-function reduction, open-set API and projection-goal order were repaired before the complete audit. Failed drafts were rejected; no pre-existing accepted proof failed. No proof placeholder or added axiom was accepted |
| `python3 /tmp/kempf-ness-metric-two-audit.py` | Passed: all 23 declarations and permitted axioms; native one-generator projection, nonzero residue coupling, exact rank one and actual quotient metric; all 312 accepted inputs unchanged |
| `lake env lean /tmp/kempf-ness-metric-two-complete-probe.lean` | Passed: complete elementary metric, signed balancing-root bridge, exact transfer, positive denominator and complex horizontal pairings |
| `python3 /tmp/kempf-ness-metric-two-full-audit.py` | Passed: all 53 declarations and permitted axiom sets, including the earlier 23; all 312 accepted inputs unchanged |
| `lake build KempfNess.MetricTwoComplete` | Passed: all seven dependent modules |
| `python3 /tmp/kempf-ness-metric-two-extract.py`, `python3 /tmp/kempf-ness-metric-two-integrate.py`, and `python3 /tmp/kempf-ness-metric-two-preflight.py` | Passed: 315 imports, 3,586 declarations, all 53 mapped to R.metric.n2, acyclic 206-record graph and 62 unresolved assertions; all original assertions, dependencies, 308 preceding modules and 216 research fingerprints preserved |
| `python3 scripts/verify.py` (completed order-two metric increment) | Passed: 315 modules, all 3,586 axiom audits and twelve commands; nine pinned revisions and all 319 frozen/reported/current input hashes matched |
| `python3 /tmp/kempf-ness-metric-two-finalcheck.py` | Passed: complete registration/provenance preflight, all 3,586 permitted axiom sets, twelve successful commands and exact match of all 319 frozen/reported/current hashes |
| Introduced order-two draft failures | Matrix zero/function elaboration, unit inverse reduction, diagonal congruence, finite-matrix simplification and an underspecified conjugate-pairing rewrite were repaired before the successful complete audit. Failed drafts were rejected; no pre-existing accepted proof failed. No proof placeholder, extra axiom or verifier exception was accepted |
| `python3 /tmp/kempf-ness-metric-parity-audit.py` | Passed: all 22 declarations and permitted axioms; native inverse/projector parity, holomorphic-family differentiation, explicit spectral lifts and actual quotient metric; all 304 prior audit inputs unchanged |
| `python3 /tmp/kempf-ness-metric-full-audit.py` | Passed: all 53 declarations and permitted axioms, including the 22 above; concrete complete skew frame, native Schur correction, exact source lift Gram, native derivatives, rational transfer and exponential quotient-metric formula |
| `lake build KempfNess.MetricFormula KempfNess.MetricFamilyParity KempfNess.MetricQuotientParity` | Passed: all eight dependent modules |
| `python3 /tmp/kempf-ness-metric-extract.py`, `python3 /tmp/kempf-ness-metric-integrate.py`, and `python3 /tmp/kempf-ness-metric-preflight.py` | Passed: 308 imports, 3,533 declarations, all 53 mapped to the two proved records; acyclic 206-record graph, 63 unresolved assertions; all original statements and dependencies, 300 prior modules and 216 research fingerprints preserved |
| `python3 scripts/verify.py` (completed metric increment) | Passed: 308 modules, all 3,533 axiom audits and twelve commands; nine pinned revisions and all 312 frozen/reported/current input hashes matched |
| `python3 /tmp/kempf-ness-metric-finalcheck.py` | Passed: complete registration/provenance preflight, all 3,533 permitted axiom sets, twelve successful commands and exact match of all 312 frozen/reported/current hashes |
| Introduced metric draft failures | Sign/negation directions, explicit beta reduction, matrix function wrappers and unit coercions, transpose simplification, a diagonal-add rewrite, and the native derivative elaboration were corrected before the successful combined audit. The derivative uses a named continuous linear map and a local heartbeat bound. Debug traces were removed. Failed drafts were rejected; no pre-existing accepted proof failed |
| `python3 /tmp/kempf-ness-escape-vandermonde-audit.py` | Passed: all 22 declarations and permitted axioms; explicit weights, rank-one factorization, signed square roots, native projective finiteness and actual escape-limit bridge |
| `python3 /tmp/kempf-ness-escape-five-audit.py` | Passed: all 28 declarations and permitted axioms, including the 22 above; five-dimensional moment equations imply native rank one; all 294 preceding audit inputs unchanged |
| `python3 /tmp/kempf-ness-weighted-two-audit.py` | Passed: all 13 declarations and permitted axioms; native O(2,C) criticality, diagonal/antidiagonal classification, empty full-critical-point set and explicit nonzero exceptional polynomial |
| `python3 /tmp/kempf-ness-nonreciprocal-audit.py` | Passed: all 14 declarations and permitted axioms; full-gauge obstruction, symmetric-unitary version and exact minimal balanced counterexample to the two-equation assertion |
| `lake build KempfNess.EscapeFiveRank KempfNess.EscapeDirections` | Passed: all six direction modules |
| `lake build KempfNess.WeightedTwoGeneric KempfNess.NonreciprocalCounterexample` | Passed: all four boundary modules |
| Extraction, registration and `python3 /tmp/kempf-ness-directions-boundary-preflight.py` | Passed: all 55 declarations mapped, 300 default imports, 3,480 declarations, acyclic 206-record graph, original source assertions and prior histories retained, 65 unresolved assertions; all 290 preceding modules and 216 research fingerprints unchanged |
| `python3 scripts/verify.py` (completed direction and boundary increment) | Passed: 300 modules, all 3,480 axiom audits and twelve commands; nine pinned revisions and 304 frozen/reported/current input hashes matched |
| Introduced draft failures | Vandermonde coefficient and unit API normalization, scalar/matrix entry rewrites, one incorrect import path, a noncomputable annotation and the unitary-star rewrite were corrected before successful independent audits. Failed drafts were rejected; no pre-existing accepted proof failure occurred |
| `python3 /tmp/kempf-ness-escape-full-audit.py` | Passed: all 54 declarations and permitted axiom sets; full native moment Big-O exponent, proof that escaping power-law families have g>1, exact vanishing cutoff and source asymptotic-limit bridge. Includes all preceding 45 declarations. Archive SHA256 `b9757ca450e29cf1dd914aa85b3019c79f78883ce91d52915f7fec1135cb083d`; all 287 preceding audit inputs unchanged |
| `python3 /tmp/kempf-ness-escape-higher-check.py` | Passed: native normalized power bound, scalar power-law estimate and both actual matrix Big-O results; all three printed axiom sets permitted. The introduced draft needed one final scalar associativity normalization, fixed before the successful check and all-54 audit |
| `python3 /tmp/kempf-ness-escape-extract.py` | Passed: preserved the completed 283-module baseline and extracted all 54 audited proof bodies into seven modules |
| `lake build KempfNess.EscapeHigherMoments` | Passed: all seven extracted modules built |
| `python3 /tmp/kempf-ness-escape-integrate.py` and `python3 /tmp/kempf-ness-escape-preflight.py` | Passed: all 54 declarations mapped, original assertions/history retained, acyclic 205-record graph, all 290 direct imports and 3,425 declarations. The original Gershgorin assertion and all global counting obligations remain visible; all 283 preceding modules and 216 research fingerprints unchanged |
| `python3 scripts/verify.py` and `python3 /tmp/kempf-ness-escape-finalcheck.py` (290-module escape increment) | Passed: all 3,425 axiom audits, twelve commands, nine pins and 294 frozen/reported/current input hashes |
| `python3 /tmp/kempf-ness-cayley-finalcheck.py` | Passed: 3,371 permitted axiom sets, twelve successful commands, nine exact pinned revisions, all 287 frozen/reported/current input hashes, and all 216 research fingerprints |
| `python3 /tmp/kempf-ness-escape-rate-audit.py` | Passed: all 45 declarations and permitted axiom sets; the control product diverges, escapes are impossible for dimensions at most three, and the integer-power inequality and real-power growth exponent hold in dimensions at least four. Archive SHA256 `d50ed6a155c8a9f2a548e7c84b8163cb914b97b1a7986e9370027371e29d1a5b`; all 287 accepted inputs unchanged. Includes the preceding 38 declarations and is not yet integrated. Two introduced normalization drafts needed explicit regrouping of the scalar powers; fixed before the successful audit. Global branch counting remains unresolved |
| `python3 /tmp/kempf-ness-escape-interpolation-audit.py` | Passed: all 38 declarations and permitted axiom sets; explicit Lagrange projections, native row outer products, operator-norm comparisons and the source critical interpolation inequality. Archive SHA256 `11b3a67f747106e03300f2cb25535e52006860a74d4abdd97c2c9e23a87faa74`; all 287 accepted inputs unchanged. Includes the preceding 29 declarations and is not yet integrated. A new draft needed the outer matrix product expanded before the diagonal product; fixed before the successful audit |
| `python3 /tmp/kempf-ness-escape-moment-check.py` | Passed: all natural-power bounds and native moment limits for orders zero, one and two; all three printed axiom sets permitted. New draft issues in function powers and real/complex inverse casts were fixed |
| `python3 /tmp/kempf-ness-escape-direction-audit.py` | Passed: all 29 declarations and permitted axiom sets, including the actual limit matrix, its norm-one normalization and both weighted moment families. Archive SHA256 `1d900a446c16bce906b32a0b2cf93bb30fe66290b51361d0ced60ff7c0869aeb`; all 287 accepted inputs unchanged. Includes the preceding 18 declarations and remains independent of accepted totals. An initial new composition-normalization draft error was fixed; the higher-moment exponent formula and global counting remain unresolved |
| `python3 /tmp/kempf-ness-spectral-compact-check.py` | Passed: a native uniform norm estimate from the off-diagonal part and prescribed characteristic roots; its printed axiom set is permitted |
| `python3 /tmp/kempf-ness-spectral-full-audit.py` | Passed: all 18 declarations and permitted axiom sets, including both native critical spectral estimates in all finite dimensions; all 287 integrated audit inputs unchanged. Archive SHA256 `70396ae2916e861256f2566b9b80a0e3c6b42709e5f31fe2847ec35c14f58cca`. Independent work, excluded from accepted totals pending integration; Gershgorin component counting remains unresolved |
| Spectral draft corrections | Introduced drafts needed finite-product normalization, explicit diagonal projections and norm nonnegativity, scalar-cast unfolding, and entrywise expansion of the divided commutator. All were fixed before the successful all-18 audit; failed drafts were rejected |
| `python3 /tmp/kempf-ness-cayley-full-audit.py` | Passed: all 135 declarations and permitted axiom sets, including the preceding 96, the real and integer coefficient results and the exact coordinate count. All 279 preceding full-audit inputs unchanged. Archive SHA256 `5f43d9b10d64f3252311edaccf365a51262f338b5cd49466e342f7db65ecca22` |
| `python3 /tmp/kempf-ness-cayley-integral-check.py` | Passed: native integer numerator and denominator representatives, real-part reconstruction and formal derivative-equation compatibility; all three printed axiom sets permitted |
| `python3 /tmp/kempf-ness-cayley-coordinate-count-small-check.py` | Passed: the source upper-triangle parameter count is `n(n-1)/2`, including zero dimension, with permitted axioms |
| Coefficient and count draft corrections | Introduced reality drafts needed unambiguous scalar conjugation and polynomial coefficient normalization; integer lifts needed explicit Gaussian-to-complex casts and norm-power casts. The coordinate count needed the explicit summand in the finite-sum conversion. All were fixed before the successful all-135 audit; failed drafts were rejected |
| `python3 /tmp/kempf-ness-cayley-extract.py` | Passed: preserved the completed 275-module baseline and extracted all 135 checked proof bodies into eight modules |
| `lake build KempfNess.CayleyIntegral KempfNess.CayleyCounterexample` | Passed: all eight extracted modules built |
| `python3 /tmp/kempf-ness-cayley-integrate.py` and `python3 /tmp/kempf-ness-cayley-preflight.py` | Passed: all 135 declarations mapped, original statement and history retained, two source subclaims resolved, acyclic 204-record graph, 283 direct imports and 3,371 declarations; all 275 preceding modules and 216 research fingerprints unchanged |
| `python3 scripts/verify.py` (current Cayley increment) | Passed: all 283 modules, 3,371 permitted axiom sets and twelve commands |
| `python3 /tmp/kempf-ness-cayley-coordinates-check.py` | Passed independently: the source rational polynomial system is equivalent to native group criticality in the Cayley chart; all three printed axiom sets permitted |
| `python3 /tmp/kempf-ness-cayley-coordinates-audit.py` | Passed: all 96 declarations (76 theorems, 19 definitions, one abbreviation), including the preceding 60, and every axiom set; all 279 integrated-audit inputs unchanged. Archive SHA256 `92c525e5b9ad64c70b421c622942dff8d666bca26a825372bf5a01847eb68d0a`; not integrated |
| Polynomial and coordinate draft corrections | Introduced polynomial drafts needed decidable coordinate equality in theorem statements, the explicit inverse/division form, and scalar multiplication-order normalization. Coordinate drafts needed explicit finite-function and polynomial coefficient types and reassociation of `I*I`. All were corrected before the successful combined check and all-96 audit; no prior accepted proof changed |
| `python3 /tmp/kempf-ness-cayley-critical-check.py` | Passed independently: native matrix inverse and chart derivatives and the equivalence with actual group criticality; all four printed axiom sets permitted. The first new draft required explicit reduction of a matrix-curve lambda before rewriting |
| `python3 /tmp/kempf-ness-cayley-critical-audit.py` | Passed: all 60 declarations (53 theorems, seven definitions), including the preceding 43, and every axiom set; all 279 integrated-audit inputs unchanged. Archive SHA256 `3a3179e40e826c096284c35d51bbec0692ee0ad5666bbe3055e20c44d726d8c9`; not integrated |
| `python3 /tmp/kempf-ness-cayley-chart-audit.py` | Passed independently: all 43 declarations (39 theorems, four definitions) and every permitted axiom set; all 279 integrated-audit inputs unchanged. Archive SHA256 `7233048428e7d2ca11562f0dc140ade2ef833550f8055c80fb6602fdbc630c91`; not integrated |
| `python3 /tmp/kempf-ness-gramian-brockett-finalcheck.py` | Passed: 3,188 permitted axiom sets, twelve successful commands, nine exact pins and all 275 frozen/reported/current hashes matched |
| `python3 /tmp/kempf-ness-brockett-hessian-extract.py` | Passed: preserved the completed 271-module baseline and extracted all 48 checked declarations into four modules |
| `lake build KempfNess.BrockettCount KempfNess.BrockettHessian` | Passed: all four extracted modules built |
| `python3 /tmp/kempf-ness-brockett-hessian-integrate.py` and `python3 /tmp/kempf-ness-brockett-hessian-preflight.py` | Passed: all 48 declarations mapped, original statement and prior history preserved, acyclic 202-record graph, 275 direct imports and 3,236 declarations; all 271 preceding modules and 216 research fingerprints unchanged |
| `python3 scripts/verify.py` (signed-permutation/Hessian increment) | Passed: all twelve commands, 275 modules and 3,236 permitted declaration axiom sets |
| `python3 /tmp/kempf-ness-brockett-hessian-finalcheck.py` | Passed: all 3,236 axiom sets, twelve command outcomes, nine pins and 279 frozen/reported/current input hashes matched; source histories and all 216 research fingerprints preserved |
| `python3 /tmp/kempf-ness-cayley-reality-check.py` | Passed independently: source numerator and denominator coefficients are real, coefficientwise real-part reconstruction preserves the entire complex polynomial and its partial derivatives, and the source data specialization satisfies the checked critical-system equivalence. All three printed axiom sets permitted |
| `python3 /tmp/kempf-ness-cayley-chart-check.py` | Passed independently: complex Cayley bijection, exact positive domain, coverage of the positive special-orthogonal locus and the two-state counterexample to unrestricted positivity; all four printed axiom sets permitted. Outside registered totals |
| Cayley chart draft corrections | Introduced proof errors required reducing two matrix-product lambdas and replacing a commutative-ring tactic on matrices by an additive identity. Both were fixed before the successful check; failed drafts were rejected and no accepted proof input changed |
| `python3 /tmp/kempf-ness-brockett-hessian-audit.py` (repository root; invokes `lake env lean /tmp/kempf-ness-brockett-hessian-all-axioms.lean`) | Passed: all 48 declarations (40 theorems, eight definitions), including the 29 count/classification and nine linearization declarations, and every axiom set. The actual mixed native derivative is nondegenerate on all skew generators and all actual group-curve velocities. Archive SHA256 `5b5fdaee20770cc6c2ce5083323eb9f5920077a1b8cd68737369f5266eb7a663`; all 275 integrated-audit inputs unchanged at that time; now integrated |
| `python3 /tmp/kempf-ness-brockett-hessian-check.py` draft runs | The first introduced draft needed explicit transpose and matrix-association normalization. The next passed the mixed Hessian and generator nondegeneracy but lacked the topology notation scope in the added curve-velocity theorem. Both were fixed before the successful all-48 audit; the failed draft sources were not accepted |
| `python3 -m py_compile /tmp/kempf-ness-brockett-hessian-extract.py` (repository root) | Passed: syntax only. Guarded extraction subsequently ran after the completed 271-module full audit and all 275 frozen/reported/current hashes matched |
| `python3 /tmp/kempf-ness-brockett-linearization-check.py` (repository root; invokes `lake env lean /tmp/kempf-ness-brockett-linearization-probe.lean`) | Passed: native derivative of the critical residual along exponential curves and zero kernel on skew directions under distinct diagonal weights; both printed axiom sets permitted |
| Linearization draft corrections | The introduced first draft needed parentheses around a matrix derivative entry and explicit `Ne.symm` in a nonzero-coefficient proof. Both were fixed before the successful probe; no integrated proof input changed |
| `python3 /tmp/kempf-ness-brockett-linearization-audit.py` (repository root) | Passed: all nine declarations (seven theorems, two definitions) and every axiom set; all 275 integrated-audit inputs unchanged. Archive SHA256 `c38b84b540f01c5f3ba4088f7272c3d28a4ea6a83fbff491e8177dac9e7d4b12`; native mixed second-derivative identification remains separate |
| `python3 /tmp/kempf-ness-brockett-count-check.py` (repository root; invokes `lake env lean /tmp/kempf-ness-brockett-count-probe.lean`) | Passed: a bijection with the determinant-character kernel gives the native critical-point count `2^(n-1) * n!`, including zero dimension; both printed axiom sets permitted |
| Counting draft corrections | Introduced errors concerned recursively applying extensionality to permutation values and normalizing integer-unit casts. Explicit permutation extensionality and the two integer-unit cases fixed them. Failed drafts were rejected; no integrated proof input changed |
| `python3 /tmp/kempf-ness-brockett-count-audit.py` (repository root) | Passed: all 29 declarations (24 theorems, five definitions), including the preceding 13, and every axiom set. All 275 integrated-audit inputs unchanged. Archive SHA256 `e8949bb2afd9c63c875d656ac1945c865d0ff0c67f4f2097f502c1b4721af56a`; not integrated; nondegeneracy remains unresolved |
| Optional `ps -axo pid,ppid,etime,%cpu,rss,command` process inspection | Could not run under the filesystem/process sandbox. Authoritative command-session polling remained available and confirmed the existing audit handle live; no replacement process was started |
| `python3 /tmp/kempf-ness-brockett-permutation-check.py` (repository root; invokes `lake env lean /tmp/kempf-ness-brockett-permutation-probe.lean`) | Passed: exact native critical-locus classification, entrywise signs and determinant-one constraint; all three printed axiom sets permitted |
| Signed-permutation draft correction | The first new draft omitted explicit reduction of two matrix-entry lambdas before rewriting. Both introduced errors were fixed; the failed draft was rejected and no integrated proof input changed |
| `python3 /tmp/kempf-ness-brockett-permutation-audit.py` (repository root) | Passed: all 13 declarations and their axiom sets; all 275 current integrated-audit inputs unchanged. Archive SHA256 `aba73e25f5d96e2c6aba5301c5a1d52374fc1847946e76c77c0241aad42511f9`; classification is independent and not yet integrated; counting and nondegeneracy remain separate |
| `python3 /tmp/kempf-ness-hankel-torus-finalcheck.py` (repository root) | Passed: 3,119 permitted axiom sets, twelve successful commands, nine pins and all 268 frozen/reported/current hashes matched |
| `python3 /tmp/kempf-ness-gramian-source-flow-extract.py` (repository root) | Passed: preserved the completed baseline and extracted all 27 checked declarations into four modules |
| `lake build KempfNess.GramianSourceFlow` | Passed: all four source-flow modules built |
| `python3 /tmp/kempf-ness-gramian-source-flow-integrate.py` and `python3 /tmp/kempf-ness-gramian-source-flow-preflight.py` (repository root) | Passed: all 27 declarations mapped, N.flow.gramians proved, all source data and histories retained; intermediate 268 modules and 3,146 declarations |
| `python3 /tmp/kempf-ness-brockett-audit.py` (repository root) | Passed: all 24 original Brockett declarations and their axiom sets, including actual gauge energy, native SO membership and native complex derivative. Archive SHA256 `7bd3e6035c30a9e96ca8d577c55be85143ac0d92adb525aa2f737318ab75e79e` |
| `python3 /tmp/kempf-ness-brockett-critical-check.py` (repository root; invokes `lake env lean /tmp/kempf-ness-brockett-critical-probe.lean`) | Passed: native criticality equivalences, both symmetry conditions and the exact epsilon commutator; all three printed axiom sets permitted |
| Brockett draft corrections | Introduced draft failures in the original reduction involved trace contraction order, explicit orthogonal-group arguments and matrix-coordinate smoothness. Criticality drafts required explicit matrix reassociation and the actual `Matrix.diagonal_transpose` lemma. These errors were fixed before the all-declaration audits; failed drafts were rejected and no preceding proof module changed |
| `python3 /tmp/kempf-ness-brockett-critical-audit.py` (repository root) | Passed: all 42 declarations (38 theorems, four definitions), including the preceding 24, and every axiom set; 272 registered inputs unchanged. Archive SHA256 `460e2f7ef8547046e141124e580eb9a5f14c64b5b80dd5a4b46d7fb5a32dc048` |
| `python3 /tmp/kempf-ness-brockett-critical-extract.py` (repository root) | Passed: three modules preserve all 42 checked declaration bodies |
| `lake build KempfNess.BrockettCritical` | Passed: all three Brockett modules built |
| `python3 /tmp/kempf-ness-brockett-critical-integrate.py` and `python3 /tmp/kempf-ness-gramian-brockett-preflight.py` (repository root) | Passed: 271 imports, 3,188 declarations, all 69 new declarations mapped, three source claims proved, acyclic 202-record graph, every source statement and prior history retained; all 264 preceding modules and 216 research fingerprints unchanged |
| `python3 scripts/verify.py` (Gramian/Brockett increment) | Passed: all twelve commands, 271 modules and 3,188 permitted declaration axiom sets |
| `python3 /tmp/kempf-ness-gramian-source-flow-audit.py` (repository root) | Passed: independent build and all 27 axiom audits (23 theorems, four definitions), including the preceding 23. The actual minimal source-flow path supplies a constructed local gauge with its native generator, proving the infinite-Gramian laws at every time with convergent series. Archive SHA256 `0387daf2b6a3e216c5e9aa75f4b590baec26d43b27b90ed44dbbe64f31fae1c8`; all 268 live-audit inputs unchanged at that time; now integrated |
| Source-flow draft corrections | Introduced failures concerned using scalar-output composition for complex-valued functions of real time and leaving the translated composition unexpanded. The real-scalar chain rule and explicit function composition fixed them. The final all-27 audit has only permitted axioms |
| `python3 -m py_compile /tmp/kempf-ness-gramian-source-flow-extract.py` (repository root) | Passed: syntax only. Guarded extraction subsequently ran after the 264-module full audit and all frozen/reported/current hashes agreed |
| `lake env lean /tmp/kempf-ness-gramian-flow-probe.lean` | Passed independently: 16 declarations, actual convergent infinite Gramian congruences and native derivatives of gauge curves through identity; both printed axiom sets are permitted. Not integrated or counted as a resolved source claim |
| Gramian draft corrections | Introduced failures in the HasSum function rewrite and negation of matrix entries were fixed with explicit function equalities and entrywise reductions. The failed draft printed error-placeholder axioms; it was rejected and replaced by the successful probe. The added finite-flow draft then needed explicit rectangular matrix distributivity/associativity and Matrix.sum_apply; those introduced errors were fixed before the successful all-23 audit |
| `python3 /tmp/kempf-ness-gramian-flow-audit.py` (repository root) | Passed: independent build and all 23 axiom audits (19 theorems, four definitions), including native forward/dual Krylov and finite Gramian flow identities; outside integrated totals. Archive SHA256 `00e79ce0b1eaa6639ea273736aa09ea6dba9ee85e53b4606cd68f403159fb871`; all 268 live-audit inputs unchanged |
| `git diff --check` (repository root, after Hankel/torus integration) | Passed |
| `python3 /tmp/kempf-ness-reduced-minimum-finalcheck.py` (repository root) | Passed: all 3,048 permitted axiom sets, twelve successful commands, nine pins and all 262 frozen/reported/current hashes agree |
| `python3 /tmp/kempf-ness-hankel-native-extract.py` (repository root) | Passed: preserved the completed baseline and extracted five modules with all 42 checked proof bodies unchanged |
| `lake build KempfNess.HankelDeterminant KempfNess.HankelNativeFlow` | Passed: all five Hankel modules built |
| `python3 /tmp/kempf-ness-hankel-native-integrate.py` and `python3 /tmp/kempf-ness-hankel-native-preflight.py` (repository root) | Passed: 42 declarations mapped, three source records proved, all original statements and prior histories retained; 263 modules and 3,090 declarations before the torus addition |
| `python3 /tmp/kempf-ness-torus-determinant-audit.py` (repository root) | Passed: build and all 29 axiom audits, with the preceding audit's 262 inputs unchanged. Archive SHA256 `0a3bf9d68753fed818a001e6f2bdc41cba87d5246ba2a270e337c59e5bc1a319` |
| Torus draft corrections | Introduced draft failures involved inverse-expression rewrite order, explicit gauge qualification, finite-matrix reductions, unfolding trace diagonal application and typing the zero real continuous-linear derivative. All were fixed before the successful all-29 build/axiom audit; no preceding proof module changed |
| `python3 /tmp/kempf-ness-torus-determinant-extract.py` (repository root) | Passed: all 29 checked declaration bodies preserved in the new module |
| `lake build KempfNess.TorusDeterminant` | Passed: exact source-energy formula, native stationarity, global torus minimum, minimality, positive normalized Gram and determinant counterexample; one tactic-style linter warning |
| `python3 /tmp/kempf-ness-torus-determinant-integrate.py` (repository root) | Passed: E.torusinsufficient proved and its original history retained; all 29 declarations mapped |
| `python3 /tmp/kempf-ness-hankel-torus-preflight.py` (repository root) | Passed: 264 direct imports, 3,119 declarations, all 71 new declarations mapped, acyclic 202-record graph, four histories retained, all 258 prior modules and 216 research hashes/sizes unchanged |
| `python3 scripts/verify.py` (Hankel/torus increment) | Passed: all twelve commands, 264 modules and 3,119 permitted declaration axiom sets |
| `lake env lean /tmp/kempf-ness-hankel-native-probe.lean` | Passed independently: all 42 declarations, including the earlier 27; the native infinite Hankel variation equals the exact sum of pole-indexed maps, each with cardinal rank at most two. MIMO residue derivative factors are constructed from a local pivot. All six printed axiom sets are permitted |
| Hankel-rank draft corrections | Introduced failures concerned beta reduction of a range generator, the finite-set cardinal bound and its set coercion, and converting a zero-rank contradiction to False. Explicit reductions, a proved set equality and the standard insert-cardinality bound fixed them; no accepted module changed |
| `python3 /tmp/kempf-ness-hankel-native-audit.py` (repository root) | Passed: all 42 independent axiom audits (36 theorems, six definitions), all 262 integrated-audit inputs unchanged. Archive SHA256 `48aa1932e891d9ac8cba35b6a13f4ab6550c5862ce24d4a5903ee75f2eb5157c`; now integrated |
| `python3 -m py_compile /tmp/kempf-ness-hankel-native-extract.py /tmp/kempf-ness-hankel-native-integrate.py /tmp/kempf-ness-hankel-native-preflight.py /tmp/kempf-ness-hankel-native-finalcheck.py` (repository root) | Passed: script syntax; guarded extraction and registration subsequently ran after the 258-module full audit completed |
| `lake env lean /tmp/kempf-ness-hankel-flow-probe.lean` | Passed independently: 27 declarations, actual Markov/Hankel and rational-transfer bridges, Vandermonde determinant and norm, local spectral-flow derivatives in all state and port dimensions, and simple-spectrum coverage. All seven printed axiom sets are permitted; included in the integrated 42-declaration Hankel increment |
| Hankel draft corrections | Introduced draft failures came from expanding matrix multiplication before diagonal contraction and leaving pointwise function multiplication unreduced in a derivative identity. Explicit contraction order and beta simplification fixed them before the successful 27-declaration probe; no accepted proof module changed |
| `python3 /tmp/kempf-ness-hankel-flow-audit.py` (repository root) | Passed: all 27 axiom audits (23 theorems, four definitions), all 262 integrated-audit inputs unchanged. Archive SHA256 `5a7f5f36a9150349468641a4c6b7227d4977097fb42cf78f841f378e4d5047cd`; now integrated |
| `git diff --check` (repository root, after reduced-minimum integration) | Passed |
| `python3 /tmp/kempf-ness-equipartition-multipliers-finalcheck.py` (repository root) | Passed: all 2,961 axiom sets, twelve commands, nine pins and all 253 frozen/reported/current input hashes agree |
| `python3 /tmp/kempf-ness-reduced-minimum-extract.py` (repository root) | Passed: successful baseline report/inventory preserved; nine modules extracted with all 87 checked proof bodies unchanged |
| `lake build KempfNess.ReducedMinimum` | Passed: all nine dependent SISO Gram, logarithm, Fiedler and reduced-energy/minimum modules built |
| `python3 /tmp/kempf-ness-reduced-minimum-integrate.py` (repository root) | Passed: all 87 declarations registered, five source claims proved with original statements and prior histories retained; 258 modules and 3,048 declarations |
| `python3 /tmp/kempf-ness-reduced-minimum-preflight.py` (repository root) | Passed: exact imports and axiom-declaration list, acyclic 202-record graph, every new declaration mapped, all 249 preceding modules and 216 source hashes/sizes unchanged; 80 unresolved asserted records remain |
| `python3 scripts/verify.py` (reduced-minimum increment) | Passed: 258 modules, all 3,048 axiom audits, 202 records and all twelve commands |
| `lake env lean /tmp/kempf-ness-reduced-minimum-probe.lean` | Passed independently: 87 declarations (76 theorems, 11 definitions), including the earlier SISO/Fiedler/half-exponential work. Exact reduced-energy formula and its reality, actual gauge for every skew parameter, a balanced reduced minimizer and the identical least element of the reduced/full energy ranges. All seven printed axiom sets are permitted; now integrated in the nine-module SISO/reduced-minimum increment |
| Reduced-energy draft corrections | The first algebra probe failed because automated denominator normalization did not cancel conjugated scalar factors. Explicit commutative-ring rearrangements followed by nonzero inverse cancellation fixed both failures; the subsequent full formula/minimum probe passed. No accepted module changed |
| `python3 /tmp/kempf-ness-reduced-minimum-audit.py` (repository root) | Passed: all 87 independent declaration axiom audits (76 theorems, 11 definitions) and all 253 integrated-audit inputs unchanged. Archive SHA256 `80455c2f4da68d65d2d78da9fcd813a7840057032e72aa361d59399fcf285583`; now integrated in the nine-module SISO/reduced-minimum increment |
| `python3 -m py_compile /tmp/kempf-ness-reduced-minimum-extract.py` (repository root) | Passed: extraction script syntax; the guarded extraction subsequently ran after the preceding audit completed |
| `lake env lean /tmp/kempf-ness-orthogonal-log-probe.lean` | Passed: eight theorems prove native Hermitian-exponential injectivity, positive-matrix logarithm inversion and the real skew logarithm of a positive complex-orthogonal matrix; both printed axiom sets permitted |
| `lake env lean /tmp/kempf-ness-siso-exponential-probe.lean` | Passed: 43 declarations in total (including the checked 25), with the complete actual balanced Gram exponential representation for any consistent residue square roots and a concrete existing square-root choice. All five printed axiom sets are permitted; now integrated in the nine-module SISO/reduced-minimum increment |
| Exponential normalization draft corrections | Two introduced failures concerned simplification order for a diagonal square and the direction of the matrix-unit inverse rewrite. Both were fixed before the successful probe; no accepted module changed |
| `python3 /tmp/kempf-ness-siso-exponential-audit.py` (repository root) | Passed: all 43 independent declaration axiom audits (40 theorems, three definitions), including the preceding 25; all 253 integrated-audit inputs unchanged. Archive SHA256 `ad2ccbe11d57b89c8a928bcb6c60e3456ce5b2abb918dcc08f8b0e147bd57b00`; now integrated in the nine-module SISO/reduced-minimum increment |
| `lake env lean /tmp/kempf-ness-skew-exponential-probe.lean` | Passed independently: ten declarations construct the actual half-exponential gauge, its exact exponential Gram, complex orthogonality and positivity for every real skew parameter; all four printed axiom sets permitted. Included in the completed all-87 audit and source energy bridge |
| `lake env lean /tmp/kempf-ness-fiedler-probe.lean` | Passed: 13 declarations prove the complex pole-energy identity, its native Schur bridge, positive semidefiniteness, zero row sums and constant-vector kernel in all dimensions. All four printed axiom sets are permitted |
| Fiedler draft corrections | Introduced errors concerned simplification before matrix diagonal contraction, a dependent rewrite through a chosen square root, scalar commutativity and complex real-part coercions. These were fixed before the successful probe; no accepted module changed |
| `python3 /tmp/kempf-ness-fiedler-audit.py` (repository root) | Passed: all 13 independent axiom audits (11 theorems, two definitions) and all 253 integrated-audit inputs unchanged. Archive SHA256 `5e6f491318892166bb9f7014e8933079c40fe765a23767755d0386f85b8334ff`; now integrated in the nine-module SISO/reduced-minimum increment |
| `lake env lean /tmp/kempf-ness-siso-gram-probe.lean` | Passed independently: 12 theorems give the actual symmetric modal factor, coninvolution and determinant; all three printed axiom sets are permitted |
| `lake env lean /tmp/kempf-ness-siso-source-probe.lean` | Passed independently: 25 declarations (23 theorems, two definitions), including canonical residues and rational transfer, minimality, existence and uniqueness of the actual balanced Gram, positive definiteness and a balanced global minimum on the original transfer fiber. All seven printed axiom sets are permitted; now integrated in the nine-module SISO/reduced-minimum increment |
| SISO Gram draft correction | The initial new probe failed on underdetermined coercions from matrix units; explicit matrix types fixed those errors. No accepted proof module changed |
| `python3 /tmp/kempf-ness-siso-gram-audit.py` (repository root) | Passed: all 25 independent declaration axiom audits and all 253 integrated-audit inputs unchanged. Archive SHA256 `e1f5b5487b67a0cc668738e2003baabf3e7af81706a99e34b60d12ce8ffb768e`; now integrated in the nine-module SISO/reduced-minimum increment |
| `git diff --check` (repository root, after equipartition integration and documentation) | Passed |
| `python3 /tmp/kempf-ness-spectral-elliptic-finalcheck.py` | Passed: 2,905 permitted axiom sets, all twelve commands, nine pinned revisions and all 249 frozen/reported/current input hashes agree |
| `pdftotext -f 6 -l 7 -layout kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Passed: rechecked the actual aggregate and per-mode formulas, adjacent master equation and claimed summation |
| `python3 /tmp/kempf-ness-equipartition-multipliers-extract.py` (repository root) | Passed: preserved the complete preceding report and inventory; extracted four modules with all 56 checked proof bodies unchanged |
| `lake build KempfNess.EquipartitionCounterexample KempfNess.ResidueMultiplierCalculus` | Passed: all four new modules built; one harmless tactic-sequencing linter warning in the finite counterexample proof |
| `python3 /tmp/kempf-ness-equipartition-multipliers-integrate.py` (repository root) | Passed: all 56 declarations registered; `N.equipartition.mode` corrected and `N.equipartition.aggregate` proved, preserving both prior histories |
| `python3 /tmp/kempf-ness-equipartition-multipliers-preflight.py` (repository root) | Passed: 249 direct imports, 2,961 declarations, acyclic 202-record graph, complete new declaration mapping, unchanged original statements, all 245 preceding modules and all 216 source hashes/sizes; 85 asserted records remain unresolved |
| `python3 scripts/verify.py` (equipartition increment) | Passed: 249 modules, all 2,961 declaration axiom audits, 202 claims, all twelve commands |
| `lake env lean /tmp/kempf-ness-residue-multiplier-probe.lean` | Passed: 16 additional declarations construct explicit multipliers from nonzero modal ports, prove both stationarity equations and the aggregate residue-trace identity; all four printed axiom sets are permitted |
| `lake env lean /tmp/kempf-ness-residue-multiplier-calculus-probe.lean` | Passed independently: 56 declarations in total, including the earlier 26. The 14 additional calculus/bridge declarations prove native residue and energy derivatives, equality for any stationary multiplier family, existence of such a family, and equality with the original realization B/C energies. All eight printed axiom sets are permitted |
| Multiplier draft corrections | Introduced failures concerned folding finite sums into definitions, disambiguating scalar star multiplication and ordering simplifications before summing the variation identity. These were fixed before the successful probes; no accepted proof changed |
| `python3 /tmp/kempf-ness-equipartition-multipliers-audit.py` (repository root) | Passed: independent build and all 56 declaration axiom audits (42 theorems, 14 definitions), including the earlier 26 declarations. All permitted axiom sets and all 249 spectral-audit inputs unchanged at that check. Archive SHA256 `03061c31e0775626309fa39fe2ccbc2eabe72509f53006f0c3f44427601bb8a4`; now integrated |
| `git diff --check` (repository root, after spectral registration and independent multiplier checks) | Passed |
| `lake env lean /tmp/kempf-ness-equipartition-probe.lean` | Passed independently: 26 declarations, a corrected per-mode identity in every state and port dimension, its trace summation, and a faithful balanced minimal simple-spectrum counterexample with normalized eigenvectors. Both the printed identity and its printed summation are refuted; all five printed axiom sets are permitted. Included in the integrated 56-declaration increment |
| Equipartition draft corrections | Introduced finite-matrix simplification failures concerned `vecHead`/`vecTail` reduction and conjugates of numerals. These were fixed before the successful probe; no accepted module changed |
| `python3 /tmp/kempf-ness-equipartition-audit.py` (repository root) | Passed: all 26 declaration axiom audits (20 theorems, six definitions), with all permitted axiom sets and all 249 spectral-audit inputs unchanged at that check. Archive SHA256 `082a98e8089e7731350a626d3ac9c54ccb81f32067130de200266b938fd5d9a4`; included in the current 56-declaration increment |
| `pdftotext -f 5 -l 6 -layout kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Passed: inspected the exact three-trace formula, generator normalization, transformed skew real form and adjacent equipartition statement |
| `lake env lean /tmp/kempf-ness-spectral-elliptic-probe.lean` | Passed: exact modal commutator, actual orbit-tangent energy and operator pairing, complex-trace reality and positivity under controllability; all three printed axiom sets permitted |
| `lake env lean /tmp/kempf-ness-normal-generators-probe.lean` | Passed: diagonal and pair generator formulas, arbitrary finite ports, unitary eigenframe transport and explicit SISO residue magnitudes; all seven printed axiom sets permitted |
| `lake env lean /tmp/kempf-ness-spectral-realform-probe.lean` | Passed: actual transformed skew submodule, dimension, operator and basis transport, full coordinate quadratic form, positive basis Gram matrix and normalized determinant equality; all ten printed axiom sets permitted |
| Spectral draft corrections | Initial introduced errors concerned a missing complex-order scope/import, explicit unit coercions, simplification of finite supports, a lambda application during rewriting and real-scalar finite-sum normalization. These were fixed before extraction; no preceding accepted proof changed. One harmless tactic-sequencing linter warning remains in `NormalGenerators` |
| `python3 /tmp/kempf-ness-spectral-elliptic-audit.py` (repository root) | Passed: independent build and complete axiom audit of all 72 declarations (58 theorems, 14 definitions), with all permitted axiom sets and all 245 preceding verified inputs unchanged. Archive SHA256 `7881a601aeb5dc866e1323daa8abee97e753ab0eb2dee70183f362b91d208534` |
| `python3 /tmp/kempf-ness-spectral-elliptic-extract.py` (repository root) | Passed: four modules extracted, preserving all 72 checked proof bodies and their component hashes |
| `lake build KempfNess.NormalGenerators KempfNess.SpectralDeterminant` | Passed: all four new modules built |
| `python3 /tmp/kempf-ness-spectral-elliptic-integrate.py` (repository root) | Passed: registered all new declarations and proved `N.elliptic`, `N.elliptic.normal` and `N.entropy.coordinates`, retaining the separate orbit-volume/entropy obligations |
| `python3 /tmp/kempf-ness-spectral-elliptic-preflight.py` (repository root) | Passed: 245 direct imports, 2,905 declarations, acyclic 202-record graph, all declarations mapped, all three histories preserved, all 241 preceding modules and 216 source hashes/sizes unchanged; 87 asserted claims remain unresolved |
| `python3 scripts/verify.py` (preceding spectral increment) | Passed: integrated default build, version, nine pinned dependency checks and all 2,905 declaration axiom audits |
| `lake env lean /tmp/kempf-ness-positive-gradient-identity-probe.lean` | Passed independently: 72 declarations, actual smooth positive-cone metric with the canonical trace formula, positivity and unchanged topology, native inversion isometry, smooth actual gauge energy, native metric gradient and two-way dual trajectory correspondence, including the identity basepoint and opposite gradients there. All thirteen printed axiom sets are permitted. Now integrated and included in current totals |
| `python3 /tmp/kempf-ness-positive-gradient-extract.py` (repository root) | Passed: extracted four modules preserving all 72 archived proof bodies and their component hashes |
| `lake build KempfNess.PositiveGradient` | Passed: all four new positive-cone modules built; the integrated default build also passed |
| `python3 /tmp/kempf-ness-positive-gradient-integrate.py` (repository root) | Passed: registered all 72 declarations, preserved the previous claim history and advanced `N.duality.inversion` to proved; geodesicity and convergence remain separate obligations |
| `python3 /tmp/kempf-ness-positive-gradient-preflight.py` (repository root) | Passed: 241 direct imports, 2,833 declarations, acyclic 202-record graph, all new declarations mapped, all 237 preceding modules and all 216 source hashes/sizes unchanged; 90 asserted claims remain unresolved |
| `python3 scripts/verify.py` (preceding positive-cone increment) | Passed: integrated default build, version, nine pinned dependency checks and all 2,833 declaration axiom audits |
| `python3 /tmp/kempf-ness-positive-gradient-finalcheck.py` (repository root) | Passed: twelve successful commands, nine exact pinned revisions and all 245 frozen/reported/current input hashes equal |
| Positive-cone draft corrections | Initial new failures concerned real-scalar coercions, adjoint notation, inherited chart reducibility, nested norm-instance inference, a tangent-bundle versus trivial-bundle instance mismatch, and overly large composition elaboration. A `fun_prop` recursion crash was replaced by an explicit finite-sum proof. Explicit inherited norm instances and smaller composition lemmas fixed the remaining errors without increasing runtime limits or changing accepted modules |
| `python3 /tmp/kempf-ness-positive-gradient-audit.py` (repository root) | Passed: independent build and complete axiom audit of all 72 cone declarations (51 theorems and 21 definitions). Every axiom set is permitted. Archive `/tmp/kempf-ness-positive-gradient-checked-v1.lean`, SHA256 `3cc91fce5136a71253766f284293d26773fe7e9a3608f6beb3c90f0684aecd5b`; all frozen project inputs remain unchanged |
| `pdftotext -f 14 -l 14 -layout kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Passed: rechecked Theorem 8.9 and its distinction between inversion of actual gradient trajectories and the additional geodesic claim; the latter remains unresolved |
| `python3 /tmp/kempf-ness-quotient-duality-extract.py` (repository root) | Passed: extracted four modules with 47 distinct declarations, preserving the checked proof bodies and verifying their archive/component hashes |
| `lake build KempfNess.DualQuotientMetric KempfNess.SkewComplexification` | Passed: all four new modules built successfully |
| `python3 /tmp/kempf-ness-quotient-duality-integrate.py` (repository root) | Passed: revalidated the preceding 2,714-declaration audit and all 237 frozen hashes; registered 47 declarations, proved Theorem 4.2 and advanced metric/entropy to partially proved with the volume obligation retained |
| `python3 /tmp/kempf-ness-quotient-duality-preflight.py` (repository root) | Passed: 237 direct imports, 2,761 declarations, acyclic 202-record graph, all new declarations mapped, both claim histories preserved, all 233 previous modules and all 216 source hashes/sizes unchanged |
| `python3 scripts/verify.py` (preceding quotient-duality increment) | Passed: integrated default build, version, nine pinned dependency checks and all 2,761 declaration axiom audits |
| `python3 /tmp/kempf-ness-quotient-duality-finalcheck.py` (before positive-cone integration) | Passed: twelve successful commands, nine exact pinned revisions and all 241 frozen/reported/current input hashes equal |
| `lake env lean /tmp/kempf-ness-positive-inverse-derivative-probe.lean` | Passed independently: 13 declarations for actual positive-cone inversion, smoothness, involution and native manifold derivative. All four printed axiom sets are permitted. New draft failures in matrix-inverse arguments, entrywise smoothness and reducibility of inherited chart instances were fixed; no prior accepted proof changed. Archive SHA256 `305a1d49c5aa79d1199bdf26f68d02a4c6de9588b3dc024c1a3fec3cf7f04500`; now integrated as `PositiveInversion` and included in current totals |
| `git diff --check` (repository root, after quotient-duality registration) | Passed |
| `lake env lean /tmp/kempf-ness-skew-complexification-positive-probe.lean` | Passed independently: 20 declarations, including the preceding five restricted-operator declarations, complexification of every finite real skew-Hermitian basis, actual real/complex operator matrix and determinant equality, identification with the orbit-tangent Gram determinant, and positivity under controllability. All seven printed axiom sets are permitted. Initial new failures in namespace qualification, scalar/coercion simplification and matrix-entry rewriting were fixed. Archive `/tmp/kempf-ness-skew-complexification-checked-v1.lean`, SHA256 `62e51640e4943790666b4135ce8fd85319a52ded840d96133cad226b2f372b6a`; now integrated in the quotient-duality increment and included in current totals |
| `pdftotext -f 8 -l 8 -layout kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Passed: inspected Theorems 4.1–4.3 and kept real/complex determinant equality, induced orbit volume and the Ricci interpretation as distinct obligations |
| `lake env lean /tmp/kempf-ness-dual-quotient-metric-probe.lean` | Passed independently: 27 declarations, actual smooth quotient duality with smooth inverse, native manifold derivative, horizontal lift covariance and preservation of the existing quotient Riemannian metric. All six printed axiom sets are permitted. New draft errors in simplification, smoothness-order inference and derivative coercions were fixed. Archived as `/tmp/kempf-ness-dual-quotient-metric-checked-v1.lean`; now integrated in the quotient-duality increment and included in current totals |
| `lake env lean /tmp/kempf-ness-dual-determinant-probe.lean` | Passed independently: five declarations, actual real restriction to the skew-Hermitian subspace, equality of its determinant under duality and nonvanishing under controllability. Both printed axiom sets are permitted. New draft failures in injectivity arguments and determinant-coercion APIs were fixed. Archived as `/tmp/kempf-ness-dual-determinant-checked-v1.lean`; now integrated in the quotient-duality increment and included in current totals; no orbit-volume formula is assumed |
| `lake env lean /tmp/kempf-ness-dual-balance-probe.lean` | Passed: 21 declarations, conjugate-transpose minimality, actual dual eigenframe and inverse Gram, positive-gauge inversion and equality of minimum energies on actual transfer fibers. All six printed axiom sets are permitted. Initial new errors in star multiplication and matrix coercions were fixed. Archive SHA256 `cff2752f32928ac99b81debac95cdd558378c5883f10b10457239d954f4723e2` |
| `lake env lean /tmp/kempf-ness-persymmetry-probe.lean` | Passed: 29 declarations, including the preceding 21, unitary covariance, fixed-point characterization and the source real orthogonal-involution identity. All nine printed axiom sets are permitted. New draft failures in a dependent rewrite and an involution simplification were fixed. Archive SHA256 `8dcb79efef266e814a3277496b8f64a05e2d9bcbfe7abf81393cfe19a308e1fa` |
| `lake env lean /tmp/kempf-ness-dual-transfer-probe.lean` | Passed: 14 declarations, actual coefficient-conjugation involution, rational pencil/inverse identities, arbitrary-port rational duality, real-coefficient SISO fiber preservation and off-spectrum evaluation. All four printed axiom sets are permitted. Initial new errors in polynomial API arguments, induction syntax and rectangular matrix mapping were fixed. Archive SHA256 `987aaa34e1be4eec07bbf9cef3a9c77a33dfff0287d0bba7a3ed5a1a55eeb6cb` |
| `pdftotext -f 13 -l 15 -layout kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Passed: inspected the exact positive balancing gauge, minimum-energy, dual-frame, inversion and persymmetry statements; kept the geometric and geodesic obligations separate |
| `python3 /tmp/kempf-ness-duality-extract.py` | Archived the two new successful probes and extracted six modules with 60 declarations (55 theorems and five definitions), preserving checked proof bodies |
| Initial `lake build KempfNess.GeneralBalanceUniqueness KempfNess.Persymmetry KempfNess.DualTransfer` | Five modules passed. Persymmetry failed because its extracted imports omitted SymmetricExistence, which supplies the already proved unitary-balance lemma. This was introduced during extraction, not a pre-existing proof failure; the missing import was added |
| `lake build KempfNess.Persymmetry` | Passed after the import fix; all six extracted modules have now passed. One previously recorded unused-simp warning remains in GeneralBalanceUniqueness |
| `python3 /tmp/kempf-ness-duality-integrate.py` | Registered all six modules and 60 declarations; completed four duality records, advanced the general-balancing and inversion records without closing their unresolved implications, and retained all original statements and six histories |
| `python3 /tmp/kempf-ness-duality-preflight.py` | Passed: 233 direct imports, 2,714 declarations, acyclic 202-record graph, all 60 declarations mapped, all 227 preceding proof modules and all 216 research hashes/sizes unchanged |
| `git diff --check` (repository root, after duality integration) | Passed |
| `python3 scripts/verify.py` (general-balancing/duality increment) | Passed: integrated default build, Lean version, nine pinned dependency checks and all 2,714 declaration axiom audits |
| `python3 /tmp/kempf-ness-duality-finalcheck.py` (before adding the current modules) | Passed: twelve successful commands, nine exact pinned revisions and all 237 frozen/reported/current input hashes equal; the current integration script rechecked this saved baseline |
| `lake env lean /tmp/kempf-ness-general-balance-probe.lean` | Passed independently: 17 theorems, arbitrary-dimension global minimality and actual criticality equivalence without minimality, equality forcing positive-polar stabilization, and a single minimizing unitary orbit of critical representatives. All six printed axiom sets are permitted. Initial new failures in real-to-complex differentiability automation and realization structure-equality syntax were fixed; one unused-simp warning remains. Archived as `/tmp/kempf-ness-general-balance-checked-v1.lean`; now integrated in GeneralBalance and GeneralBalanceUniqueness and included in current totals |
| `pdftotext -f 3 -l 3 -layout kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Passed: rechecked the exact closed-orbit/critical-point/minimizing-unitary-orbit assertion. The independent proof closes its general minimum and unitary-orbit components; critical-point existence implying orbit closedness remains unproved |
| `lake env lean /tmp/kempf-ness-gram-torus-probe.lean` | Passed independently: 27 declarations (20 theorems), Gram congruence, general magnitude invariance, unit-phase covariance and a balanced minimal simple-spectrum SISO counterexample to literal normalized-entry invariance. All three printed axiom sets are permitted. Archived as `/tmp/kempf-ness-gram-torus-checked-v1.lean`; now integrated as GramTorus and included in the current totals. The prior handle was authoritatively missing, so this rerun recovered a complete result |
| Gram-torus archive and frozen-input check | Passed: archive SHA256 `abd7f5c79ec0b555ed7dc7d69dd1291aaa6dfbcd1e4fae02b7987c8dc49019a6`; all 228 inputs to the running spectral-chart audit remain unchanged |
| `lake env lean /tmp/kempf-ness-gram-normal-probe.lean` | Passed the initial normality equivalence, dual-frame formula and biorthogonality. New draft failures in diagonal matrix extensionality were fixed. The final extended version is checked in the combined Schur probe below |
| `lake env lean /tmp/kempf-ness-schur-probe.lean` | Passed: 57 declarations, including all Gram-torus proofs, normality and actual dual eigenvectors, and the actual positive-square-root Schur inequality with equality iff the Gram matrix is diagonal for distinct eigenvalues. All ten printed axiom sets are permitted. New draft failures in a matrix scalar-action lemma name, gauge-name disambiguation, simplification and inference of the one-sided limit filter were fixed; no prior proof changed |
| Gram/Schur checked archive | `/tmp/kempf-ness-gram-schur-checked-v1.lean`, SHA256 `90627886484826126a15c90b3956a39f84151184df82aaa3cfbf3133bcee91aa`; 47 theorems and ten definitions |
| `pdftotext -f 4 -l 4 -layout kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Passed: inspected the exact Gram-normality, dual-frame, residual-torus and Schur statements, including the preceding simple-eigenvalue scope |
| `python3 /tmp/kempf-ness-gram-schur-extract.py` | Extracted three modules with exactly the 57 checked declarations and matching archived component fingerprints |
| `lake build KempfNess.Schur` | Passed all three extracted modules |
| `python3 /tmp/kempf-ness-gram-schur-integrate.py` | Registered all three modules; proved N.gram.normal and N.schur; corrected N.gram.torus with a checked counterexample and replacement; preserved all original statements and three revised histories |
| `python3 /tmp/kempf-ness-gram-schur-preflight.py` | Passed: 227 direct imports, 2,654 declarations, acyclic 202-record graph, all 57 declarations mapped, all 224 preceding proof modules and 216 research hashes/sizes unchanged |
| `git diff --check` (repository root, after Gram/Schur integration) | Passed |
| `python3 scripts/verify.py` (Gram/Schur increment) | Passed: integrated default build, Lean version, nine pinned dependency checks and all 2,654 declaration axiom audits |
| `python3 /tmp/kempf-ness-gram-schur-finalcheck.py` | Passed: all twelve commands succeeded, nine pinned revisions match, all 231 frozen/reported/current input hashes agree, and all 2,654 axiom sets contain only permitted dependencies |
| `lake env lean /tmp/kempf-ness-rank-one-factors-probe.lean` | Passed: six declarations constructing normalized factors from actual matrix rank one and identifying the positive scale with Frobenius norm; two permitted printed axiom sets. Initial new failures in the rank-zero contradiction and final commutative product identity were fixed |
| `lake env lean /tmp/kempf-ness-modal-source-probe.lean` | Passed: sixteen declarations including the prior minimality and factor lemmas, source square-root-scaled modal realization, exact residues, minimality, row/column magnitudes and actual rational transfer. Three printed axiom sets are permitted |
| `lake env lean /tmp/kempf-ness-spectral-slice-probe.lean` | Passed: two infinitesimal slice-uniqueness lemmas and a permitted printed axiom set. The initial draft assumed an unavailable Zero instance on Realization; the final statement uses zero in the actual ambient coordinate space |
| `lake build KempfNess.ModalSource KempfNess.ProfileScope` | Passed all four extracted modal/factor/source/scope modules |
| `lake build KempfNess.SpectralSlice` | Passed |
| Initial `python3 /tmp/kempf-ness-modal-source-preflight.py` | Rejected a new module comment because an ordinary English word matched the forbidden-placeholder scanner. Reworded the comment without changing a proof and updated its fingerprint; no prior module changed |
| `lake build KempfNess.ModalSource` | Passed after the comment-only fingerprint correction, rebuilding RankOneFactors and its dependent module |
| `python3 /tmp/kempf-ness-modal-source-integrate.py` | Registered five modules, proved N.profile.modal and refuted N.profile.global; retained all original source statements and three revised histories; kept the local complex spectral-chart obligation open |
| `python3 /tmp/kempf-ness-modal-source-preflight.py` | Passed: 219 direct imports, 2,544 declarations, acyclic 202-record graph, all 27 new declarations mapped, all 214 preceding proof modules and 216 research hashes/sizes unchanged |
| `python3 scripts/verify.py` (preceding modal/source-scope increment) | Passed: integrated default build, Lean version, nine pinned dependency checks and all 2,544 declaration axiom audits |
| `python3 /tmp/kempf-ness-modal-source-finalcheck.py` | Passed: all twelve commands succeeded, nine pinned revisions match, all 223 frozen/reported/current input hashes agree, and all 2,544 axiom sets contain only permitted dependencies |
| `lake env lean /tmp/kempf-ness-spectral-model-probe.lean` | Passed independently: 27 declarations, free model dimension n(m+p), bijective actual quotient derivative, open local coordinate domains, and a complex smooth chart on the actual transfer quotient with a smooth inverse and the correct forward projection. Four printed axiom sets are permitted. New draft errors in finite-dimensional simplification, a derivative rewrite, the inverse-function import and subtype/coercion elaboration were fixed. The archive is `/tmp/kempf-ness-spectral-model-checked-v1.lean`; these results are now integrated in the current 53-declaration spectral increment |
| `lake env lean /tmp/kempf-ness-spectral-residue-probe.lean` | Passed: 53 declarations including the preceding 27, exact polynomial/rational residue inverses, open residue patches with inherited topology, complex smooth coordinate changes, arbitrary rank-one residue coverage, diagonalization from distinct eigenvalues, and an actual quotient chart through every minimal simple-spectrum realization. All eleven printed axiom sets are permitted. New draft errors in matrix coercions, product/subtype elaboration, a conditional reduction and eigenvalue API names were fixed; no prior proof changed |
| `pdftotext -f 2 -l 3 -layout kempf-ness-linear-systems-notes-v6.pdf -` and `pdftotext -f 4 -l 5 -layout kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Passed: rechecked the source definition of Sigma as the minimal-triple quotient, the explicit simple-eigenvalue chart qualification and the conflicting unrestricted profile wording |
| `python3 /tmp/kempf-ness-spectral-chart-extract.py` | Extracted five modules with exactly the 53 checked declarations and matching archived component fingerprints |
| `lake build KempfNess.SpectralCoverage` | Passed all five extracted modules |
| `python3 /tmp/kempf-ness-spectral-chart-integrate.py` | Registered all five modules and declarations; completed N.spectral.chart and the corrected N.profile; retained every source statement, all five revised histories and the separate N.setup.dimension obligation |
| `python3 /tmp/kempf-ness-spectral-chart-preflight.py` | Passed: 224 direct imports, 2,597 declarations, acyclic 202-record graph, all 53 declarations mapped, all 219 preceding modules and 216 research hashes/sizes unchanged |
| `git diff --check` (repository root, after spectral integration) | Passed |
| `python3 scripts/verify.py` (preceding spectral-chart increment) | Passed: integrated default build, Lean version, nine pinned dependency checks and all 2,597 declaration axiom audits |
| `python3 /tmp/kempf-ness-spectral-chart-finalcheck.py` | Passed: all twelve commands succeeded, nine pinned revisions match, all 228 frozen/reported/current input hashes agree, and all 2,597 axiom sets contain only permitted dependencies |
| `lake build KempfNess.ProfileFiberSmooth` | Passed all four extracted fiber/topology/realization/smooth modules |
| `lake env lean /tmp/kempf-ness-gram-unitary-kernel-probe.lean` | Passed: two Gram-kernel equivalences and a permitted printed axiom set. The introduced subtype-coercion rewrite error was fixed before extraction |
| `lake build KempfNess.ProfileFiberDifferential` | Passed: ambient inclusion, actual quotient derivative, surjectivity, kernel dimension and exact skew-Hermitian generator characterization |
| `lake env lean /tmp/kempf-ness-profile-fiber-velocity-probe.lean` | Passed: four native tangent/curve bridges and two permitted printed axiom sets. Introduced dependent tangent-map and function-composition rewrite errors were fixed; no prior proof changed |
| `lake build KempfNess.ProfileFiberTangents` | Passed; all six actual-fiber modules compile |
| `python3 /tmp/kempf-ness-profile-fiber-integrate.py` | Registered all six modules and N.profile.fiber; retained all original source statements and both revised histories; preserved the separate source spectral-chart/factor obligations |
| `python3 /tmp/kempf-ness-profile-fiber-preflight.py` | Passed: 214 direct imports, 2,517 declarations, acyclic 200-record graph, all 74 new declarations mapped, all 208 preceding modules and 216 research hashes/sizes unchanged |
| `python3 scripts/verify.py` (actual-fiber baseline) | Passed: integrated 214-module default build, version, nine dependency revisions and all 2,517 permitted declaration axiom sets |
| `python3 /tmp/kempf-ness-profile-fiber-finalcheck.py` | Passed: all preflight checks, twelve successful commands, nine exact pinned revisions and equality of all 218 frozen/reported/current input hashes |
| `lake env lean /tmp/kempf-ness-modal-minimal-probe.lean` | Passed independently: five theorems deriving controllability and observability from distinct diagonal poles and nonzero modal residues, with two permitted printed axiom sets. Initial new failures in negated-equality notation and the transpose-diagonal lemma name were fixed. These results are now integrated in `ModalMinimality` and included in the current audit and totals |
| `lake env lean /tmp/kempf-ness-jordan-profile-probe.lean` | Passed independently: nine declarations, minimal Jordan realization with exact transfer 1/X^2, absence of a diagonal realization anywhere in its entire transfer fiber, and a balanced minimal representative in that fiber. Two printed axiom sets are permitted. The introduced diagonal-zero function rewrite was fixed and tactic-focus warnings removed. These results are now integrated in `ProfileScope` and included in the current audit and totals |
| `pdftotext -f 4 -l 6 kempf-ness-linear-systems-notes-v6.pdf -` (repository root) | Read the source section-3 simple-eigenvalue restriction and Theorem 3.6's unqualified every-point wording; recorded the unresolved scope discrepancy without changing the source or claim hypothesis |
| `git diff --check` (repository root, after actual-fiber integration) | Passed |
| `lake env lean /tmp/kempf-ness-profile-quotient-probe.lean` (checked-v2) | Passed: open positive-Gram and nonzero-scaling domains, free residual action, exact orbit equivalence, quotient/product homeomorphisms and actual manifold model dimensions. Introduced type-inference errors and the product-chart model convention were fixed. The final dimension theorem has a permitted axiom set |
| `lake build KempfNess.ProfileGauge KempfNess.PositiveGram KempfNess.ProfileQuotient KempfNess.ProfilePhaseAudit` | Passed all four modules. The phase module retains only unused-simp/focus warnings |
| `lake build KempfNess.ProfileManifold` | Passed: actual open-subset and quotient manifold structures and parameter dimensions |
| `lake env lean /tmp/kempf-ness-profile-smooth-probe.lean` | Passed: 19 declarations and five permitted printed axiom sets. Explicit continuous-linear coordinate evaluations fixed the introduced fun_prop failure. Smooth product coordinates, smooth quotient projection and identification, native tangent dimensions and actual energy descent are checked |
| `lake build KempfNess.ProfileSmooth` | Passed |
| `python3 /tmp/kempf-ness-profile-quotient-integrate.py` | Registered six modules and N.profile.quotient; retained both revised records' source statements and histories and the unresolved spectral/fiber and Jacobian-rank obligations |
| `python3 /tmp/kempf-ness-profile-quotient-preflight.py` | Passed: 208 direct imports, 2,443 declarations, acyclic 199-record graph, all 98 new declarations mapped, all 202 prior modules and 216 research fingerprints unchanged |
| `python3 scripts/verify.py` (residual-profile baseline) | Passed: integrated 208-module default build, version, nine dependency revisions and all 2,443 permitted declaration axiom sets |
| `python3 /tmp/kempf-ness-profile-quotient-finalcheck.py` | Passed: all preflight checks, twelve successful commands, nine exact pinned revisions and equality of all 212 frozen/reported/current input hashes |
| `lake env lean /tmp/kempf-ness-profile-fiber-probe.lean` (checked-v3) | Passed independently: 36 declarations, actual transfer-fiber/gauge homeomorphism, exact unitary-orbit/Gram equivalence, open Gram quotient map, full fiber/unitary-quotient homeomorphism, and source-profile realization/energy/coverage bridges. Three printed axiom sets are permitted. The introduced Ring.inverse function rewrite and implicit-dimension elaboration errors were fixed. This stage did not establish the smooth identification; the following increment does. These declarations were excluded from the 208-module baseline and are now integrated in the actual-fiber increment |
| `lake env lean /tmp/kempf-ness-profile-fiber-smooth-probe.lean` (checked-v2) | Passed independently: 67 declarations including the preceding 36, genuine fiber and quotient manifold structures with inherited topologies, both smooth identification maps, smooth ambient inclusion with injective native derivative, and the actual quotient projection derivative, surjectivity and kernel dimension. Three printed axiom sets are permitted. Introduced tangent-type instance and rank-nullity rewrites were fixed. Archived source SHA-256: ed68e7de0c0e4feeee365ff87a08e7084b74ef2a6c885a8ff34f29268e6f8139. These declarations were excluded from the 208-module baseline and are now integrated in the actual-fiber increment |
| `lake env lean /tmp/kempf-ness-master-combined-probe.lean` | Passed: 69 declarations and five inspected permitted axiom sets. Introduced draft errors in finite sums, coercions, declaration order and derivative composition were fixed. Explicit finite-sum smoothness replaced a fun_prop recursion failure; explicit realization and port-Gram types fixed an elaboration timeout without increased limits |
| `lake build KempfNess.MasterStress KempfNess.ProfileEnergy KempfNess.TorusCalculus KempfNess.ProfileStationarity` | Passed all four extracted modules: 58 theorems and 11 definitions |
| `python3 /tmp/kempf-ness-master-integrate.py` | Registered all four modules and the isolated exact-energy claim; retained unresolved quotient/count obligations and all source history |
| `python3 /tmp/kempf-ness-master-preflight.py` | Passed: 202 direct imports, 2,345 declarations, acyclic 198-record graph, all 69 new declarations mapped, six revised histories retained, all 198 prior modules and 216 research fingerprints unchanged |
| `python3 scripts/verify.py` (native-profile baseline) | Passed: version, nine dependency revisions, integrated 202-module default build and all 2,345 permitted declaration axiom sets |
| `python3 /tmp/kempf-ness-master-finalcheck.py` | Passed: all preflight checks, twelve successful commands, nine exact pinned revisions and equality of all 206 frozen/reported/current input hashes |
| `lake env lean /tmp/kempf-ness-positive-gram-open-probe.lean` | Passed: actual Gram-map derivative is surjective at invertible matrices; the positive Gram domain is open. The introduced determinant-continuity type-inference error was fixed with an explicit matrix type. Printed axiom set is permitted |
| `lake env lean /tmp/kempf-ness-profile-quotient-probe.lean` (checked-v1) | Passed independently: free residual torus action, exact orbit/effective-Gram equivalence, global product homeomorphism and residual quotient homeomorphism. Three printed axiom sets are permitted. These proofs are now extracted into the residual-profile modules |
| `lake env lean /tmp/kempf-ness-profile-gauge-probe.lean` | Passed independently while all 206 audit inputs remained frozen: 19 declarations and four permitted inspected axiom sets. Residual diagonal gauge action, minimality/transfer preservation and energy invariance are checked. A normalized minimal phase curve satisfies dagger and constant energy but has master-entry derivative -4i. This does not establish the full Jacobian rank or stationary nullity. Initial new extensionality, scalar inverse and complex-cast errors were fixed; only unused-simp/focus warnings remain. These declarations are now integrated in ProfileGauge and ProfilePhaseAudit and included in the current audit and totals |
| `lake build KempfNess.ConformalBalance KempfNess.ConformalEnergy KempfNess.MasterGram KempfNess.MasterCounterexample` | First three modules passed; the new bundled counterexample initially failed only on the unavailable lemma name Matrix.posDef_one |
| `lake build KempfNess.MasterCounterexample` | Passed after using Matrix.PosDef.one; all four modules and the six new source-bridge/bundled-witness theorems compile |
| `python3 /tmp/kempf-ness-conformal-integrate.py` | Registered four modules, 45 declarations and two isolated source claims; preserved all original source statements, evidence and histories |
| `python3 /tmp/kempf-ness-conformal-preflight.py` | Passed: 198 direct imports, 2,276 declarations, acyclic 197-record graph, all 45 new declarations mapped, 194 prior modules and 216 research fingerprints unchanged |
| `python3 scripts/verify.py` (conformal/master baseline) | Passed: version, nine dependency revisions, integrated 198-module default build and all 2,276 permitted declaration axiom sets |
| `python3 /tmp/kempf-ness-conformal-finalcheck.py` | Passed: all preflight checks, twelve successful commands, nine exact pinned revisions, and equality of all 202 frozen/reported/current input hashes |
| `git diff --check` (repository root, after conformal integration) | Passed |
| `python3 scripts/verify.py` (shear baseline) | Passed: version, nine dependency revisions, integrated default build and all 2,231 declaration axiom sets |
| `lake build` (shear baseline) | Passed for all 194 default-imported modules within that verification run |
| `lake env lean Audit.lean` (shear baseline) | Passed: all 2,231 axiom sets contain only permitted foundational axioms |
| `python3 /tmp/kempf-ness-shear-finalcheck.py` | Passed: 2,231 permitted axiom sets, twelve successful commands, nine exact pinned revisions and equality of all 198 frozen/reported/current input hashes |
| `lake env lean /tmp/kempf-ness-shear-general-probe.lean` | Passed: 48 theorems, 12 definitions and fifteen permitted axiom sets. Exact all-port Gram energy, corrected remainder for fixed and varying data, unique quadratic optimum, native stress derivative and linearization, source column normalization and Hermitian trace-pairing bridge. Initial new failures in scalar type inference, derivative API usage, composition reduction and redundant tactics were fixed |
| `lake build KempfNess.ShearGram KempfNess.ShearQuadratic KempfNess.ShearStress KempfNess.ShearCounterexample` | Passed all four extracted modules: 80 theorems and 20 definitions |
| `python3 /tmp/kempf-ness-shear-preflight.py` | Passed: 194 direct imports, 2,231 declarations, acyclic 195-record graph, all 100 new declarations mapped, all source statements/evidence/hypotheses and prior history preserved, all 190 prior proof modules and 216 research hashes/sizes unchanged |
| Shear frozen-input preflight | Passed: 198 proof/inventory/root/audit/verifier hashes recorded before the full run |
| `python3 scripts/verify.py` (preceding baseline) | Passed for 190 modules, 2,131 declarations and 195 claims |
| `lake build` (preceding baseline) | Passed for all 190 default-imported modules |
| `lake env lean Audit.lean` (preceding baseline) | Passed: all 2,131 axiom sets contain only permitted foundational axioms |
| `lake env lean /tmp/kempf-ness-quartic-radical-probe.lean` | Passed: complete quartic candidates, admissible-root selection, logarithmic reconstruction, exact positive Gram reconstruction and radical membership over the explicit pole/residue/conjugate field. Nine printed axiom sets are permitted. Initial new drafts needed matrix-let reduction, the complex positivity scope and conjugation/cast normalization; these were fixed before extraction |
| `lake build KempfNess.QuarticRadicals` | Passed: explicit Cardano/Ferrari construction, completeness of four candidates and radical-extension membership |
| `lake build KempfNess.OrderTwoRadicalGram` | Passed for both source selection and Gram reconstruction modules, including positivity and the base-field bridge |
| `lake build KempfNess.OrderTwoLimits` | Passed: all seventeen separation-limit and common-phase theorems after extraction into the source namespace |
| `python3 /tmp/kempf-ness-radical-preflight.py` | Passed: 190 direct imports, 2,131 declarations, acyclic 195-record graph, all 86 new declarations mapped, all original statements/evidence/hypotheses retained, all three updated histories preserved, all 186 prior modules and 216 research hashes/sizes unchanged |
| Radical/limit frozen-input preflight | Passed: 194 proof/inventory/root/audit/verifier hashes recorded before the full run |
| `python3 /tmp/kempf-ness-radical-finalcheck.py` | Passed: 2,131 permitted axiom sets, twelve successful commands, nine exact pinned revisions, all 194 frozen/reported/current-at-completion input hashes equal |
| `lake env lean /tmp/kempf-ness-shear-expansion-probe.lean` | Passed independently with the preceding 194 audit inputs fixed: actual minimal two-state family, positive Gram matrix and gauge-energy bridge, conformal balanced baseline, exact source port entries/Omega, normalized error -8 for the displayed quadratic, and zero for the conjugated correction on this curve. Nine printed axiom sets are permitted. New draft failures in extensionality, finite vector products, casts and a real-part lemma name were fixed. Now integrated as ShearCounterexample |
| `lake env lean /tmp/kempf-ness-order-two-gram-probe.lean` | Passed: original Gram/moment/energy bridge, minimal canonical realization and exact transfer, global minimum and unique Gram, source phase/magnitude, finite-beta expression, and continuous root/minimum-energy function across h=0/Q=0. All seven printed axiom sets are permitted. Initial new proof failures involved matrix-unit coercions, trace order, finite matrix/vector reductions, complex casts, matrix-inverse parentheses, scalar polynomial certificates and the continuity API; these were corrected without changing prior proofs |
| `lake build KempfNess.OrderTwoBoundary KempfNess.OrderTwoContinuity` | Passed for all nine extracted modules. The initial extraction build failed because an unused matrix-norm scope was unavailable in OrderTwoGram's smaller import set; removing that scope fixed the new module |
| `python3 /tmp/kempf-ness-ordertwo-preflight.py` | Passed: 186 direct imports, 2,045 declarations, acyclic 195-record graph, all 81 new declarations mapped, all 195 original statements/evidence/hypotheses retained, both changed records preserve history, all 177 prior proof modules and 216 research hashes/sizes unchanged |
| Order-two frozen-input preflight | Passed: 190 proof/inventory/root/audit/verifier hashes recorded before the full audit |
| `python3 /tmp/kempf-ness-ordertwo-finalcheck.py` | Passed: 2,045 permitted axiom sets, twelve successful commands, nine exact pinned revisions, and equality of all 190 frozen/reported/current-at-completion input hashes |
| `lake env lean /tmp/kempf-ness-order-two-limits-probe.lean` | Passed independently with the preceding 190 audit inputs fixed. All seventeen theorems compile and four printed axiom sets are permitted. Large separation gives tau→0 and excess minimum energy→2P; small separation through distinct poles gives excess→2\|r1+r2\|, including opposite residues; common phase gives tau=0 and the conformal value. Initial new proof errors were an untyped intermediate limit and premature conjugation simplification of the phase hypothesis; both were fixed. It is now integrated as OrderTwoLimits |
| `/opt/miniconda3/bin/python /tmp/kempf-ness-siso-step-discovery.py` | Passed exact SymPy 1.14.0 arithmetic assertions; discovery evidence only, subsequently checked by Lean below |
| `lake env lean /tmp/kempf-ness-siso-step-probe.lean` | Passed, including the full fitting loss, decreasing step, balanced gauge, actual gradients and quotient directions, exact dense-source half-gradient bridge and explicit SISO refutation. All five printed axiom sets are permitted. Initial new drafts hit the default computation limit; finite Krylov tables split the calculation. Power/transpose-table elaboration, one indentation error and singleton loss sums were corrected; no previous module changed |
| `lake build KempfNess.SISONaturalGradient` | Passed for all five modules, including the explicit arbitrary-horizon routine-level proposition. The witness has N=2,K=4; the source benchmark harness uses K=4N and is not claimed to be reproduced |
| `python3 /tmp/kempf-ness-siso-preflight.py` | Passed: 177 direct imports, 1,964 declarations, acyclic 195-record graph, all 90 new declarations mapped, all 172 prior proof modules and 194 original source statements/evidence/hypotheses retained; both revised records preserve history |
| SISO frozen-input preflight | Passed: 181 proof/inventory/root/audit/verifier hashes recorded; all 216 research hashes and sizes unchanged |
| `python3 /tmp/kempf-ness-siso-finalcheck.py` | Passed: all preflight checks, 1,964 permitted axiom sets, twelve successful commands, nine exact pinned revisions and equality of all 181 frozen/reported/current input hashes |
| `lake build KempfNess.UnrestrictedNaturalGradient KempfNess.GaussNewtonOperator` | Passed for the four MIMO witness/fitting/refutation modules and two packing/normal-operator modules |
| `lake env lean /tmp/kempf-ness-cg-recurrence-probe.lean` | Passed. Initial new draft errors were real-scalar simplification happening before the complex pairing rewrite, and an uncollapsed false conditional in the loop proof. Both were corrected; the accepted predecessor modules were unchanged |
| `lake build KempfNess.ConjugateGradientQuadratic` | Passed: exact recurrence, safe divisions, returned residual, cap and stopping condition; actual line minimization and quadratic decrease |
| `lake build KempfNess.GaussNewtonCG` | Passed: capped-run quadratic decrease, source linearized model and unique minimizer, actual source threshold and right-hand side, parameter addition, damping positivity and the zero-gradient denominator boundary |
| `python3 /tmp/kempf-ness-training-preflight.py` | Passed: 172 direct imports, 1,874 declarations, acyclic 194-record graph, all 166 new declarations mapped. All 162 prior proof modules and all 193 original statements/evidence/hypotheses retained; both changed records preserve history |
| Training increment frozen-input preflight | Passed: 176 proof/inventory/root/audit/verifier hashes recorded; all 216 research hashes and sizes unchanged |
| `python3 /tmp/kempf-ness-training-finalcheck.py` | Passed: all preflight checks, 1,874 permitted axiom sets, twelve successful commands, nine exact pinned revisions, and equality of all 176 frozen/reported/current input hashes |
| `lake build KempfNess.BandedSourceGradient KempfNess.LocalQuotientStep` | Passed: witness, finite quotient fitting loss, packed source-gradient bridge and smooth fixed-base local quotient step |
| `lake build KempfNess.BandedNaturalGradient` | Passed: explicit universal banded claim and its refutation, plus the eventual minimal Euler-step/quotient-step identity |
| `python3 /tmp/kempf-ness-banded-preflight.py` | Passed: 162 direct default imports, 1,708 declarations, acyclic 193-record graph and all 76 new declarations mapped. All 157 prior proof modules and all 191 original source statements/evidence/hypotheses are unchanged; two resolved subclaims are added and parent history retained |
| Banded increment frozen-input preflight | Passed: 166 proof/inventory/root/audit/verifier input hashes recorded before the full run; all 216 research hashes and sizes unchanged |
| `python3 /tmp/kempf-ness-banded-finalcheck.py` | Passed: all preflight checks, all 1,708 permitted axiom sets, twelve successful commands, nine pinned dependency revisions, and equality of all 166 frozen/reported/current input hashes |
| `lake env lean /tmp/kempf-ness-unbalanced-step-probe.lean` | Passed independently with the accepted audit inputs fixed. A two-state MIMO finite Markov fitting loss has a balanced start and a positive loss-decreasing Euler step whose next actual quotient direction is not any real multiple of the balanced quotient-metric gradient. The explicit universal finite-step claim is refuted; its printed axiom set is only propext, Classical.choice and Quot.sound. Initial new draft errors were an ambiguous gauge name, missing conjugation/vector expansions and one redundant tactic; all were corrected. At that stage this scratch result was excluded from accepted totals; the four current MIMO modules integrate it above |
| `lake env lean /tmp/kempf-ness-gn-normal-probe.lean` | Passed independently: the exact flat-array source normal operator is complex linear and self-adjoint, with strictly positive real quadratic form for positive damping and every nonzero direction; every right-hand side has a unique solution. All three printed axiom sets are permitted. Initial new draft errors were a reserved lambda binder and premature norm-square expansion; both were corrected. At that stage this scratch proof included the previous packing proof and was excluded from accepted totals. The current six Gauss–Newton/CG modules integrate and extend it; operation costs remain unresolved |
| `lake build KempfNess.CMCalculus KempfNess.CMAdjoint` | Passed: actual CM parameter derivatives and complex row/column adjoint identities |
| `lake build KempfNess.CMSource` | Passed: zero-diagonal inverse gaps, source/native builder equality and actual source derivative. Two unused simplification arguments were removed before the dependent build |
| `lake build KempfNess.CMRealGradient` | Initial new proof failed because the multiline finite sum did not scope its entire body. Explicit binder and parentheses fixed the source; the following dependent build passed |
| `lake build KempfNess.CMSourceGradient` | Passed: all four real source blocks give the actual derivative of the composed finite fitting loss |
| `lake build KempfNess.CMPacking` | Passed: flat array block indices, both packing inverse identities, dot-product preservation and the actual flat-array loss derivative |
| `python3 /tmp/kempf-ness-cm-preflight.py` | Passed: 157 direct default imports, 1,632 declarations, acyclic 191-record graph, all references and all 76 new declarations mapped. All 151 preceding proof modules, original source statements/evidence/hypotheses and research provenance are preserved; the CM dependency refinement is recorded with history |
| CM increment frozen-input preflight | Passed: 161 proof/inventory/root/audit/verifier hashes recorded before the full run; all 216 research hashes and sizes unchanged |
| `python3 /tmp/kempf-ness-cm-finalcheck.py` | Passed: all preflight checks, all 1,632 permitted axiom sets, twelve successful commands, nine exact pinned dependency revisions, and equality of all 161 frozen/reported/current input hashes |
| `lake env lean /tmp/kempf-ness-band-source-probe.lean` | Passed independently while CM inputs were fixed. The balanced minimal three-state witness now uses the actual finite Markov fitting loss for every K greater than one, including K=6, and the actual packed source costate half-gradient. Its quotient direction differs from every real rescaling of the quotient-metric gradient, and its moment derivative has entry -i/4. New proof attempts needed finite-index normalization, two scalar ring identities and explicit vector-matrix expansion. This scratch proof is excluded from the 157-module/1,632-declaration audit; default-target and claim integration remain |
| `lake env lean /tmp/kempf-ness-local-retraction-probe.lean` | Passed after new proofs needed explicit ambient model arguments for the inclusion derivative, pointwise continuous-linear-map equality and the continuity-to-limit API. It constructs a smooth local step map at each fixed minimal representative, with value equal to the quotient base and identity derivative at zero. At a balanced representative it identifies the projected unrestricted Euler step with that map on its open domain; sufficiently small step sizes lie in that domain |
| `lake env lean /tmp/kempf-ness-local-retraction-axiom-probe.lean` | Passed after removal of two unused simplification arguments. All four printed axiom sets for smoothness, identity derivative, gradient-step identification and the small-step domain contain only propext, Classical.choice and Quot.sound. This independent scratch work is excluded from the accepted module/claim totals; it does not establish a globally defined retraction family or equivalence of complete unbalanced training trajectories |
| Read-only inspection of `../scripts/scale_gn.py` | Confirmed the flat block endpoints, real CG dot products, positive damping update, and that termination is checked after a division. Its VJP wrapper calls forward and then loss_grad, which itself calls forward; future operation counts must include these source calls. That read-only inspection did not itself add a CG correctness or cost proof. The current recurrence proofs are listed above; operation costs remain unresolved |
| `lake env lean /tmp/kempf-ness-gn-packing-probe.lean` | Passed: the five source parameter blocks are bijective with a flat complex array of length 5N-2 for every positive state size N, their offsets match the source slice endpoints, and packing preserves the complex pairing used by JVP/VJP and CG. Initial new offset proofs needed direct finite-index reduction before natural-number arithmetic. This scratch proof is excluded from accepted totals; the source normal-operator and CG recurrence proofs remain |
| `lake build KempfNess.DenseGradientImplementation` | The inherited draft failed on list-index multiplication simplification. After that fix, new finite-sum elaboration, commutative reassociation and scalar-matrix typing needed repair. The corrected dense stored-array, sliced-convolution, finite-loop and real-gradient proofs passed |
| `lake build KempfNess.TransposeGradients` | Initial new proofs needed a nonrecursive linear-map extensionality step, the pinned chain-rule API and direct native transpose reduction. The corrected gradient-uniqueness, equivariance, finite-step and SISO-loss invariance proofs passed |
| `lake build KempfNess.DenseGradientImplementation KempfNess.TransposeGradients` | Passed for the dense implementation and transpose-gradient infrastructure |
| `lake build KempfNess.SymmetricGradient` | Initial new proofs needed function extensionality for the convolution loop and the pinned complex-numeral simplifier. The corrected forward-only arrays, symmetrization, ordinary parameter derivative and source update proofs passed; a tactic-focus warning was removed before the dependent build |
| `lake build KempfNess.SmoothGradientFlow` | Initial new proof needed an explicit `NNReal` type for the derived Lipschitz constant. The corrected compact-interval ODE uniqueness, constructed smooth gradient and convex-interval symmetry-flow proofs passed in the dependent build |
| `lake build KempfNess.SymmetricTraining` | Passed for all seven new modules, including both parameter-metric derivative identities, arbitrary discrete iterations, and actual smooth gradient-flow symmetry |
| `python3 /tmp/kempf-ness-dense-preflight.py` | Passed: 151 direct default imports, 1,556 declarations, 191 records, acyclic dependencies, all references and all 95 new declarations mapped. All 191 original statements/evidence/dependency lists and all 144 previous proof modules are preserved |
| Dense increment frozen-input preflight | Passed: 155 proof/inventory/root/audit/verifier hashes recorded before the full run; all 216 research hashes and sizes, revision history and notebook provenance unchanged |
| `python3 /tmp/kempf-ness-dense-finalcheck.py` | Passed: all preflight checks, all 1,556 permitted axiom sets, 12 successful commands, nine exact pinned dependency revisions, and equality of all 155 frozen/reported/current input hashes |
| `lake env lean /tmp/kempf-ness-cm-derivative-probe.lean` | Passed independently during the preceding full audit, after correcting new curve-derivative elaboration, entry parentheses and pinned local-smoothness APIs. It proves the rational derivative, native CM curve derivative, fitting-loss chain rule and actual full parameter derivative at distinct coordinates. It was excluded from the 151-module/1,556-declaration milestone; the current six-module increment integrates it and completes the real source blocks and array bridge |
| `lake env lean /tmp/kempf-ness-cm-adjoint-probe.lean` | Passed independently during the preceding audit. It checks row/column contraction, the wedge numerator adjoint and the combined complex state/port formula. New attempts needed explicit sum scope and a proved right-scalar pairing identity; splitting the algebra removed a default-heartbeat timeout without increasing limits. It was excluded from that milestone and is now integrated with the source inverse-gap mask, real blocks and parameter/source bridge |
| `lake build KempfNess.MarkovReverse` and `lake build KempfNess.MarkovReverse KempfNess.BandProjection` | The earlier draft failed on a missing Frobenius-addition import and a finite index shift. The corrected reverse-pass proof passed. The new band projection then needed explicit continuous-linear-map application, zero conjugation and composition reduction; its corrected build passed |
| `lake build KempfNess.PackedTridiagonal KempfNess.MarkovAlgorithms` | Initial new proofs needed endpoint equality orientation, the pinned diagonal-conjugation API, explicit function normalization, and a finite-loop index equality. Both modules passed in the subsequent dependent build |
| `lake build KempfNess.PackedTridiagonal KempfNess.BandReverse` | The packed matrix operations and generic finite loops passed. The new band-accumulation proof needed explicit native coordinates and separate positive/negative conditional branches; corrected in the following build |
| `lake build KempfNess.PackedMarkov KempfNess.BandReverse` | Passed: packed forward and tangent recurrences, stored outputs, and the projected reverse-pass derivative |
| `lake build KempfNess.PackedAdjoint` | Initial new proofs needed a nested conditional identity, explicit finite-one scalar reduction, and band-index arithmetic. The corrected packed costate, extraction and complex pairing identities passed in the dependent build |
| `lake build KempfNess.PackedCalculus` | Passed for all nine new modules. Initial new parameter-space proofs needed an explicit diagonal-addition equality and real scalar-restriction composition; no proof placeholders or increased elaboration limits were introduced |
| `python3 /tmp/kempf-ness-markov-preflight.py` | Passed: 144 default-imported modules, 1,461 declarations, an acyclic 191-record graph, all references, and all 116 new declarations mapped. All 190 original source statements/evidence records and all 135 preceding proof modules are preserved |
| `python3 /tmp/kempf-ness-markov-finalcheck.py` | Passed: all preflight checks, all 1,461 permitted axiom sets, 12 successful commands, nine pinned dependency revisions, and equality of all 148 frozen/reported/current input hashes |
| Historical preconditioner preflight rerun during initial draft inspection | Failed because the three draft modules were not yet default-imported. This was an integration gap in the new work, not a failure of the previously audited proofs; their 135 file hashes still matched. The current Markov preflight checks the integrated tree and passes |
| Preceding Markov source and frozen-input check | All 216 research-file hashes and sizes, source revision history and notebook provenance matched the preceding inventory. All 148 frozen proof/inventory/root/audit/verifier hashes equaled that report and its checked files |
| `lake env lean /tmp/kempf-ness-dense-adjoint-probe.lean` | Passed independently during the preceding frozen audit. Its general convolution and backward-recurrence proofs were excluded from the 144-module/1,461-declaration totals. They are now integrated in `DenseMarkov.lean`, with the finite source-array/slice bridges in the two dependent modules |
| `lake env lean /tmp/kempf-ness-quotient-fit-probe.lean` | Passed independently: the finite sum of quotient squared-Markov losses is smooth and pulls back to the actual finite ambient fitting loss in all state/port dimensions and horizons. The needed finite-sum API is in the pinned manifold algebra module. This scratch file is excluded from the accepted totals and prepares the remaining band-restricted quotient-gradient audit |
| `lake build KempfNess.SquaredMarkovLoss KempfNess.AmbientLossGradient` | AmbientLossGradient passed immediately. New squared-error proofs initially needed an explicit complex norm-square scalar field, a typed Frechet derivative, and the actual real/complex pairing identity; the corrected dependency passed |
| `lake build KempfNess.FixedPreconditioner` | Initial new proofs needed finite-one index normalization, the explicit ambient pairing equality and a qualified gauge name. The corrected operator, including bijectivity, passed |
| `lake build KempfNess.PreconditionerCounterexample` | Passed for all four new modules. New quotient-direction and update proofs needed beta reduction and a final ring identity. One unnecessary tactic-focus warning was then removed before the full run |
| `python3 /tmp/kempf-ness-preconditioner-preflight.py` | Passed: 135 default-imported modules, 1,345 declarations, 190 records, acyclic graph, all references and 58 new declarations mapped; 189 earlier source statements/evidence records and 131 earlier proof modules retained |
| `python3 /tmp/kempf-ness-preconditioner-finalcheck.py` | Passed: all preflight checks, 135 modules, 1,089 theorems, 256 other declarations, 1,345 permitted axiom sets, 12 successful commands, nine pinned dependency revisions, and all 139 frozen/current/report hashes match |
| Initial preconditioner provenance preflight | Detected an existing README fingerprint mismatch. Exact comparison with `665effb:README.md` proves the only edit is the audit-log layout row in commit `17fcbdc`; no mathematical content or line count changed. Both source hashes and sizes are retained in `source_revision_history` |
| First new `python3 scripts/verify.py` run | Intentionally interrupted with exit 130 during the integrated build, after version and dependency checks passed, to synchronize the reviewed README byte-count metadata before freezing inputs. This was not a proof failure or a quiet-process restart |
| Source-size and hash preflight after the metadata correction | Passed for all 216 current research files: 215 hashes unchanged, the reviewed README hash and size updated, notebook provenance unchanged |
| `lake build KempfNess.RealMarkovLoss` | Initial new projection composition needed explicit real continuous-linear-map types; the corrected module passed in the dependent build |
| `lake build KempfNess.RealMarkovLoss KempfNess.EulerMoment` | Passed; an unused simplification argument was removed from the Euler coordinate identity |
| `lake build KempfNess.EulerCounterexample KempfNess.GradientVerticalCorrection` | Passed for all four new modules. Initial new example proofs needed explicit vector-matrix multiplication reduction, a qualified transpose name and two final ring identities; no increased elaboration limits remain |
| Python Euler inventory/source/dependency preflight | Passed: 131 modules, 1,287 declarations, all imports and references, acyclic 189-record graph; all 188 earlier source statements and evidence levels preserved, all 127 earlier proof modules and 216 research-source hashes unchanged |
| Read-only inspection of `../scripts/scale_banded.py` and exact Gaussian-rational band-mask discovery check | The script stores and updates only three state-matrix diagonals and documents the Wirtinger-gradient convention. At that stage the candidate's derivative and projection claims were not accepted. The generic band and packed-gradient proofs are now checked above; the separate concrete quotient-direction witness still awaits integration |
| `lake env lean /tmp/kempf-ness-band-gradient-probe.lean` | Passed after fixing noncomputable complex rational definitions, finite-three vector reduction, scalar algebra and beta reduction. This independent scratch file is excluded from all 135-module and 1,345-declaration totals; packed-band implementation and inventory integration remain |
| `lake env lean /tmp/kempf-ness-fixed-preconditioner-probe.lean` | Passed after replacing two unavailable numeric real/imaginary lemma names with checked normalization. This historical scratch helper is excluded from default-target counts; the current four-module increment supplies its realization/quotient connection |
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
| SHA-256 comparison against baseline and final `reports/verification.json` | Passed for the preceding Euler increment; all 135 preceding report input hashes matched before this increment, and all 131 earlier proof modules remain unchanged. All 139 frozen and final report input hashes match the checked files |
| Whitespace and final-newline checks | Passed for all four new preconditioner modules and all updated documentation; earlier module checks are retained in the build history |
| `git diff --check` | Passed after the current proof and documentation updates. The formalization was committed externally in `17fcbdc`; no commit was made by this increment |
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

Independent two-state determinant audit history (now integrated above):
`python3 /tmp/kempf-ness-entropy-two-audit.py` passed all 158 axiom checks, including
46 new declarations (36 theorems and 10 definitions). The native o(2) and u(2)
determinants, signed balancing parameter, source root, boundary formulas,
and existence with the exact source transfer are checked. All 339 current
proof/control inputs, 332 preceding accepted modules and pinned build
configuration were unchanged. Archive:
`/tmp/kempf-ness-entropy-two-checked-v1.lean`, SHA256
`cfd5228bab36c3a1acb16b228528d00ab3a0ec464cef2c878b23213212f08502`.
The preceding temporary drafts failed on simplification limits, matrix
notation expansion, real/complex scalar coercions and dependent determinant
conjugation. Those failures were confined to new drafts and were resolved
before the successful audit; accepted proof inputs were unchanged.
`python3 /tmp/kempf-ness-entropy-two-full-audit.py` subsequently passed all
161 axiom checks, including all 49 two-state declarations (38 theorems and
11 definitions). The full native determinant now covers every minimal
balanced source realization, via actual unitary covariance and balanced-fiber
uniqueness. Its archive is `/tmp/kempf-ness-entropy-two-full-checked-v1.lean`,
SHA256 `996c97bb9ba0bc38a9e300e2cefb337fcc4cd5cd16d48fe222421b033b50120e`.
All 339 current proof/control hashes and the pinned build configuration matched.
The orbit-volume interpretation is still unresolved. These 49 declarations
are now extracted, registered and counted once in the current entropy increment.

## Current order-two radical and limit increment

Four modules add 67 theorems and 19 definitions. The generic quartic module
constructs square/cube roots and checks Cardano, Ferrari and the quartic shift
by algebraic identities. Vanishing depressed cubic coefficients and
biquadratics have explicit branches. The four-candidate list is complete,
allowing repeated roots. Membership in mathlib's `solvableByRad` is proved over
any field containing the coefficients.

For the source parameters D>0 and P,Q>=0, the quartic has exactly one real
candidate at least one. An exact classical find operation selects it and is
proved to return exp(tau); its real logarithm returns tau. The selector is
noncomputable and is not a certified floating-point algorithm. The radical
assertion is about the exponential and the Gram entries, not tau itself.

Rational reconstruction from that candidate equals the already checked source
Gram matrix and is positive definite on the source domain. The parameter field
is explicit: the subfield of C generated by the poles, residues and their
conjugates. Squared identities prove that the residue norms and Q belong to its
radical extension; each reconstructed matrix entry then does too. This avoids
assuming that an argument/sine expression is algebraic.

The separation-limit proof uses root <= Q/D and state energy <= Q sinh(t).
For collision, a Cauchy-Schwarz floor and fixed trial points squeeze the energy;
opposite residues use exponential approximation with no finite beta. Final
statements use the actual pole-separation norm and the attained minimum-energy
function, subtracting the moving pole-norm sum. Eventual distinctness preserves
the collision domain. Common phase gives zero root and the conformal value.

`R.n2.quartic` and `R.n2.limits` advance to proved. All 195 original statements,
evidence levels and hypotheses remain unchanged; all revised records retain
their old statuses, obligations, dependencies and references in proof history.
The energy record's old pending-limits text is updated with its history retained.
At that milestone the inventory had 110 unresolved asserted obligations and ten
source-open conjectures. The shear increment below resolves Theorem 6.2 with
a checked correction; hyperbolic geometry remains unresolved.

The source radical probe passed with nine permitted axiom sets; its SHA256 is
`4294251e91b6ff0756a6f7071d0690644ff325d38e673f01161051bccbc281be`.
The generic module SHA256 at extraction is
`3618197566deb47853ce6a4c9c3d04750f7b716b04b0f9241a904a28c14b7567`.
The limit probe hash is retained below. All four extracted modules passed their
dependent builds, integrated default build and full axiom audit passed. All 194
inputs frozen in `/tmp/kempf-ness-radical-audit-inputs.json` match the reported
and current-at-completion hashes; all twelve commands and all nine pinned
dependency revision checks succeeded. The completed 190-module baseline is
preserved in `/tmp/kempf-ness-verification-before-shear-audit.json` and
`/tmp/kempf-ness-claims-before-shear-audit.json`.
The preceding verified 186-module report and 195-record inventory are preserved
in `/tmp/kempf-ness-verification-before-radical-audit.json` and
`/tmp/kempf-ness-claims-before-radical-audit.json`. All 186 preceding proof modules,
216 research hashes/sizes and provenance are unchanged. No dependencies were
installed or downloaded.

## Quadratic-shear correction and native linearization

The displayed energy expression in reference Theorem 6.2 has a conjugation
error under the p6 convention Gamma_12=g. Pages 6 and 11 were rendered with
`pdftoppm -f 6 -l 6 -scale-to 1800 -png -singlefile` and the corresponding
page-11 command, then visually inspected; the missing bar is not a text-extraction
artifact. The input was `kempf-ness-linear-systems-notes-v6.pdf`, with output
prefixes `/tmp/kempf-ness-shear-page6` and `/tmp/kempf-ness-shear-page11`.

The probe uses poles 0,1, unit input components and residues 1,r(t), where
`r(t)=(1-t^2+2it)/(1+t^2)`, with normalized shear g=it. It proves minimality,
unit residue norm, positive definiteness for t^2<1, actual gauge energy, the
source port Gram entries and Omega, and convergence to a conformal balanced
baseline. Its energy is `2+1/(1-t^2)+2/(1+t^2)`. The displayed source quadratic
has normalized error tending to -8; conjugating g produces normalized error
tending to zero and an exact fourth-order remainder on this curve. The counterexample
is now integrated as `ShearCounterexample`.

`lake env lean /tmp/kempf-ness-shear-expansion-probe.lean` passed: 32 theorems,
eight definitions and nine inspected axiom sets using only the permitted
foundational axioms. SHA256:
`8df7153243ee1c4d7374ccf58c0a42795fc4061e9da2bab84bf86cc6b4a0a2d3`.
The general proof is integrated as `ShearGram`, `ShearQuadratic` and
`ShearStress`. It derives the energy from actual gauge traces for arbitrary
finite port dimensions, gives the exact corrected remainder, and proves its
normalized limit even under simultaneous data/shear perturbations. A
completed-square identity proves the unique quadratic minimizer. The shear
stress is defined from native real directional derivatives of the energy,
then identified with the exact rational expression and differentiated at zero.
Source-normalized columns give Omega=D+sigma1+sigma2; a Hermitian trace-pairing
lemma identifies the derivative with the 12 stress entry. A conformal balanced
baseline has zero shear stress. The source's partial Gamma derivative holds
residue factors fixed; no joint optimization after eliminating T is asserted.

The general probe passed with fifteen permitted axiom sets; its SHA256 is
`c5e8a24b401d5067f51691abd4663f98c5cc0c876e975cdc8a6368596eecc53d`.
The four extracted modules contain 80 theorems and 20 definitions and passed
their dependent build. The inventory advances `N.stress.linear` to corrected,
preserving its original statement, evidence, hypotheses and previous dependencies.
The full profile-coordinate and full matrix-stress obligations remain independent
unresolved records. There are now 109 unresolved asserted obligations and ten
source-open conjectures. All 190 prior proof modules, all 216 research
fingerprints/sizes and all provenance are unchanged.

The full verification passed with 198 inputs frozen in
`/tmp/kempf-ness-shear-audit-inputs.json`; the reported and current-at-completion
hashes all agree. The completed 190-module baseline and
195-record inventory are preserved in the `before-shear-audit` files above.
The completed 194-module report and inventory are preserved in
`/tmp/kempf-ness-verification-before-conformal-audit.json` and
`/tmp/kempf-ness-claims-before-conformal-audit.json`.

## Independent conformal and master-equation follow-up

While the 198 shear-audit inputs remain fixed,
`lake env lean /tmp/kempf-ness-master-diagonal-probe.lean` passed a further
31 theorems and eight definitions. Eleven printed axiom sets contain only the
permitted foundational axioms. The passing source is preserved as
`/tmp/kempf-ness-master-conformal-checked-v3.lean`, SHA256
`59e200b3ca63c38b1aa3dd17c93882f289669d0e93557c69c677caeeb01bc7ee`.
The preceding 35-declaration version remains preserved as
`/tmp/kempf-ness-master-conformal-checked-v2.lean`.

It proves the normalized port-Gram criterion for arbitrary state and port
dimensions and the SISO equivalence with common phases of the actual scalar
residues. The modal matrices `C[:,i] B[i,:]` have a checked Frobenius norm
formula and sum to the actual rational transfer with the source denominators.
For a balanced diagonal realization, energy equals the sum of squared pole
norms plus twice those residue Frobenius norms. Minimality and the previously
checked fiber theorem give an attained least value over the entire rational
transfer fiber. The source uses simple-eigenvalue pole/residue coordinates
(p4); the algebraic modal identity itself does not require distinct eigenvalues.

The probe also proves the displayed two-state pole contribution and its
all-dimension vanishing for diagonal Gamma. The full master equation still
contains the port obstruction. A minimal two-state SISO witness with poles
0,1 and residues 1,-1, matched unit port magnitudes and Gamma=I gives the
nonzero master matrix `[[0,2],[2,0]]`. Thus the p6 assertion that the full
equation vanishes identically at diagonal Gamma is false.

The valid torus part of the same source sentence is checked separately: at
positive diagonal Gamma=diag(rho), positive common Gram diagonals sigma_i and
nonzero t_i, the corrected indexed dagger equation is equivalent to
`|t_i|^2=rho_i` for every mode. At Gamma=I this gives `|t_i|=1`.
This is a proved equivalence of the displayed equation; the general Wirtinger
derivative assertion remains a separate obligation. The next inventory update
must retain this valid subclaim when refuting automatic full-master vanishing.

Initial new drafts required reducing finite matrix/vector products, qualifying
an ambiguous pole-gap lemma, changing a redundant simplification, commuting
finite sums and distributing the diagonal indicator through the norm. These
were fixed; earlier project modules were unchanged. The probe is not yet
integrated or counted in the frozen full audit.

The p6 paragraph following the two-state identity also asserts eight real
equations in six real unknowns and an expected rank deficiency of two from the
residual phase gauge. This assertion was not separately captured by the existing
pole-identity record. A pending record is saved at
`/tmp/kempf-ness-master-conformal-pending-rank-claim.json` for the next inventory
revision. It requires a precise equation map and a distinction between row
redundancy and derivative-kernel dimension; it remains unresolved.

The extraction plan and checked source metadata are saved in
`/tmp/kempf-ness-master-conformal-next-plan.json`. No probe declarations are
included in the current accepted counts. The MIMO open problem also remains
open: the checked fixed-residue shear theorem does not establish the response
of a joint optimizer after varying T. An explicitly unverified derivation and
the required connecting proofs are recorded in
`/tmp/kempf-ness-mimo-shear-followup.md` for further investigation.

## Earlier order-two Gram and energy increment

Nine modules add 70 theorems and 11 definitions. The canonical realization's
two reachability determinants prove minimality, and the rational pencil proves
its exact partial-fraction transfer. The regular shear has the displayed
magnitude and phase. The Gram determinant and positive definiteness, actual
moment equation, balancing gauge, unique Gram matrix and global minimum are
checked for every distinct-pole/nonzero-residue datum.

The actual realization energy equals the regular scalar expression. On `h>0`,
`beta=arsinh(Q/h)` has the source hyperbolic identities and bounds the root.
Opposite residues and zero shear remain in the domain. A monotonicity argument
and the square-root expression for Q prove continuity of the selected root
and attained minimum energy across both exceptional residue cases. The final
theorem states the exact source rational transfer and a minimum over all
order-two realizations with that transfer. Radical construction, pole-separation
asymptotics and the geometric interpretation are not inferred.

`R.n2.gram` and `R.n2.energy` advance to proved, preserving all original source
statements, evidence and hypotheses. The Gram dependency refinement retains
the old list and explains why the proved minimal-fiber theorem suffices;
Hamiltonian moment-map and nonminimal closed-orbit obligations remain open.
At that milestone the inventory had 112 unresolved asserted obligations and ten
source-open conjectures needing precise propositions.

The full scratch proof passed with seven permitted axiom sets; its SHA256 is
`25d624fce29327ce5634067b0506c7d84bb38381fa6e9a6c891c5ab2bc7180d7`.
The extracted modules, integrated default build and full audit passed. All 190
inputs frozen in `/tmp/kempf-ness-ordertwo-audit-inputs.json` matched the reported
and current-at-completion hashes. All 2,045 axiom sets were permitted, all twelve
commands succeeded and all nine exact pinned revisions matched. The complete
preceding report and inventory are preserved in
`/tmp/kempf-ness-verification-before-ordertwo-audit.json` and
`/tmp/kempf-ness-claims-before-ordertwo-audit.json`. All 177 preceding proof
modules, 216 research-source hashes/sizes and historical provenance remain
unchanged. No dependencies were installed or downloaded.

The independent seventeen-theorem separation-limit probe also passed, with
SHA256 `456762597557c7b2d5556ff9372f89d6ca8230269491d81cf1458941868f00d8`.
The four inspected axiom sets use only `propext`, `Classical.choice` and
`Quot.sound`. The proof bounds the root by `Q/D` and its state-energy term by
`Q sinh(t)`. For small gaps it uses the Cauchy–Schwarz floor and fixed trial
points, including exponential approximation when the residue sum is zero.
The final statements use the actual pole separation and the attained
`minimumEnergyData` function, with eventual pole distinctness in the collision
limit. It was kept separate in `/tmp/kempf-ness-order-two-limits-probe.lean`
through that audit, without changing any frozen input. It is now integrated
in the current increment.

## Earlier unrestricted SISO source-direction increment

Five modules add 73 theorems and 17 other declarations. Exact finite Krylov
identities verify the three actual gradients for a two-state horizon-four
fitting problem. A balanced minimal start takes a strictly loss-decreasing
real-gradient step of 1/64, equivalently an actual source half-gradient step
of 1/32, to an unbalanced minimal representative. A checked explicit gauge
gives a balanced representative of the same quotient point. The actual Markov
chain rule rules out every real rescaling of the next projected source direction
into the constructed quotient-metric gradient.

The inspected source routine accepts the horizon through len(h); its benchmark
harness instead fixes K=4N. The explicit universal routine-level proposition
therefore quantifies K, and its witness is N=2,K=4. No target distribution,
backtracking selection or benchmark-seed conclusion is inferred. The original
continuous-time parent hypothesis is unchanged and proved; its finite-step and
preconditioner audits are now resolved by the separate proved/refuted subclaims.
The new source-level refutation and both updated record histories are preserved.
At that stage there were 114 unresolved asserted obligations and ten source-open conjectures
still needing precise propositions. The full audit and exact check of all 181
frozen, reported and current input hashes passed.

## Earlier MIMO and Gauss–Newton/CG increment

Ten modules add 117 theorems and 49 other explicit declarations. The MIMO
finite-step extrapolation is explicitly refuted, with the full fitting loss,
positive loss-decreasing step, minimality, actual balanced gauge, gradients
and quotient-point comparison supplied. The record is a derived audit target;
it is not attributed to a particular SISO benchmark. At that milestone the
unrestricted SISO interpretation remained in the parent record; it is resolved above.

The five source Gauss–Newton blocks have their exact flat-array representation.
The actual JVP/VJP pairing identifies the complex-linear self-adjoint normal
operator and its positive quadratic form. The linearized squared-error model
has the normal-equation solution as its unique global minimizer. The CG state
and loop match the source order, including the strict stopping check after
the first division and before the beta update. For nonzero initial gradient
and positive damping, every executed division is safe, the returned residual
is `-g-Hx`, the step count respects the cap, and a reported stop meets the exact
source threshold. Each running step minimizes the quadratic on its search
line, and a nonempty capped run decreases the linearized model. The parameter
addition and damping branches are also checked. Tolerance attainment within
the cap, floating-point bounds and claimed unit operation costs are not inferred.

The inventory retains all 193 original statements, evidence levels and
hypotheses. `A.gaussnewton` advances to proved, keeping its original dependency
list and previous obligations in history. At that milestone `A.naturalgradient`
remained partial with the MIMO/SISO distinction explicit. One derived refutation
was added, leaving 115 unresolved asserted obligations and ten source-open conjectures
still needing precise propositions. The integrated default build and full
axiom audit passed. The final check matched all 176 frozen, reported and current
input hashes; all twelve commands succeeded with all nine exact dependency pins.

## Earlier banded-gradient and local-step increment

At this preceding milestone, five modules added 56 theorems and 20 other explicit declarations. The actual
packed banded costate direction at a balanced minimal three-state SISO
realization is not any real multiple of the quotient-metric gradient. The
proof includes the finite squared fitting loss, the source horizon `K=2N=6`,
actual stored parameter blocks and the factor of two between the source
half-gradient and the real gradient. `BandedNaturalGradientClaim` states the
universal comparison explicitly and is refuted. The source's restricted
derivative remains correct; benchmark behavior is not inferred.

Separately, the existing minimal-locus chart and horizontal lift give a smooth
local quotient step at a fixed representative. Its actual derivative at zero
is the identity, and sufficiently small unrestricted Euler steps from a
balanced representative are minimal and project to the specified step. No
globally smooth retraction family or complete unbalanced training trajectory
is asserted. Both claims have completed dependencies and are default-imported.

The 193-record inventory retains every original statement, evidence level and
hypothesis. Only the broad `A.naturalgradient` record is refined, retaining
its previous proof scope and obligations in history and its partial status.
There remain 116 unresolved asserted obligations and ten source-open
conjectures needing precise propositions. The default build and full axiom
audit passed. All 166 frozen inputs matched the completed report and the files
at that milestone; all 216 research hashes and sizes were preserved. No dependencies were
installed or research files edited.

The independent unrestricted-step refutation uses two inputs and two outputs,
not the SISO benchmark configuration. Start with `A=0`, `B=C=I`, set
`c=sqrt(60)`, and fit horizon four with targets `I`, `-(c+1)E01`, `0`, `0`.
The first actual gradient is `(2(c+1)E01,0,0)`. Its step size
`c/(2(c+1))` lies between zero and one half, gives `A=-c E01`, and decreases
the loss from `(c+1)^2` to `1`; the ports stay the identity and minimality is
preserved. The gauge `diag(1/2,2)` gives an explicitly balanced representative
of the same actual quotient point. Both actual fitting gradients are proved.
Their zeroth Markov variations force a proportionality factor four, while
their first variations are `242` and `92`, contradicting that factor.
This checks the failure of a universal unrestricted finite-step extrapolation
in MIMO. It does not claim a counterexample to a specific dense SISO benchmark
run. It was excluded from the 162-module audit and is now integrated in the
current increment above.

A second independent proof now connects the exact packed source JVP/VJP to
the flat-array normal operator. Its pairing is the finite sum of output
Jacobian pairings plus damping times the parameter pairing. It is complex
linear and self-adjoint. The real quadratic form is the sum of squared output
norms plus the positive damping coefficient times the squared parameter norm.
Consequently the source CG denominator is positive for a nonzero search
direction, and the finite-dimensional normal equation has a unique solution
for every right-hand side. The proof covers every positive state size and
every finite horizon, including zero. It does not show that all source CG
search directions stay nonzero, that the loop solves the equation within its
iteration cap, or that a CG iteration has the claimed operation cost. The
scratch result was excluded from the 162-module audit. The current increment
integrates it and supplies the capped-recurrence and linearized-model proofs.

## Earlier CM milestone and independent probes

The preceding six-module increment proved the CM source gradient. `CMCalculus`
checks the inverse-gap derivative, actual realization curve derivative,
smoothness and full Frechet derivative on the distinct-coordinate domain.
`CMAdjoint` proves the complex numerator/denominator contractions.
`CMSource` identifies the source's masked builder with the native realization
and connects their actual derivatives. `CMRealGradient` checks every real
source block, including conjugation, ordinary transpose, row/column signs and
the source port half-gradient. `CMSourceGradient` composes those results with
the checked symmetric fitting-loss derivative. `CMPacking` proves the split
and concatenation block index `b*n+i`, both inverse identities, preservation
of the real dot product, and the actual flat-array loss derivative. All state
dimensions and finite horizons are included. The distinct-coordinate assumption
is explicit; collision avoidance, rounding and optimizer convergence are not
inferred from derivative correctness.

These modules add 45 theorems and 31 other explicit declarations. The dependent
build, integrated default build and full axiom audit passed. All 161 frozen
input hashes matched both the completed report and the tree at that milestone. All 151
preceding proof modules and all 191 original source
statements, hypotheses and evidence levels are unchanged. The original CM
dependencies remain; the checked symmetric source-gradient dependency is added
because the source calls that routine. The prior list and obligation remain in
history. The inventory now has 116 unresolved asserted obligations and ten
explicitly open conjectures still needing precise propositions. No dependencies
were installed or downloaded.

An independent band-source scratch proof also passed with the CM inputs fixed.
The witness is a balanced minimal diagonal three-state SISO system with ports
equal to the all-ones vectors. The target matches every Markov coefficient
except `k=1`; every finite horizon greater than one has the same actual
Frobenius gradient there. The generic packed reverse pass is identified with
half of the projected gradient, including the source's stored diagonals and
ports. Its projected quotient direction is not real collinear with the actual
quotient-metric gradient, even at horizon six as used for three states in the
source runner. Its actual moment variation has a nonzero `(0,2)` entry.
This strengthens the earlier isolated-loss witness to the mathematical source
algorithm. It was excluded from that milestone; the current increment integrates it.

A separate local-retraction scratch proof and its four-declaration axiom check
also passed. For a fixed minimal representative, the map adds the checked
horizontal lift in ambient realization coordinates and projects through the
existing open chart. Its domain is open and contains zero; the map is smooth
there, fixes the quotient base at zero and has identity derivative at zero.
For an actual quotient-pullback loss at a balanced representative, it agrees
with projecting the unrestricted Euler step. The domain includes all sufficiently
small real step sizes. This establishes a precise local identification without
claiming that the updated realization stays balanced, that the chosen family is
globally smooth over the quotient tangent bundle, or that later unbalanced
iterates follow the same quotient-metric algorithm. These scratch proofs were
excluded from that milestone; the current increment integrates them.

The independent CG packing scratch proof also passed. It models the lower,
main, upper, input and output blocks in the exact source order, proves both
packing inverse identities and the offsets used by `unpack`, and identifies
the flat complex dot product with the existing packed adjoint pairing. It
includes the one-state case with empty off-diagonals. This prepares the source
normal-operator proof; it is not itself a CG correctness or convergence result
and is excluded from the accepted totals.

The preceding seven-module increment closes the dense implementation, symmetric
parameter-gradient and symmetry-training records. The dense complex adjoint
works in arbitrary finite SISO/MIMO dimensions. The inspected source's bounded
P/Q stores, prefix/reversed-prefix matrix product, skipped zero term, port
accumulators and scalar loss are proved equal to the mathematical formula.
All horizons, including zero and one, are covered.

The symmetric routine uses only the forward store. Its source symmetrization
and doubled B half-gradient are proved correct for the unweighted parameter
pairing. The ambient-induced pairing has weight two on B and a different
half-gradient; both actual Frechet derivative identities are checked. This
resolves an ambiguity in the initial inventory metric wording without changing
the original source statements or claiming the implementation is incorrect.

Derivative uniqueness and the continuous transpose isometry prove gradient
equivariance in arbitrary equal port dimensions. Every finite gradient-step
iterate from the symmetric locus remains symmetric. For smooth losses the
gradient is constructed from the actual derivative by positive metric duality,
and its continuous differentiability is proved. Compact trajectory and derivative
bounds supply a Lipschitz constant on a ball; the checked ODE uniqueness theorem
then proves symmetry throughout any convex interval where the flow exists.
The finite SISO Markov fitting loss satisfies the required transpose invariance.
No global existence, convergence, floating-point or performance claim is inferred.

The seven modules add 62 theorems and 33 other explicit declarations. Their
dependent build, integrated default build and full axiom audit passed. All
155 frozen input hashes matched that report and the tree at that milestone. All 144
preceding proof modules and all 191 original claim statements,
hypotheses, evidence levels and dependency lists are unchanged. Previous proof
scope and obligations are retained in history. The three completed records
left 117 unresolved asserted obligations, plus ten explicitly open conjectures
that still need precise propositions. No dependencies were added or downloaded.

The preceding nine-module increment checked the finite Markov least-squares
derivative, full complex costate adjoint, self-adjoint band projection and its
chain rule, three-diagonal matrix operations, exact finite forward/reverse
loops, packed accumulator extraction and the actual complex Jacobian on the
five stored parameter blocks. The JVP output loop and VJP residual substitution
are checked. The real gradient retains the source's factor of two. These
proofs establish exact-arithmetic mathematical semantics of the inspected
algorithms; they make no assertion about NumPy rounding or wall-clock costs.

The `A.markov.jvp` dependency now points to the precise packed costate subclaim
that `scale_gn.py` calls. Its previous dependency is retained in history, and
the broad `A.markov.adjoint` record remained partial at that milestone for the
separate dense convolution implementation. The subsequent dense increment discharges
those finite-array/slice and integration obligations with compiled proofs.

The preceding four-module increment resolves the source's loss-dependence
necessity sentence. `SquaredMarkovLoss.lean` proves nonnegativity, global
real smoothness, gauge invariance, actual real Frechet derivative formulas and
smooth quotient pullbacks for squared Markov-entry errors in all dimensions.
`AmbientLossGradient.lean` gives a general bridge from an ambient Frobenius
gradient to the constructed open-locus and quotient-metric gradients. The
proof uses equality in the actual inherited chart and metric-dual uniqueness.

`FixedPreconditioner.lean` defines a fixed real-linear ambient operator on
one-state SISO realizations: `P(dA,dB,dC)=(Re(dA)+2i Im(dA),dB,dC)`.
It proves self-adjointness, strict positivity and bijectivity, commuting with
all gauge changes, and preservation of the actual orbit adjoint at every
one-state realization. Thus the example does not assume preconditioner
validity or horizontality as unproved hypotheses.

`PreconditionerCounterexample.lean` uses `A=0, B=C=1` and the nonnegative
loss `L=|CAB+(1+i)/2|^2`. Its actual Frobenius gradient is `(1+i,0,0)` and
its preconditioned gradient is `(1+2i,0,0)`. The quotient Markov chain rule
proves the actual quotient directions are not real collinear. The ordinary
one is identified with the constructed quotient-metric gradient. A universal
rescaling statement is explicitly refuted, even when it requires positivity,
self-adjointness, invertibility, gauge compatibility and preservation of
horizontal directions. The operator has no loss or base-point argument.

Every real preconditioned Euler step is `(-eta(1+2i),1,1)`, proved minimal
and balanced. Its exact loss is `1/2-3 eta+5 eta^2`, strictly decreased for
every `0<eta<=1/2`. This checks an actual descending method in a data-fit
problem; no speedup or global convergence is asserted. The correction states
the meaning of “different” precisely and preserves the source wording.

The four modules add 44 theorems and 14 other declarations. The dependent
and integrated builds and the 1,345-declaration axiom audit passed.
All 131 previously audited proof modules are unchanged. The inventory retains
all 189 earlier records and adds the isolated refuted source sentence as
`A.preconditioner.necessity`; the broader parent remains partial, so there
are still 122 unresolved asserted obligations. All 58 new declarations are
mapped. No dependencies were added or downloaded and no benchmark was rerun.

The current provenance audit found one existing source change: the README
layout row now describes `AUDIT.log` as local and git-ignored. The previous
fingerprint matches the exact blob at `665effb:README.md`. Replacing only
that row yields the current file byte for byte, so mathematical content and
source line numbers are unchanged. The inventory retains the old and new
hashes and sizes and identifies commit `17fcbdc`. The other 215 source
fingerprints and the notebook provenance are unchanged. A first full run was
interrupted during the build to finish synchronizing the size metadata;
the current run starts after the complete preflight and freezes all proof,
inventory, root-import, audit and verifier inputs.

The preceding four-module Euler increment checks the finite-step audit. A direct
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
preconditioner is resolved by the current counterexample; the band-restricted
optimizer remains an audit obligation.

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

A subsequent independent scratch Lean check upgrades a scaled band-gradient
candidate to local checked formulas. It uses `A=diag(i/4,1/4,1/2)`,
`B=C^T=ones`, and the squared Markov loss `|CAB-(1/4+i/4)|^2`.
The actual full Frobenius gradient is `GA=ones`,
`GB=(-i/4,1/4,1/2)^T`, `GC=GB^T`. The finite reachability determinant has
real part `1/64`; transpose duality proves minimality, and the starting point
is balanced. Deleting the two off-band corners gives the exact derivative
representative against every tridiagonal variation, but its orbit-adjoint
entry `(0,2)` is `-1/2-i/4` and its moment-variation entry is `-i/2`.
Both are proved nonzero. The zero-th Markov variation agrees with the full
gradient, while the first is `31/4` instead of `39/4`. The actual quotient
Markov chain rule proves the band direction is not a real multiple of the
constructed quotient-metric gradient. This scratch command passed, but the
file is outside the default target and axiom audit and is not counted as
resolving a source claim. Next work must package the band projection, connect
the finite-sum data-fit and packed-array recurrence conventions, and integrate
the exact scope in the source inventory before acceptance.

A preceding scratch Lean check proved that the fixed real-linear map
`P(z)=Re(z)+2 i Im(z)` is self-adjoint and strictly positive and changes the
direction `1+i`. That scratch file remains outside the default target. The
current four-module increment above supplies the previously missing actual
squared-error loss, its gradient, a positive ambient operator and the quotient
direction bridge, and integrates their proofs into the audited default target.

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
while the remaining discrete and band-restricted wording remains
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
unproved. The then-current 188-record dependency graph was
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

This verification does not establish the remaining 60 asserted mathematical
obligations or complete the project goal. The open conjectures, empirical records
and unresolved assertions remain separately listed in `REGISTER.md`.

The 290-module verification finished successfully (`python3 scripts/verify.py`, session 74593, exit 0). `python3 /tmp/kempf-ness-escape-finalcheck.py` passed the complete source, inventory, axiom, pin and frozen-input comparison.

The first combined preflight and verification attempt rejected the word "admit" in the new NonreciprocalTransfer module comment. The comment was rephrased, its unchanged proof-body hash checked, and the module metadata and frozen manifest updated before rerunning. No proof or verifier rule was changed. This was an introduced comment-scan failure.
