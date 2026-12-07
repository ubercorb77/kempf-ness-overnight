# Goal: formalize the entire Kempf–Ness project in Lean

Complete a Lean 4/mathlib formalization of the mathematical project in this repository. Cover every asserted mathematical result in `RESULTS.md` and `kempf-ness-linear-systems-notes-v6.pdf`, together with the mathematical claims and algorithms in `README.md`, `NOTEBOOK.md`, the supporting scripts, and saved results.

The scope includes SISO and every stated MIMO extension, all claimed dimensions, the analytic and geometric interpretations, and the computational algebra results. Milestones determine the order of work; they do not reduce the final objective. An algebraic core, theorem statements without proofs, conditional results with unresolved assumptions, or a certificate plan alone do not complete this goal.

Carry the work through to checked proofs and explicit resolutions of incorrect claims. Preserve the original mathematical intent and evidence history throughout.

## 1. Inspect the sources and existing formalization

Read the applicable `AGENTS.md` instructions and inspect:

- `RESULTS.md`: every theorem, lemma, corollary, unnumbered mathematical assertion, limit, and negative result.
- `kempf-ness-linear-systems-notes-v6.pdf`: definitions, background results, geometric claims, dynamics, and algorithmic guarantees.
- `README.md`, `NOTEBOOK.md`, and `RESUME.md`: provenance, revisions, counterexamples, evidence levels, and explicitly open problems.
- Supporting Python and Julia scripts, mathematical comments, and saved outputs under `scripts/` and `results/`.
- The existing `lean/` project, especially `claims.json`, `STATUS.md`, `CORRECTIONS.md`, `REGISTER.md`, `VERIFICATION.md`, the root imports, and verification runner.

Continue the existing formalization. Inspect and reuse checked results before introducing new definitions or proving duplicates. Verify that previous build reports refer to the current sources and pinned dependencies; do not infer correctness or completion from status prose or declaration counts. Preserve existing proofs, corrections, stable claim identifiers, and provenance unless a documented mathematical reason requires a change.

Treat `CHARTER.md` and `RESUME.md` as historical records. This goal supersedes the old decision to drop Lean and the overnight time-allocation rules. Follow current repository and user instructions.

## 2. Maintain a complete claim inventory

Audit and extend the existing inventory before choosing the next working milestone. Each distinct claim must have:

- A stable identifier and exact source locator.
- Its original statement and evidence level.
- A precise mathematical statement, including all hypotheses and quantifiers.
- Its dependencies and the Lean declarations that discharge them.
- Its current status and exact remaining obligations.
- The history and mathematical consequences of any correction.

Reconcile duplicate or conflicting versions without erasing their history. Include supporting claims needed to connect intermediate algebra to the original result.

Distinguish asserted results, explicitly open conjectures, numerical observations, and empirical measurements. Do not demote an asserted result to a conjecture because its proof is difficult. Finite solution counts and mathematical lower bounds remain verification targets even when their current evidence is numerical. Wall-clock measurements remain empirical records; accompanying universal convergence or complexity claims require precise mathematical statements and proofs.

Formalize explicitly open conjectures as precise Lean propositions, preserving their open status. Investigate them when necessary to resolve an asserted result. Do not introduce them as axioms or count proposition declarations as proofs. Completion does not require pretending that all open conjectures are true.

## 3. Cover the full mathematical scope

The following is a minimum checklist. Include additional claims found during the source audit.

### Foundations, balancing, and dynamics

Formalize realizations, transfer functions and Markov parameters, controllability, observability, minimality, gauge actions, orbit equivalence and freeness, moment maps, norm energy, and balanced loci. Prove the stated existence, uniqueness with the correct equivalence relation, global minimality, convexity, gradient, conservation, flow, convergence, and algorithmic guarantees in the reference notes.

Connect the formal definitions to the source's actual realization and transfer-function problems. Include every claimed state and port dimension, with the stated hypotheses.

### Duality and spectral Gram matrices

Cover conjugate-transpose duality, its action on minimality, transfer functions, gauge transformations, moment maps, tangents, and the restricted elliptic operator. Include the claimed invariance of the minimum energy, quotient metric, and entropy; inversion of the positive balancing gauge; dual eigenframes and inverse Gram matrices; the positive-definite inversion isometry and gradient-flow correspondence; and persymmetry and fixed-point statements. Audit the separate claim that gradient trajectories follow a single geodesic.

Keep the positive balancing gauge distinct from the eigenvector Gram matrix. Preserve eigenframe normalization conventions and the transpose of the input/output ports under MIMO duality. Prove the spectral Gram, normality, and Schur-inequality statements and the exact transformation laws under eigenvector rescaling.

### Exact balancing at order two

Cover Theorem 1 and its geometric form: the balanced Gram matrix, existence and uniqueness of the scalar root, positive definiteness, stationarity, global minimality, quartic and radical claims, limiting formulas, and boundary cases. Prove the connection between the scalar reduction and the original optimization problem.

### Symmetry and Calogero–Moser structure

Cover Theorem 2 and its variants and corollaries: symmetric balanced realizations, reciprocal MIMO extensions, determinant and energy identities, the reduced optimization problem, rank bounds, commutator characterization, explicit construction and converse, uniqueness modulo the stated symmetries, coordinate claims, and the symplectic-reduction interpretation.

### Metric, entropy, and curvature

Cover the quotient manifold and metric, horizontal projection, Theorems 3–6 and their corollaries, real and complex determinant comparisons, Vandermonde and Hankel identities, exact order-two entropy, orbit volume, and the Ricci and pluriharmonicity statements. Include every asserted MIMO extension and its actual coordinate dimensions.

Algebraic Gram identities must be linked to the claimed geometric metrics, tangent spaces, measures, and curvature operations.

### Algebraic degree and Galois theory

Cover Theorem 2⁗, the Brockett reduction in Theorem 2⁵, Cayley coordinates, saturation and excluded denominators, critical-point counts, irreducibility, the claimed symmetric Galois groups, and non-solvability by radicals.

Specify the parameter fields and meaning of genericity. Connect eliminants to the original system and reconstructed balanced realizations. Distinguish the number of complex critical points from the algebraic degree of the selected balanced solution. Prove any claimed equivalence between rank-one and generic linear perturbations in its stated scope.

### Degeneration and infinity

Cover Lemma 7, Theorem 8, Corollary 8.1, spectral estimates, asymptotic bounds, signed-permutation critical points and nondegeneracy, the counting argument, and all asserted escape-direction, branch-count, parity, and degree conclusions.

Certify numerical lower bounds when presented as mathematical assertions. Preserve explicitly conjectural decompositions as conjectures until proved. Include the generic weighted problem, block-counting assertions, and negative conclusions about proposed degree formulas wherever asserted.

### Algorithms and negative results

Cover mathematical correctness of the gradients, Jacobians, adjoints, recurrences, projections, and optimization constructions implemented in the scripts. Prove the claimed relationship with the quotient natural gradient under the actual hypotheses.

Distinguish continuous gradient flow from finite updates, unrestricted gradients from band-restricted gradients, and gauge corrections from general preconditioners. Verify that a theorem applies to the algorithm actually discussed.

Cover polynomial conservation-law claims and mathematical counterexamples to rejected formulas, geodesic claims, symmetry extensions, or structural guesses. Formalize asserted complexity bounds under an explicit cost model. Preserve benchmark conditions and observed outcomes separately; do not turn finite measurements into universal performance theorems.

## 4. Preserve mathematical fidelity and resolve errors

Preserve definitions, quantifiers, fields, normalization conventions, and domains. Make assumptions explicit: distinct poles, nonzero residues, minimality, invertibility, positive definiteness, simple spectra, coordinate domains, and genericity. Distinguish transpose from conjugate transpose, real from complex derivatives and inner products, and the relevant determinants and measures.

Prove the necessary connecting results. In particular:

- Moment-map vanishing, minimality, and global minimization are separate obligations.
- A Schur-complement formula must be identified with the actual quotient metric.
- Coordinate constructions must be linked to the claimed manifold and its topology.
- An algebraic identity must be connected to its analytic or geometric interpretation.
- A specialized computation must be connected to any generic conclusion.
- A critical-point count must be connected to any claimed degree of the balanced solution.
- A continuous-time theorem does not, by itself, prove a discrete algorithm's behavior.

Inspect the existing corrections and audit these concerns wherever unresolved:

- Opposite order-two residues can give `R₁ + R₂ = 0`, invalidating a finite auxiliary `β`. Handle this case and zero shear explicitly. An expression using `P cosh τ - Q sinh τ` may avoid the singular parameter, but its relationship to the original formulas must be proved.
- The supplied determinant-frame argument is SISO; check the dimensions and coordinates of the asserted MIMO extension.
- Convexity alone does not establish every stated uniqueness or global Newton-convergence claim.
- Sampled floating-point ranks and null spaces do not certify generic coordinate rank or the absence of polynomial invariants.
- Repeated modular degrees and factorization patterns need a proved connection to characteristic-zero elimination and Galois theory.
- Balance preservation and natural-gradient statements need the correct continuous or discrete formulation, gradient convention, and constraints.
- Capping the Hatano–Nelson asymmetry parameter does not automatically bound transient growth after independent random perturbations and spectral-radius normalization. Audit the truth generator separately from the row-sum-based stable initialization in `scripts/scale_banded.py`.

When a claim is false, produce a Lean-checked counterexample to the original statement and a proved corrected statement where possible. Record the correction and its effects on dependent results. When a statement is ambiguous, document the interpretation and why it matches the source.

Never silently strengthen hypotheses, narrow dimensions, remove MIMO cases, assume a missing bridge, or replace a substantive theorem with an easier assertion. Keep intermediate conditional results visibly conditional until their required assumptions are discharged.

## 5. Work incrementally toward complete proofs

1. Audit the current inventory, dependency graph, and verification baseline. Use the existing isolated `lean/` project and pinned compatible Lean/mathlib revisions. Inspect available library APIs before building new infrastructure. Follow approval rules before adding dependencies or network access.
2. Identify the next unresolved dependencies. Maintain consistent representations across the algebraic, analytic, and geometric parts. Reuse the existing realization, quotient, and metric constructions wherever they fit the source statements.
3. Finish remaining foundational and symmetry obligations, then the corrected order-two formulas and their global and geometric interpretations. The moment/commutator identity, forward Calogero–Moser construction, and Gram splitting are milestones, not the full objective.
4. Complete metric, entropy, curvature, and coordinate identifications, including their background dependencies and stated MIMO scope.
5. Complete degeneration, degree, and Galois arguments, together with remaining algorithmic and negative claims. Investigate their difficult dependencies early enough to inform the plan.
6. Compile each completed increment, audit its statement and axioms, update the claim inventory and correction history, and continue. When one dependency blocks progress, work on independent obligations while recording the precise obstruction.

Preserve research source files, raw outputs, and historical logs. Keep changes small and reviewable. Put formalization status, corrections, and proof artifacts under `lean/`. Preserve unrelated scripts and the website. Do not restart an already-running verification process merely because it is quiet.

## 6. Use checked computational certificates

Python, SymPy, msolve, and homotopy tools may discover candidates or generate certificates. Accepted mathematical conclusions must follow from Lean-checked proofs. External process success, printed factorizations, numerical residuals, and imported result tables are evidence to investigate, not proof certificates by themselves.

For elimination and Galois results, verify the polynomial system's derivation, denominator conditions, saturation, required elimination equivalences, root reconstruction, multiplicities and distinctness, primality and reduction conditions, finite-field certificates, characteristic-zero conclusions, and specialization or genericity arguments. Use checked witnesses and identities where practical instead of reimplementing an entire solver.

For numerical root counts, distinguish existence of distinct exact roots from completeness. A lower bound needs certified distinct roots of the intended system. An exact count also needs an upper bound or completeness proof. An unsuccessful completeness test establishes neither conclusion by itself.

Completed proofs must contain no `sorry`, `admit`, added mathematical axioms, or unchecked external proof oracles. Do not hide gaps in hypotheses, opaque declarations, imported scaffolding, or definitions that assume the conclusion. Use proof-producing tactics and Lean-checkable certificates. Do not use `native_decide` as an accepted proof shortcut.

Audit foundational dependencies with `#print axioms`, including supporting definitions and instances used by accepted results. Reject `sorryAx` and extra trust mechanisms; document the standard foundational axioms used by Lean/mathlib. Audit statement fidelity separately: a kernel-checked theorem about the wrong objects does not discharge the source claim.

## 7. Deliverables and completion criteria

Deliver and maintain:

- A reproducible Lean project with pinned dependencies and documented build commands.
- A default build target importing every module claimed as completed.
- A complete source-to-Lean claim inventory and dependency graph.
- Proofs and checked certificates for asserted results, including connecting lemmas and required background.
- Formal counterexamples and justified, proved corrections where original claims fail.
- Separate registers for explicitly open conjectures, empirical records, and unresolved proof obligations.
- A verification report recording exact commands, outcomes, versions, source fingerprints, and axiom dependencies. Distinguish pre-existing problems from issues introduced during formalization.

Use the repository's verification runner and inspect its results. The existing commands, run from `lean/`, are:

```sh
python3 scripts/verify.py
```

The underlying Lean checks include:

```sh
lake build
lake env lean Audit.lean
```

Completion requires a successful default build, a statement-and-axiom audit of every accepted exported result, and resolution of every asserted mathematical claim. Each must be proved faithfully or resolved by a checked refutation, with any replacement clearly identified and proved. No assertion may disappear into an excluded file or be relabeled as experimental to satisfy completion.

If any asserted result or required dependency remains unproved and unrefuted, report the whole-project formalization as incomplete. State exactly what remains and continue useful authorized work. Do not declare completion after a milestone, a roadmap, a collection of conditional theorems, or because time or context is running low.
