# Open, empirical and unresolved register

Generated from `claims.json`. The inventory is the canonical source-to-proof dependency graph.
A theorem count is not a claim-completion count. Explicitly open conjectures are not axioms.

## Explicitly open conjectures

- **O.degreeformula** (open; RESULTS.md:32,154; NOTEBOOK.md:81): d_n=2^(2n-3)((n-1)!+1), explicitly unproved and not excluded by the reported n=6 lower bound.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.escapeupper** (open; RESULTS.md:221-222,259): Every escape exponent is at most three.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.strataformula** (open; RESULTS.md:263-265; NOTEBOOK.md:93): Determine branch multiplicities and a formula for e_n, including the proposed relation to generic full-block counts.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.galoishigher** (open; NOTEBOOK.md:79-80): The higher-order eliminants are irreducible with full symmetric Galois groups.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.dressedpair** (open; NOTEBOOK.md:58): An effective-residue pairwise shear equation exists as proposed; its precise definition remains an obligation.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.galerkin** (open; PDF p7 Remark 3.12; p15 §10.1): The proposed Galerkin slice is totally geodesic and yields a justified approximation.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.metricdistance** (open; PDF p15 §10.5): Determine explicit geodesics and quotient distances.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.mimolinear** (open; PDF p15 §10.4): Extend the stated order-two SISO shear response to the intended MIMO setting.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.entropyremaining** (open; README.md:53; RESULTS.md:34-35): Find further explicit formulas for the so(n) entropy factor.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **O.offnormalflow** (open; PDF p10 following Theorem 5.6): Derive the explicit non-normal pole/residue evolution with the claimed Gamma transport.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.

## Empirical records

- **E.scaling** (empirical; RESULTS.md:336-374; NOTEBOOK.md:75,77,82-83; results/scale*): Preserve the measured iteration/error/time tables and extrapolation labels; these finite measurements do not establish universal rates.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **E.training** (empirical; RESULTS.md:378-385; NOTEBOOK.md:70,74): Preserve measured successes, failures, and timing differences with their benchmark conditions.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **E.reference** (empirical; PDF pp15-18 Appendix A): Preserve the balancing/regularization and system-identification observations, including unavailable raw data and reproduction limitations.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.

## Unresolved asserted results and corrections

- **N.balance.newton** (unproved; PDF p7 Corollary 3.10; Remark 3.11): The stated Riemannian Newton algorithm converges globally; specify the actual step rule and prove or refute it.
  Remaining: Specify the actual Newton step and prove or refute global convergence. The source general-polar log-convexity argument is refuted; the proved left-exponential correction alone does not establish this algorithmic guarantee.
- **N.perturbation.radius** (unproved; PDF p7 Remark 3.13): The perturbative expansions have a computable convergence radius controlled as claimed by T*T conditioning.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.entropy.volume** (unproved; PDF p8 Theorem 4.1): Orbit entropy is log vol U(n) plus one half log det_R(T*T on u(n)).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.ricci.schur** (unproved; PDF p8 Theorem 4.3): The adapted-frame Gram determinant factors as det_R(T*T) det(g), giving the stated Ricci-form identity.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.discriminant.metric** (unproved; PDF p8 Proposition 4.4): det(g) is asymptotic to a nonzero multiple of |Delta|².
  Remaining: The parent formula N.metric.normal has a checked counterexample at unequal positive residue sizes. Establish this claim independently or with a proved corrected metric; the counterexample alone does not settle it. Previous obligation: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.flow.conformal** (unproved; PDF p10 Theorem 5.6): The two displayed pole/residue flow formulas hold, including the coupling denominator and loss derivative conventions.
  Remaining: The parent formula N.metric.normal has a checked counterexample at unequal positive residue sizes. Establish this claim independently or with a proved corrected metric; the counterexample alone does not settle it. Previous obligation: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.dictionary.gaussian** (unproved; PDF p11 Remark 6.5): Gamma is the stated Gaussian precision and K has the stated likelihood interpretation.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.dictionary.legendre** (unproved; PDF p11 Remark 6.5): Psi is a Legendre transform; g=Hess(Psi) and Hess(K)=T*T are mutually inverse Fisher metrics as claimed; audit dimensions and real/complex Hessians.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.duality.metricentropy** (partially_proved; PDF p13 Corollary 8.7): Duality preserves quotient metric and entropy.
  Remaining: Prove preservation of entropy defined through the actual induced unitary-orbit volume, including the volume normalization and the bridge in N.entropy.volume. The actual quotient Riemannian isometry and equality of the actual restricted real determinant are proved.
- **N.duality.geodesic** (unproved; PDF p14 Theorem 8.9): The claimed identification of gradient trajectories with one geodesic traversed in opposite directions holds; audit the distinction.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.n2.geometry** (unproved; RESULTS.md:83-87; NOTEBOOK.md:55-56): The normal and Cauchy–Schwarz loci are geodesics, the distance and optimized-energy identities hold, and the balanced point lies on their common perpendicular.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.reduced.geometry** (unproved; RESULTS.md:111-112): The slice is a totally geodesic copy of SO(n,C)/SO(n), of real dimension n(n-1)/2.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.geometry.general** (unproved; RESULTS.md:120-122): The Cauchy–Schwarz locus is totally geodesic and the stated cosh-distance and distance-to-normal-flat identities hold.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.geometry.nonpath** (unproved; RESULTS.md:121-122; NOTEBOOK.md:59): The balanced Gram path need not be a geodesic; supply an exact counterexample.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.symplectic** (unproved; RESULTS.md:126-127; NOTEBOOK.md:72): Balanced SISO quotient identifies with the stated O(n) symplectic reduction; audit singular/nonminimal strata and the claimed integrable free flow.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.cm.chart** (unproved; RESULTS.md:135-139; NOTEBOOK.md:73-74): CM variables give real dimension 4n local coordinates; the spectral map has generic full rank; metric/flow/entropy have the asserted algebraic descriptions.
  Remaining: CM set-level coverage and the exact finite signed-permutation equivalence are now proved in R.cm.converse. Prove the local smooth-coordinate/dimension claim, generic full rank of the spectral map, and the claimed algebraic metric, flow and entropy descriptions. A normal-form classification alone does not establish these differential-geometric assertions.
- **R.cm.wall** (unproved; RESULTS.md:381-385; NOTEBOOK.md:74): The locus has the claimed codimension two downstairs versus the coordinate wall x_i=x_j.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.degree.n2** (unproved; RESULTS.md:154; NOTEBOOK.md:168): The critical algebra has degree four and the selected balanced solution has the claimed degree; its Galois group is S4.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.degree.n3** (unproved; RESULTS.md:151-159): Degree is 24, with an irreducible eliminant and rational reconstruction linking its roots to critical realizations.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.galois.n3** (unproved; RESULTS.md:155-159): The Galois group is S24, so the balanced solution is not solvable by radicals.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.degree.n4** (unproved; RESULTS.md:154-159): Degree is 224 with an irreducible eliminant representing the intended critical locus.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.galois.n4** (unproved; RESULTS.md:154-159): The Galois group is S224, implying the claimed non-solvability by radicals.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.degree.n5** (unproved; RESULTS.md:154; README.md:24-26): There are 3200 critical points; distinguish this from the stronger selected-solution degree assertion in RESULTS.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.degree.n6.lower** (unproved; RESULTS.md:154,261; NOTEBOOK.md:96): There are at least 73440 distinct exact critical points; saved approximate roots are absent from the repository.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.brockett.genericlinear** (unproved; RESULTS.md:168-179): Replacing the linear term by a generic matrix preserves the critical count in the claimed dimensions; audit any all-n extrapolation.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.weight.counts** (unproved; RESULTS.md:170-176): The table counts 24,224,40,960 and 16 hold for the stated families.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.decomposition** (unproved; RESULTS.md:183-187,230-237): Critical branches split into one per signed permutation and branches escaping to infinity, giving d_n=2^(n-1)n!+e_n.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.rank** (partially_proved; RESULTS.md:198-204; NOTEBOOK.md:88-89): Every normalized limiting direction has the claimed rank-one isotropic form; reconcile the notebook's rank-one-or-two observations at n=5.
  Remaining: Resolve the unrestricted rank-one wording for dimensions at least six by a faithful proof or a checked counterexample for actual escaping critical families. Dimensions four and five, including exclusion of an exact five-dimensional rank-two limit, are proved in R.escape.rank45. The numerical notebook history remains empirical and unchanged.
- **R.escape.strata** (unproved; RESULTS.md:192-204): The finite/exponent-three/exponent-two counts are (192,32,0) and (1920,1024,256).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.spectralbound** (partially_proved; RESULTS.md:214-217): For Y=E^T D_u E, fixed spectrum and small off-diagonal part imply ‖Y‖≤C(epsilon‖E‖+1), including the needed Gershgorin component-counting result.
  Remaining: Prove the source Gershgorin assertion: an isolated connected component of the full union, formed from m indexed discs, contains m eigenvalues with multiplicity. Also prove its stated diagonal-to-eigenvalue proximity implication. The native norm-control conclusion is already proved in R.escape.normcontrol.
- **R.escape.count** (unproved; RESULTS.md:230-237): The degeneration argument gives d2=4 and d3=24, including the global justification of the branch count.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.parity** (unproved; RESULTS.md:244; NOTEBOOK.md:94,98): Each admissible direction carries exactly one escaping branch; the determinant component matches sign parity, giving 32 branches on SO(4).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.generic.finite** (unproved; RESULTS.md:267-280): No solutions escape in the asserted dimensions and limits decompose into matched full blocks.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.generic.partitions** (unproved; RESULTS.md:271-280): The set-partition formula for 2g_n holds, with C1=2,C2=0,C3=32,C4=512,C5=59392 and g5=57216 in the asserted cases.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.entropy.factor** (partially_proved; RESULTS.md:303-309): Entropy splits into the stated constant, Hankel logarithm, and half log det(so block); the Hankel term is pluriharmonic off its zeros.
  Remaining: Complete N.entropy.volume for the actual induced unitary orbit and specified normalization, then derive the source entropy decomposition. The native determinant product, positive factors, half-log formula and pluriharmonicity of the actual Hankel term are proved. The separate reduced-energy Hessian assertion is proved by R.entropy.hessian in its explicit chart and normalization.
- **R.entropy.n2** (partially_proved; RESULTS.md:311-316): The so(2) eigenvalue and full entropy equal the displayed Omega and determinant formulas.
  Remaining: Identify the actual induced unitary-orbit volume, with its specified normalization, with the square root of the real orbit determinant as required by N.entropy.volume, and deduce the displayed entropy formula. The native o(2) eigenvalue, full determinant, source-root coverage and singular-boundary formulas are proved.
- **R.ricci** (unproved; RESULTS.md:331-334): Ric(g)=2i ∂∂bar S and the stated volume density follows; connect matrices to the actual Kahler geometry.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.ricci.mimo** (unproved; RESULTS.md:320-332): The corresponding Ricci identity holds with all coordinate/Jacobian factors justified.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.cost** (unproved; RESULTS.md:352-374; PDF p17 A.4): Establish the actual operation counts for banded forward/adjoint/JVP passes, CG, and dense/truncated Hankel SVD; distinguish O(nK) from O(n) when K=2n.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.invariants** (partially_proved; RESULTS.md:387-388; scripts/t2_conserved.py:1-82): Every conserved polynomial of degree at most four is a polynomial in the four real moment entries; dimensions 4,4,14 exclude the constant term.
  Remaining: Prove the degree-at-most-four completeness assertion and claimed nonconstant dimensions 4, 4, 14. Identify the externally discovered concrete columns/rows with the complete enumerated Lean coefficientRow operator, prove their actual numerical entries, kernel-check the required rank certificates, and reconstruct the even degree 2/4 part as a moment-polynomial combination before subtracting it and classifying the odd degree 1/3 part. Resolve exact target quantification. The proved conserved family gives lower bounds only; complete enumeration does not prove the ranks.
- **E.rejectedcounts** (unproved; RESULTS.md:30-32,154,277-278; NOTEBOOK.md:79,86-87,91,96): Certify mathematical refutations of d4=192, d6=70144 or 73382, g5=53248 or 31616, and the asserted power-of-two pattern using exact witnesses; preserve original conjecture provenance.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **E.pairwisefailure** (unproved; RESULTS.md:389; NOTEBOOK.md:58): Certify that assembling order-two pair solutions need not give the balanced Gram matrix; prove the claimed first-order agreement under explicit perturbation assumptions.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.master.n2.rank** (unproved; PDF p6 section 3.5, paragraph following the displayed two-state pole matrix): The master system has eight real equations in six real unknowns (g,t_1,t_2), and its stated rank deficiency of two is exactly the residual U(1) x U(1) phase gauge.
  Remaining: Specify the actual eight-output real equation map on the six-dimensional normalized parameter domain. Distinguish equation-row redundancy from derivative-kernel dimension; resolve the source quantifier and stationary-point/genericity conditions, then prove or refute the rank assertion. The residual action, energy invariance and nonconstant off-solution phase residual are checked, but no full Jacobian rank or stationary nullity has yet been established.
