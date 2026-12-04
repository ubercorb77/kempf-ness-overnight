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

- **N.setup.dimension** (partially_proved; PDF pp2-3 §1.1): The quotient is a smooth complex space of dimension n(m+p), represented by transfer matrices.
  Remaining: Establish the source identification with the strictly-proper rational-transfer stratum of McMillan degree n, including the intended topology and open-subset assertion. In particular, prove a topological embedding into the Markov-coefficient product if that topology is used, and connect the minimal-realization range to the independently stated rational-function conditions. The actual Hausdorff, second-countable gauge quotient, its complex manifold structure and dimension n(m+p), smooth projection, smooth local realization sections, set equivalence with the realized transfer range and smooth point-separating Markov coefficients are now proved. Continuous injectivity alone is not being counted as a topological embedding.
- **N.moment** (partially_proved; PDF p3 Theorem 1.1): The moment map for the stated action and Frobenius normalization is [A,Aᴴ]+BBᴴ-CᴴC; the energy derivative along a Hermitian gauge X is 2 Re tr(X mu).
  Remaining: Formalize the symplectic/Hamiltonian moment-map interpretation and its normalization. The actual gauge-energy derivative and zero-moment/energy-critical equivalence are now proved.
- **N.balance.closed** (partially_proved; PDF p3 §1.2): An orbit contains an energy-critical representative iff it is closed; its critical representatives form one globally minimizing unitary orbit.
  Remaining: Prove that every orbit containing a critical representative is closed, and prove the single globally minimizing unitary-orbit statement for nonminimal realizations. Closed-orbit-to-existence holds in all dimensions; the unitary uniqueness and critical/global-minimum assertions are now proved on minimal fibers.
- **N.horizontal** (partially_proved; PDF p4 §2.2): ker(T*) is the horizontal space and T is injective, so T*T is positive definite.
  Remaining: Construct the bundled smooth horizontal subbundle and its smooth identification with the pullback of the actual quotient tangent bundle. The original tangent bundles now carry proved smooth Riemannian metrics; the balanced projection is a Riemannian submersion, and ker(T*) is the metric orthogonal complement of its exact unitary kernel. Horizontal lifting along each smooth local balanced section is smooth in actual tangent-bundle charts. The explicit global subbundle and its smooth pullback identification are still separate obligations.
- **N.speed.bound** (unproved; PDF p4 Proposition 2.4): Loss decrease is at least squared geodesic endpoint distance divided by T.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.speed.equality** (unproved; PDF p4 Proposition 2.4): Equality in the speed bound holds iff speed is constant.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.spectral.chart** (unproved; PDF p4 §3): Poles plus rank-one residue matrices give a local complex chart of dimension n(m+p).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.gram.normal** (unproved; PDF p4 §3.1): A is normal iff Gamma=SᴴS is diagonal; Gamma^-1 converts right to dual eigenvectors.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.gram.torus** (unproved; PDF p4 §3.1): S↦SD sends Gamma to Dᴴ Gamma D; audit the claimed invariance of normalized off-diagonal entries, including their phases.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.schur** (unproved; PDF p4 Proposition 3.1): ‖Gamma^(1/2) Lambda Gamma^(-1/2)‖_F² ≥ sum |lambda|², with equality iff Gamma is diagonal.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.elliptic** (unproved; PDF p5 Theorem 3.2): The three-term spectral-coordinate formula Q(eta) equals ‖T(X)‖², with M(eta)_ij=eta_ij(lambda_j-lambda_i).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.elliptic.normal** (unproved; PDF p5 Corollary 3.3): Diagonal generator norm²=2 sigma_i and off-diagonal pair norm²=2|p|²(|lambda_i-lambda_j|²+sigma_i+sigma_j).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.metric.normal** (unproved; PDF p5 Theorem 3.4): g=sum |dlambda|²+dRᴴ D^(-1/2) Lhat^-1 D^(-1/2) dR with the displayed weighted complete-graph Laplacian.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.entropy.coordinates** (unproved; PDF p5 Remark 3.5): The skew-Hermitian real form is eta such that Gamma eta is skew-Hermitian; compute determinants with the transported measure/basis.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.profile** (unproved; PDF p5 Theorem 3.6): The displayed K(Gamma,T) equals the realization energy, with the claimed residual gauge and parameter count.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.master.gram** (unproved; PDF p6 Theorem 3.7 equation star): Stationarity in Gamma is equivalent to the displayed Hermitian master equation.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.master.torus** (unproved; PDF p6 Theorem 3.7 equation dagger; p15 §9): Wirtinger stationarity in t gives the corrected indexed dagger equation.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.master.equivalence** (unproved; PDF p6 Theorem 3.7): The combined master equations are equivalent to mu=0.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.master.diagonal** (unproved; PDF p6 Theorem 3.7 last sentence): The source claims star vanishes identically at diagonal Gamma and dagger gives |t_i|²=rho_i; audit missing conformality conditions.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.equipartition.aggregate** (partially_proved; PDF p6 Theorem 3.8): The B and C energies agree and equal the displayed residue-multiplier contraction.
  Remaining: Identify the equal B/C energies with the source residue-multiplier contraction in its stated coordinates. The equality of the B and C Frobenius energies is proved directly from zero moment.
- **N.equipartition.mode** (unproved; PDF p6 Theorem 3.8 equation I): The stated per-mode contractions agree, and summation gives aggregate equipartition.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.master.n2** (unproved; PDF p6 §3.5): The pole contribution to star is |Delta|²/(1-|g|²) times [[|g|²,g],[conj(g),|g|²]].
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.balance.flowconvergence** (unproved; PDF p7 Corollary 3.10; Remark 3.11): The stated Helmke–Moore flow converges globally to the balanced orbit.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.balance.newton** (unproved; PDF p7 Corollary 3.10; Remark 3.11): The stated Riemannian Newton algorithm converges globally; specify the actual step rule and prove or refute it.
  Remaining: Specify the actual Newton step and prove or refute global convergence. The source general-polar log-convexity argument is refuted; the proved left-exponential correction alone does not establish this algorithmic guarantee.
- **N.perturbation.radius** (unproved; PDF p7 Remark 3.13): The perturbative expansions have a computable convergence radius controlled as claimed by T*T conditioning.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.entropy.volume** (unproved; PDF p8 Theorem 4.1): Orbit entropy is log vol U(n) plus one half log det_R(T*T on u(n)).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.complexification.det** (partially_proved; PDF p8 Theorem 4.2): T*T preserves u(n), and its real determinant there equals its complex determinant on gl(n,C).
  Remaining: Prove equality of the real determinant on the skew-Hermitian form and complex determinant on its complexification.
- **N.ricci.schur** (unproved; PDF p8 Theorem 4.3): The adapted-frame Gram determinant factors as det_R(T*T) det(g), giving the stated Ricci-form identity.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.discriminant.metric** (unproved; PDF p8 Proposition 4.4): det(g) is asymptotic to a nonzero multiple of |Delta|².
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.discriminant.orbit** (unproved; PDF p8 Proposition 4.4): det_R(T*T) tends to sigma_1+sigma_2, a nonzero limit, as asserted in the notes.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.hankel.spectral** (unproved; PDF p9 Theorem 5.2): Hankel entries factor as sum e(lambda_i) R_i e(lambda_i)^T; derivatives have the displayed pole and residue terms.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.hankel.rank** (unproved; PDF p9 Theorem 5.2 discussion): The pole-indexed Hankel updates have the claimed rank at most two; audit port dimensions and residue-derivative terms.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.flow.gramians** (unproved; PDF p9 Theorem 5.3 discussion): Forward and dual Gramians obey the same gauge sandwich evolution.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.flow.closure** (unproved; PDF p10 Theorem 5.5): The learning dynamics close on (lambda,R); Gamma is determined by the balancing problem rather than independent ODE data.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.flow.conformal** (unproved; PDF p10 Theorem 5.6): The two displayed pole/residue flow formulas hold, including the coupling denominator and loss derivative conventions.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.stress** (unproved; PDF p10 §6.1): The energy derivative Sigma is Hermitian and its vanishing is equivalent to star.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.stress.split** (unproved; PDF p10 Theorem 6.1): Diagonal and torus balance reduce to |t_i|=1; the off-diagonal conditions supply the remaining obstruction.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.stress.linear** (unproved; PDF pp10-11 Theorem 6.2): The linearized optimal shear is (Psi_c12-Psi_b12)/(|Delta|²+sigma_1+sigma_2), with the displayed quadratic energy expansion.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.dictionary.elastic** (unproved; PDF p11 Remark 6.3): The operator splits as ground spring 2I plus shear layer 2L_Phi; formulate exact operator content separately from analogy.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.dictionary.gaussian** (unproved; PDF p11 Remark 6.5): Gamma is the stated Gaussian precision and K has the stated likelihood interpretation.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.dictionary.legendre** (unproved; PDF p11 Remark 6.5): Psi is a Legendre transform; g=Hess(Psi) and Hess(K)=T*T are mutually inverse Fisher metrics as claimed; audit dimensions and real/complex Hessians.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.learning.multipliers** (unproved; PDF p11 Theorem 6.6): The constrained balancing stationarity expressions agree in form with the data-fit gradient after replacing residuals by multipliers.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.conformal.criterion** (unproved; PDF p11 Theorem 7.1): Balance iff normalized port Grams agree; for SISO iff residues have a common phase.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.conformal.energy** (unproved; PDF p11 Proposition 7.2): Minimum energy=sum_i(|lambda_i|²+2‖R_i‖_F).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.circulant** (unproved; PDF p12 Theorem 7.3): The Laplacian is DFT-diagonal with eigenvalues 2+(sigma/r²)m(n-m), m=0,...,n-1.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.duality.transfer** (partially_proved; PDF p12 Remark 8.4): D sends H(z) to H(conj(z))ᴴ, and preserves a real-coefficient SISO fiber.
  Remaining: Use the now-proved rational-transfer evaluation and Markov bridges to establish the rational duality identities and the real-coefficient SISO fiber corollary.
- **N.duality.minimum** (unproved; PDF p13 Corollary 8.5): Pstar(Dv)=Pstar(v)^-1 and minimum energies agree.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.duality.metricentropy** (unproved; PDF p13 Corollary 8.7): Duality preserves quotient metric and entropy.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.duality.gram** (unproved; PDF p13 Theorem 8.8): Dual eigenvalues are conjugate and Gamma_dual=Gamma^-1.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.duality.inversion** (unproved; PDF p14 Theorem 8.9): Inversion is a symmetric-space isometry and K_Dv(P^-1)=K_v(P), intertwining the Riemannian gradient trajectories.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.duality.geodesic** (unproved; PDF p14 Theorem 8.9): The claimed identification of gradient trajectories with one geodesic traversed in opposite directions holds; audit the distinction.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **N.duality.persymmetry** (unproved; PDF p14 Remark 8.10): P0 Pstar P0=Pstar^-1, and the stated fixed-point characterization holds.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.n2.gram** (unproved; RESULTS.md:64-77): The displayed Gamma is positive definite, realizes the given transfer data, has mu=0, and globally minimizes energy.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.n2.quartic** (partially_proved; RESULTS.md:72): The scalar root equation gives the stated quartic in exp(tau) and a radical expression selecting the correct root.
  Remaining: The exact quartic equivalence is proved. Prove the radical construction and admissible-root reconstruction/selection.
- **R.n2.energy** (partially_proved; RESULTS.md:74-77): The displayed minimum-energy expression holds, with a justified continuous boundary formulation.
  Remaining: The reduced scalar energy has the unique global minimum at the root. Identify this scalar reduction with the original matrix problem, relate h,beta to residue data, and prove the asserted boundary/limit identities.
- **R.n2.limits** (unproved; RESULTS.md:79-81): As separation tends to infinity tau→0 and excess energy→2P; as separation→0 excess energy→2|R1+R2|; common-phase residues give tau=0.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.n2.geometry** (unproved; RESULTS.md:83-87; NOTEBOOK.md:55-56): The normal and Cauchy–Schwarz loci are geodesics, the distance and optimized-energy identities hold, and the balanced point lies on their common perpendicular.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.coninvolution** (unproved; RESULTS.md:100-103): J=Gamma_star diag(R)^-1 satisfies J conj(J)=I.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.gram.exponential** (unproved; RESULTS.md:100-112): Gamma_star=diag(conj(sqrt(R))) exp(iK) diag(sqrt(R)) for real skew K.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.gram.determinant** (unproved; RESULTS.md:101-103): det Gamma_star=product |R_i| independently of poles.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.reduced.energy** (unproved; RESULTS.md:105-112): The reduced energy is sum|lambda|²+lambdaᴴ(E∘E-I)lambda+2psiᴴEpsi and its minimum equals the full orbit minimum.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.reduced.geometry** (unproved; RESULTS.md:111-112): The slice is a totally geodesic copy of SO(n,C)/SO(n), of real dimension n(n-1)/2.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.symmetric.training** (unproved; RESULTS.md:114-115; NOTEBOOK.md:162): The symmetric locus is invariant under gradient flow and the stated gradient descent update.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.fiedler** (unproved; RESULTS.md:117-118; NOTEBOOK.md:57): The pole energy equals lambdaᴴ(Gamma∘Gamma^(-T)-I)lambda; the Hadamard matrix minus I is positive semidefinite and has zero row sums.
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
- **R.metric.parity** (unproved; RESULTS.md:141-148): Lifts are transpose-even and T(sym) is odd, so only T(so) contributes to horizontal projection.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.metric.formula** (unproved; RESULTS.md:144-148): The stated lift Gram formula and Schur correction equal the quotient metric.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.metric.n2** (unproved; RESULTS.md:146-149): The correction has rank one and the resulting explicit formula agrees with the full quotient metric.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.cayley** (unproved; scripts/op1_galois.py:3-48; RESULTS.md:151-159): The rational Cayley energy and saturated derivative equations represent the intended critical locus, with all chart restrictions justified.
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
- **R.brockett.identity** (unproved; RESULTS.md:162-166): The Hadamard-square energy equals tr(D_u E D_v E^T)+tr(b^T E), with the specified rank-one weights.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.brockett.genericlinear** (unproved; RESULTS.md:168-179): Replacing the linear term by a generic matrix preserves the critical count in the claimed dimensions; audit any all-n extrapolation.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.weight.counts** (unproved; RESULTS.md:170-176): The table counts 24,224,40,960 and 16 hold for the stated families.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.brockett.permutations** (unproved; RESULTS.md:181-182,235-237): Critical points on SO(n,C) are exactly the 2^(n-1)n! signed permutation matrices and are nondegenerate.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.decomposition** (unproved; RESULTS.md:183-187,230-237): Critical branches split into one per signed permutation and branches escaping to infinity, giving d_n=2^(n-1)n!+e_n.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.rank** (unproved; RESULTS.md:198-204; NOTEBOOK.md:88-89): Every normalized limiting direction has the claimed rank-one isotropic form; reconcile the notebook's rank-one-or-two observations at n=5.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.strata** (unproved; RESULTS.md:192-204): The finite/exponent-three/exponent-two counts are (192,32,0) and (1920,1024,256).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.critical** (unproved; RESULTS.md:213): The tangent criticality condition is E^T G symmetric, equivalently the stated commutator equation, and also G E^T symmetric.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.spectralbound** (unproved; RESULTS.md:214-217): For Y=E^T D_u E, fixed spectrum and small off-diagonal part imply ‖Y‖≤C(epsilon‖E‖+1), including the needed Gershgorin component-counting result.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.moments** (unproved; RESULTS.md:206-220): Both families of normalized weighted moments vanish for k=0,1,2; establish the precise higher-moment estimate and exponent hypotheses.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.interpolation** (unproved; RESULTS.md:231-233): Lagrange interpolation gives ‖E‖²≤C(epsilon‖E‖+1)^(n-1).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.rate** (unproved; RESULTS.md:224-233): No escapes exist for n≤3; for n≥4 the stated lower growth bound holds.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.count** (unproved; RESULTS.md:230-237): The degeneration argument gives d2=4 and d3=24, including the global justification of the branch count.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.vandermonde** (unproved; RESULTS.md:239-244): Directions are projectively among the 64 rank-one pairs formed from Vandermonde-kernel sign classes; account for normalization and scaling.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.escape.parity** (unproved; RESULTS.md:244; NOTEBOOK.md:94,98): Each admissible direction carries exactly one escaping branch; the determinant component matches sign parity, giving 32 branches on SO(4).
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.generic.finite** (unproved; RESULTS.md:267-280): No solutions escape in the asserted dimensions and limits decompose into matched full blocks.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.generic.no2** (unproved; RESULTS.md:269-270): There is no full two-by-two critical block.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.generic.partitions** (unproved; RESULTS.md:271-280): The set-partition formula for 2g_n holds, with C1=2,C2=0,C3=32,C4=512,C5=59392 and g5=57216 in the asserted cases.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.entropy.symmetric** (unproved; RESULTS.md:288-301; NOTEBOOK.md:166): The symmetric-block determinant is 2^n product |R_i| times |V(lambda)|².
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.hankel.det** (unproved; RESULTS.md:290-292): det Hankel=(product R_i) times Vandermonde squared, with the convention's sign accounted for.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.entropy.factor** (unproved; RESULTS.md:303-309): Entropy splits into the stated constant, Hankel logarithm, and half log det(so block); the Hankel term is pluriharmonic off its zeros.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.entropy.hessian** (unproved; RESULTS.md:308-309; NOTEBOOK.md:67,166): The remaining Gram block agrees with the reduced-energy Hessian with the correct normalization and coordinate transport.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.entropy.n2** (unproved; RESULTS.md:311-316): The so(2) eigenvalue and full entropy equal the displayed Omega and determinant formulas.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.frame.siso** (unproved; RESULTS.md:320-329): The orbit/lift frame has squared determinant |V|^4 and det_C(T*T) det(h)=|V|^4.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.frame.mimo** (unproved; RESULTS.md:320-328): The stated identical determinant formula holds in the claimed MIMO coordinates; audit coordinate Jacobians and frame dimension.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.ricci** (unproved; RESULTS.md:331-334): Ric(g)=2i ∂∂bar S and the stated volume density follows; connect matrices to the actual Kahler geometry.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **R.ricci.mimo** (unproved; RESULTS.md:320-332): The corresponding Ricci identity holds with all coordinate/Jacobian factors justified.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.markov.forward** (partially_proved; scripts/scale_banded.py:1-125; scripts/scale_sym.py:1-115): Forward recurrence computes C A^k B exactly in exact arithmetic.
  Remaining: Connect the packed tridiagonal matvec implementation and finite array loop indexing to the proved matrix recurrence, including boundary and horizon cases.
- **A.markov.adjoint** (unproved; scripts/scale_banded.py:1-125; scripts/scale_sym.py:1-115): The reverse costate recurrence computes the correct real gradient or Wirtinger half-gradient as specified, including band projection.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.markov.jvp** (partially_proved; scripts/scale_gn.py:1-91): The jvp recurrence is the derivative of the Markov map and the vjp is its complex adjoint.
  Remaining: Complete the complex Frechet-Jacobian representation, the reverse costate/complex-adjoint proof, and the packed-band and finite-loop bridges to scale_gn.py.
- **A.gaussnewton** (unproved; scripts/scale_gn.py:35-67): The normal operator is JᴴJ+lambda I, is positive definite, and the stated CG recurrence computes its iterates under nonzero-denominator conditions.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.cm.gradient** (unproved; scripts/scale_cm.py:1-62): The chain-rule gradient agrees with the derivative of the composed Markov loss.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.symmetric.gradient** (unproved; scripts/scale_sym.py:1-115): Transpose symmetry supplies the stated backward vectors and the parameter-gradient formulas.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.cost** (unproved; RESULTS.md:352-374; PDF p17 A.4): Establish the actual operation counts for banded forward/adjoint/JVP passes, CG, and dense/truncated Hankel SVD; distinguish O(nK) from O(n) when K=2n.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.transient** (unproved; NOTEBOOK.md:174; scripts/scale_banded.py): The claimed transient bound e^3 and the Gershgorin-stable initialization bound hold for the implemented normalization.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.naturalgradient** (partially_proved; NOTEBOOK.md:172; RESULTS.md:54,348-349): The Euclidean gradient already induces the quotient natural gradient; audit extrapolations to finite steps and proposed preconditioners.
  Remaining: Finish the audit of the broader plain-gradient-descent wording in RESULTS.md:54,348-349, including the band-restricted optimizer and any precise discrete quotient update/retraction identification. Finite Euler preservation of balance is now refuted, even for arbitrarily small loss-decreasing minimal SISO steps; that fact alone does not compare all possible quotient retractions or discrete algorithms. Also resolve the stronger NOTEBOOK.md:172 sentence that a genuinely different method needs a loss-dependent preconditioner: the proved vanishing of gauge-only corrections does not rule out a fixed positive operator acting nontrivially on horizontal directions. No universal preconditioner-necessity claim is counted as proved.
- **A.invariants** (unproved; RESULTS.md:387-388; scripts/t2_conserved.py:1-82): Every conserved polynomial of degree at most four is a polynomial in the four real moment entries; dimensions 4,4,14 exclude the constant term.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **A.hokalman** (unproved; scripts/scale_hk.py:1-44; PDF p15 A.1): The truncated shift-invariance construction recovers a realization up to gauge in the noiseless exact-rank case; preserve empirical noisy claims separately.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **E.rejectedcounts** (unproved; RESULTS.md:30-32,154,277-278; NOTEBOOK.md:79,86-87,91,96): Certify mathematical refutations of d4=192, d6=70144 or 73382, g5=53248 or 31616, and the asserted power-of-two pattern using exact witnesses; preserve original conjecture provenance.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **E.pairwisefailure** (unproved; RESULTS.md:389; NOTEBOOK.md:58): Certify that assembling order-two pair solutions need not give the balanced Gram matrix; prove the claimed first-order agreement under explicit perturbation assumptions.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **E.torusinsufficient** (unproved; NOTEBOOK.md:60; scripts/t1_g8_torus.py): Certify a counterexample to det Gamma=product |R| following from torus stationarity alone.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
- **E.nonreciprocal** (unproved; NOTEBOOK.md:78; scripts/t1_boundary.py): No unitary intertwiner can identify the realization with its transpose in the asserted sense.
  Remaining: Precisely formalize and prove or refute this source claim; discharge all listed dependencies.
