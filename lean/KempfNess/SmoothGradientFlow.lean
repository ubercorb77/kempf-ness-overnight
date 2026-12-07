import KempfNess.TransposeGradients
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Smooth Frobenius gradients and uniqueness on bounded time intervals

The gradient is constructed from the actual derivative by the inverse of
the fixed positive Frobenius form. Its regularity is proved. The ODE
uniqueness lemma derives the required Lipschitz bound on a compact ball
containing both trajectories, so no global Lipschitz assumption is imposed.
-/

namespace KempfNess

open scoped Topology Matrix.Norms.Elementwise

theorem ode_unique_on_closed_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (V : E → E) (hV : ContDiff ℝ 1 V)
    (f g : ℝ → E) (a b : ℝ)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (V (f t)) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (V (g t)) t)
    (heq : f a = g a ∨ f b = g b) : Set.EqOn f g (Set.Icc a b) := by
  have hfc := HasDerivAt.continuousOn hf
  have hgc := HasDerivAt.continuousOn hg
  obtain ⟨Rf, hRf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨Rg, hRg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  let S := Metric.closedBall (0 : E) (max Rf Rg)
  have hfs (t : ℝ) (ht : t ∈ Set.Icc a b) : f t ∈ S := by
    change dist (f t) 0 ≤ max Rf Rg
    rw [dist_zero_right]
    exact (hRf t ht).trans (le_max_left _ _)
  have hgs (t : ℝ) (ht : t ∈ Set.Icc a b) : g t ∈ S := by
    change dist (g t) 0 ≤ max Rf Rg
    rw [dist_zero_right]
    exact (hRg t ht).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (max Rf Rg)).exists_bound_of_continuousOn
    (hV.continuous_fderiv (by norm_num)).continuousOn
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith K V S := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hV.differentiable (by norm_num) x) _ (convex_closedBall (0 : E) _)
    intro x hx
    change ‖fderiv ℝ V x‖ ≤ max C 0
    exact (hC x hx).trans (le_max_left _ _)
  rcases heq with ha | hb
  · exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hLip) hfc
      (fun t ht => (hf t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hfs t (Set.Ico_subset_Icc_self ht)) hgc
      (fun t ht => (hg t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hgs t (Set.Ico_subset_Icc_self ht)) ha
  · exact ODE_solution_unique_of_mem_Icc_left (fun _ _ => hLip) hfc
      (fun t ht => (hf t (Set.Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hfs t (Set.Ioc_subset_Icc_self ht)) hgc
      (fun t ht => (hg t (Set.Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hgs t (Set.Ioc_subset_Icc_self ht)) hb

namespace Realization

noncomputable def ambientGradientLinear (n m p : ℕ) :
    (Ambient n m p →L[ℝ] ℝ) →ₗ[ℝ] Ambient n m p where
  toFun ℓ := metricDualVector (ambientRealPairing n m p) ambientRealPairing_pos ℓ
  map_add' ℓ r := (positiveFormDualEquiv (ambientRealPairing n m p)
    ambientRealPairing_pos).symm.map_add ℓ.toLinearMap r.toLinearMap
  map_smul' a ℓ := (positiveFormDualEquiv (ambientRealPairing n m p)
    ambientRealPairing_pos).symm.map_smul a ℓ.toLinearMap

noncomputable def ambientGradientOperator (n m p : ℕ) :
    (Ambient n m p →L[ℝ] ℝ) →L[ℝ] Ambient n m p :=
  (ambientGradientLinear n m p).toContinuousLinearMap

noncomputable def gradientCoordinates {n m p : ℕ} (L : Ambient n m p → ℝ)
    (x : Ambient n m p) : Ambient n m p :=
  ambientGradientOperator n m p (fderiv ℝ L x)

theorem gradientCoordinates_spec {n m p : ℕ} (L : Ambient n m p → ℝ)
    (x y : Ambient n m p) :
    ambientRealPairing n m p (gradientCoordinates L x) y = fderiv ℝ L x y :=
  metricDualVector_spec (ambientRealPairing n m p) ambientRealPairing_pos _ y

theorem gradientCoordinates_isGradient {n m p : ℕ} (L : Ambient n m p → ℝ)
    (x : Ambient n m p) (hx : DifferentiableAt ℝ L x) :
    IsFrobeniusGradient L ((coordinateEquiv n m p).symm x)
      ((coordinateEquiv n m p).symm (gradientCoordinates L x)) := by
  refine ⟨hx, ?_⟩
  intro w
  rw [← ambientRealPairing_apply]
  exact (gradientCoordinates_spec L x w.coordinates).symm

theorem gradientCoordinates_contDiff {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : ContDiff ℝ ⊤ L) : ContDiff ℝ 1 (gradientCoordinates L) := by
  have h2 : ContDiff ℝ (1 + 1) L := hL.of_le (by simp)
  exact (ambientGradientOperator n m p).contDiff.comp (contDiff_succ_iff_fderiv.mp h2).2.2

theorem gradientCoordinates_transpose {n q : ℕ} (L : Ambient n q q → ℝ)
    (hL : TransposeInvariant L) (hD : Differentiable ℝ L) (x : Ambient n q q) :
    transposeOperator n q q (gradientCoordinates L x) =
      gradientCoordinates L (transposeOperator n q q x) := by
  have h := ((gradientCoordinates_isGradient L x (hD x)).transpose hL).unique
    (gradientCoordinates_isGradient L (transposeOperator n q q x) (hD _))
  exact congrArg coordinates h

noncomputable def descentField {n m p : ℕ} (L : Ambient n m p → ℝ) (x : Ambient n m p) :
    Ambient n m p := -gradientCoordinates L x

theorem descentField_contDiff {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : ContDiff ℝ ⊤ L) : ContDiff ℝ 1 (descentField L) :=
  (gradientCoordinates_contDiff L hL).neg

theorem descentField_transpose {n q : ℕ} (L : Ambient n q q → ℝ)
    (hL : TransposeInvariant L) (hD : Differentiable ℝ L) (x : Ambient n q q) :
    transposeOperator n q q (descentField L x) = descentField L (transposeOperator n q q x) := by
  rw [descentField, map_neg, gradientCoordinates_transpose L hL hD, descentField]

theorem transpose_gradient_flow_closed_interval {n q : ℕ} (L : Ambient n q q → ℝ)
    (hL : TransposeInvariant L) (hS : ContDiff ℝ ⊤ L)
    (v : ℝ → KempfNess.Realization n q q) (a b : ℝ)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (v s).coordinates)
      (descentField L (v t).coordinates) t)
    (hinit : (v a).transpose = v a ∨ (v b).transpose = v b) :
    ∀ t ∈ Set.Icc a b, (v t).transpose = v t := by
  let T := (transposeOperator n q q).restrictScalars ℝ
  have ht : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (v s).transpose.coordinates)
      (descentField L (v t).transpose.coordinates) t := by
    intro t hmem
    have hd := T.hasFDerivAt.comp_hasDerivAt t (hv t hmem)
    change HasDerivAt (fun s => (v s).transpose.coordinates)
      (transposeOperator n q q (descentField L (v t).coordinates)) t at hd
    simpa only [descentField_transpose L hL (hS.differentiable (by simp)),
      transposeOperator_coordinates] using hd
  have heq : (v a).transpose.coordinates = (v a).coordinates ∨
      (v b).transpose.coordinates = (v b).coordinates :=
    hinit.imp (congrArg coordinates) (congrArg coordinates)
  have h := ode_unique_on_closed_interval (descentField L) (descentField_contDiff L hS)
    (fun s => (v s).transpose.coordinates) (fun s => (v s).coordinates) a b ht hv heq
  intro t hmem
  exact (coordinateEquiv n q q).injective (h hmem)

theorem transpose_gradient_flow_convex {n q : ℕ} (L : Ambient n q q → ℝ)
    (hL : TransposeInvariant L) (hS : ContDiff ℝ ⊤ L)
    (v : ℝ → KempfNess.Realization n q q) (I : Set ℝ) (hI : Convex ℝ I)
    (hv : ∀ t ∈ I, HasDerivAt (fun s => (v s).coordinates)
      (descentField L (v t).coordinates) t)
    (a : ℝ) (ha : a ∈ I) (hinit : (v a).transpose = v a) :
    ∀ t ∈ I, (v t).transpose = v t := by
  intro t ht
  rcases le_total a t with hat | hta
  · exact transpose_gradient_flow_closed_interval L hL hS v a t
      (fun s hs => hv s (hI.ordConnected.out ha ht hs)) (Or.inl hinit) t ⟨hat, le_rfl⟩
  · exact transpose_gradient_flow_closed_interval L hL hS v t a
      (fun s hs => hv s (hI.ordConnected.out ht ha hs)) (Or.inr hinit) t ⟨le_rfl, hta⟩

end Realization
end KempfNess
