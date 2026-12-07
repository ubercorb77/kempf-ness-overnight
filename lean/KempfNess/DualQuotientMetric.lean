import KempfNess.DualQuotient

/-!
# The native derivative of duality preserves the quotient Riemannian metric

Reference notes Corollary 8.7; the volume interpretation remains a separate obligation.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem minimalDual_mfderiv {n m p : ℕ} (v : MinimalLocus n m p) :
    mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, Ambient n p m)) minimalDual v =
      (dualCoordinatesEquiv n m p).toContinuousLinearMap := by
  have hl := mfderiv_comp v
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Ambient n p m)) (n := ⊤)
      (U := minimalOpenSet n p m)).mdifferentiableAt (by simp))
    ((minimalDual_contMDiff n m p).mdifferentiableAt (by simp))
  have hr := mfderiv_comp v
    ((show ContMDiff (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, Ambient n p m)) ⊤
      (dualCoordinatesEquiv n m p) from (dualCoordinatesEquiv n m p).contDiff.contMDiff).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Ambient n m p)) (n := ⊤)
      (U := minimalOpenSet n m p)).mdifferentiableAt (by simp))
  have hd : mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, Ambient n p m))
      (dualCoordinatesEquiv n m p) v.val = (dualCoordinatesEquiv n m p).toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact (dualCoordinatesEquiv n m p).toContinuousLinearMap.hasFDerivAt.fderiv
  have hx := hl.symm.trans hr
  rw [openInclusion_mfderiv, openInclusion_mfderiv, hd] at hx
  apply ContinuousLinearMap.ext
  intro ξ
  exact congrArg (fun L : Ambient n m p →L[ℝ] Ambient n p m => L ξ) hx

noncomputable def quotientDualDerivative {n m p : ℕ} (q : TransferQuotient n m p) :
    TransferModel n m p →L[ℝ] TransferModel n p m :=
  mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n p m)) quotientDual q

theorem quotientDualDerivative_projection {n m p : ℕ} (v : MinimalLocus n m p) :
    (quotientDualDerivative (transferQuotientMk v)).comp
      ((quotientDerivative v).restrictScalars ℝ) =
    ((quotientDerivative (minimalDual v)).restrictScalars ℝ).comp
      (dualCoordinatesEquiv n m p).toContinuousLinearMap := by
  have hl := mfderiv_comp v
    ((quotientDual_contMDiff n m p).mdifferentiableAt (by simp))
    ((transferQuotientMk_real_contMDiff n m p).mdifferentiableAt (by simp))
  have hr := mfderiv_comp v
    ((transferQuotientMk_real_contMDiff n p m).mdifferentiableAt (by simp))
    ((minimalDual_contMDiff n m p).mdifferentiableAt (by simp))
  have he : (@quotientDual n m p) ∘ transferQuotientMk = transferQuotientMk ∘ minimalDual := rfl
  rw [he, hr, transferQuotientMk_real_mfderiv, transferQuotientMk_real_mfderiv,
    minimalDual_mfderiv] at hl
  exact hl.symm

theorem quotientDualDerivative_projection_apply {n m p : ℕ} (v : MinimalLocus n m p)
    (w : KempfNess.Realization n m p) :
    quotientDualDerivative (transferQuotientMk v) (quotientDerivative v w.coordinates) =
      quotientDerivative (minimalDual v) w.dual.coordinates :=
  congrArg (fun L : Ambient n m p →L[ℝ] TransferModel n p m => L w.coordinates)
    (quotientDualDerivative_projection v)

theorem quotientHorizontalLift_dual {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TransferModel n m p) :
    quotientHorizontalLift (minimalDual v) (quotientDualDerivative (transferQuotientMk v) ξ) =
      (quotientHorizontalLift v ξ).dual := by
  apply quotientHorizontalLift_eq_of_lift
  · have he := quotientDualDerivative_projection_apply v (quotientHorizontalLift v ξ)
    rw [(quotientHorizontalLift_spec v ξ).1] at he
    exact he.symm
  · change (minimalRealization v).dual.orbitAdjoint (quotientHorizontalLift v ξ).dual = 0
    exact (orbitAdjoint_dual_zero_iff _ _).mpr (quotientHorizontalLift_spec v ξ).2

theorem quotientRealPairing_dual {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ η : TransferModel n m p) :
    quotientRealPairing (minimalDual v)
      (quotientDualDerivative (transferQuotientMk v) ξ)
      (quotientDualDerivative (transferQuotientMk v) η) = quotientRealPairing v ξ η := by
  rw [quotientRealPairing_apply, quotientRealPairing_apply, quotientHorizontalLift_dual,
    quotientHorizontalLift_dual, frobenius_dual]
  rfl

noncomputable def balancedDual {n m p : ℕ} (v : BalancedLocus n m p) : BalancedLocus n p m :=
  ⟨dualCoordinatesEquiv n m p v.val,
    (minimal_dual_iff (balancedRealization v)).mpr v.property.1,
    (momentZero_dual_iff (balancedRealization v)).mpr v.property.2⟩

theorem quotientDual_balancedProjection {n m p : ℕ} (v : BalancedLocus n m p) :
    quotientDual (balancedProjection v) = balancedProjection (balancedDual v) := rfl

theorem quotientRiemannianMetric_dual {n m p : ℕ} (q : TransferQuotient n m p)
    (ξ η : TangentSpace (𝓘(ℝ, TransferModel n m p)) q) :
    (quotientRiemannianMetric n p m).inner (quotientDual q)
      (quotientDualDerivative q ξ) (quotientDualDerivative q η) =
    (quotientRiemannianMetric n m p).inner q ξ η := by
  obtain ⟨v, rfl⟩ := balancedProjection_surjective n m p q
  change quotientMetricForm (quotientDual (balancedProjection v))
    (quotientDualDerivative (balancedProjection v) ξ)
    (quotientDualDerivative (balancedProjection v) η) = quotientMetricForm (balancedProjection v) ξ η
  rw [quotientDual_balancedProjection, quotientMetricForm_eq_balanced, quotientMetricForm_eq_balanced]
  exact quotientRealPairing_dual (balancedToMinimal v) ξ η

end KempfNess.Realization
