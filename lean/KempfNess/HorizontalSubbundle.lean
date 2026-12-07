import KempfNess.HorizontalPullbackInverse
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The horizontal subbundle splits the balanced tangent bundle and is diffeomorphic to the quotient tangent pullback. -/

namespace KempfNess.Realization

open Bundle Topology
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def horizontalPullbackDiffeomorph (n m p : ℕ) :
    Diffeomorph ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      (HorizontalTotalSpace n m p) (HorizontalQuotientPullbackTotal n m p) ⊤ where
  toEquiv := horizontalPullbackEquiv n m p
  contMDiff_toFun := horizontalToPullback_contMDiff n m p
  contMDiff_invFun := horizontalFromPullback_contMDiff n m p

theorem horizontalPullbackDiffeomorph_fiber {n m p : ℕ} (v : BalancedLocus n m p)
    (x : HorizontalFiber v) :
    horizontalPullbackDiffeomorph n m p (TotalSpace.mk v x) =
      TotalSpace.mk v (horizontalPullbackFiberEquiv v x) := rfl

theorem horizontalFiber_real_finrank {n m p : ℕ} (v : BalancedLocus n m p) :
    Module.finrank ℝ (HorizontalFiber v) = 2 * n * (m + p) :=
  (horizontalPullbackFiberEquiv v).toLinearEquiv.finrank_eq.trans (transferModel_finrank_real n m p)

noncomputable def horizontalBalancedProjectionCLM {n m p : ℕ} (v : BalancedLocus n m p) :
    TangentSpace (𝓘(ℝ, BalancedModel n m p)) v →L[ℝ] HorizontalFiber v where
  toFun ξ := ⟨horizontalBundleProjection v (balancedInclusionDerivative v ξ),
    horizontalBundleProjection_mem v _⟩
  map_add' ξ η := Subtype.ext
    (((horizontalBundleProjection v).comp (balancedInclusionDerivative v)).map_add ξ η)
  map_smul' a ξ := Subtype.ext
    (((horizontalBundleProjection v).comp (balancedInclusionDerivative v)).map_smul a ξ)
  cont := ((horizontalBundleProjection v).continuous.comp
    (balancedInclusionDerivative v).continuous).subtype_mk _

theorem horizontalBalancedProjectionCLM_inclusion {n m p : ℕ} (v : BalancedLocus n m p)
    (x : HorizontalFiber v) :
    horizontalBalancedProjectionCLM v (horizontalToBalancedCLM v x) = x := by
  apply Subtype.ext
  change horizontalBundleProjection v
    (balancedInclusionDerivative v (horizontalToBalancedCLM v x)) = x.val
  rw [horizontalToBalancedCLM_coordinates]
  exact horizontalBundleProjection_fixes v x

theorem horizontalBalancedProjectionCLM_derivative {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    horizontalPullbackFiberEquiv v (horizontalBalancedProjectionCLM v ξ) =
      balancedProjectionDerivative v ξ := by
  rw [balancedProjectionDerivative_apply]
  exact (quotientHorizontalLift_spec (balancedToMinimal v)
    (quotientDerivative (balancedToMinimal v) (balancedInclusionDerivative v ξ))).1

theorem horizontalBalancedProjectionCLM_kernel {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    horizontalBalancedProjectionCLM v ξ = 0 ↔ balancedProjectionDerivative v ξ = 0 := by
  constructor
  · intro h
    rw [← horizontalBalancedProjectionCLM_derivative v ξ, h, map_zero]
  · intro h
    apply (horizontalPullbackFiberEquiv v).injective
    rw [horizontalBalancedProjectionCLM_derivative, h, map_zero]

theorem horizontalBalancedProjectionCLM_kernel_unitary {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    horizontalBalancedProjectionCLM v ξ = 0 ↔
      (balancedRealization v).IsUnitaryOrbitVelocity (balancedTangentVector v ξ) :=
  (horizontalBalancedProjectionCLM_kernel v ξ).trans
    (balancedProjectionDerivative_zero_iff_unitaryOrbitVelocity v ξ)

theorem horizontalToBalancedCLM_orthogonal {n m p : ℕ} (v : BalancedLocus n m p)
    (x : HorizontalFiber v) :
    ∀ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
      balancedProjectionDerivative v η = 0 →
        (balancedRiemannianMetric n m p).inner v η (horizontalToBalancedCLM v x) = 0 := by
  apply (balanced_horizontal_iff_metric_orthogonal_kernel v _).mp
  change (balancedRealization v).orbitAdjoint ((coordinateEquiv n m p).symm
    (balancedInclusionDerivative v (horizontalToBalancedCLM v x))) = 0
  rw [horizontalToBalancedCLM_coordinates]
  exact x.property

noncomputable def horizontalProjectBalanced {n m p : ℕ}
    (z : TangentBundle (𝓘(ℝ, BalancedModel n m p)) (BalancedLocus n m p)) :
    HorizontalTotalSpace n m p := ⟨z.proj, horizontalBalancedProjectionCLM z.proj z.2⟩

theorem horizontalProjectBalanced_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p)).tangent
      ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p))) ⊤
      (@horizontalProjectBalanced n m p) := by
  intro z
  apply (horizontalBundle_contMDiffAt_iff _).mpr
  have hp := Bundle.contMDiffAt_proj (IB := 𝓘(ℝ, BalancedModel n m p)) (n := ⊤)
    (TangentSpace (𝓘(ℝ, BalancedModel n m p)) (M := BalancedLocus n m p)) (p := z)
  exact ⟨hp, ((horizontalBundleProjection_contMDiff n m p).contMDiffAt.comp z hp).clm_apply
    (balancedTangentCoordinates_contMDiff n m p).contMDiffAt⟩

theorem horizontalProjectBalanced_inclusion {n m p : ℕ} (z : HorizontalTotalSpace n m p) :
    horizontalProjectBalanced (horizontalToBalanced z) = z := by
  change TotalSpace.mk z.proj
    (horizontalBalancedProjectionCLM z.proj (horizontalToBalancedCLM z.proj z.2)) = z
  rw [horizontalBalancedProjectionCLM_inclusion]

theorem horizontalToBalanced_mfderiv_injective {n m p : ℕ} (z : HorizontalTotalSpace n m p) :
    Function.Injective (mfderiv
      ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      (𝓘(ℝ, BalancedModel n m p)).tangent horizontalToBalanced z) := by
  have he : (@horizontalProjectBalanced n m p) ∘ horizontalToBalanced = id :=
    funext horizontalProjectBalanced_inclusion
  have hd := mfderiv_comp z
    ((horizontalProjectBalanced_contMDiff n m p).mdifferentiableAt (by simp))
    ((horizontalToBalanced_contMDiff n m p).mdifferentiableAt (by simp))
  rw [he, mfderiv_id] at hd
  intro x y h
  have hxy := congrArg (mfderiv (𝓘(ℝ, BalancedModel n m p)).tangent
    ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
    horizontalProjectBalanced (horizontalToBalanced z)) h
  simpa only [← ContinuousLinearMap.comp_apply, ← hd, ContinuousLinearMap.id_apply] using hxy

end KempfNess.Realization
