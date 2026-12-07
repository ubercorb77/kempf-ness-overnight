import KempfNess.RiemannianSubmersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-! The native smooth horizontal projector supplies local constant-rank frames. -/

namespace KempfNess.Realization

open Bundle
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable abbrev HorizontalFiber {n m p : ℕ} (v : BalancedLocus n m p) : Type :=
  ↥(quotientHorizontalSpace (balancedToMinimal v))

noncomputable def horizontalBundleProjection {n m p : ℕ} (v : BalancedLocus n m p) :
    Ambient n m p →L[ℝ] Ambient n m p :=
  ((quotientHorizontalLiftCLM (balancedToMinimal v)).comp
    (quotientDerivative (balancedToMinimal v))).restrictScalars ℝ

theorem horizontalBundleProjection_apply {n m p : ℕ} (v : BalancedLocus n m p)
    (x : Ambient n m p) :
    horizontalBundleProjection v x = horizontalCoordinates v.val x := by
  change (quotientHorizontalLift (balancedToMinimal v)
    (quotientDerivative (balancedToMinimal v) x)).coordinates = _
  exact (congrArg coordinates (quotientHorizontalLift_eq_projection (balancedToMinimal v)
    ((coordinateEquiv n m p).symm x))).trans
      (horizontalCoordinates_eq_projection (balancedRealization v)
        ((coordinateEquiv n m p).symm x) v.property.1.1).symm

theorem horizontalBundleProjection_mem {n m p : ℕ} (v : BalancedLocus n m p)
    (x : Ambient n m p) : horizontalBundleProjection v x ∈
      quotientHorizontalSpace (balancedToMinimal v) :=
  (quotientHorizontalLift_spec (balancedToMinimal v)
    (quotientDerivative (balancedToMinimal v) x)).2

theorem horizontalBundleProjection_fixes {n m p : ℕ} (v : BalancedLocus n m p)
    (x : HorizontalFiber v) : horizontalBundleProjection v x.val = x.val := by
  change (quotientHorizontalLift (balancedToMinimal v)
    (quotientDerivative (balancedToMinimal v) x.val)).coordinates = x.val
  exact congrArg coordinates (quotientHorizontalLift_eq_of_lift (balancedToMinimal v) _
    ((coordinateEquiv n m p).symm x.val) rfl x.property)

theorem horizontalBundleProjection_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p))
      (𝓘(ℝ, Ambient n m p →L[ℝ] Ambient n m p)) ⊤
      (@horizontalBundleProjection n m p) := by
  intro v
  apply contMDiffAt_clm_of_apply (𝓘(ℝ, BalancedModel n m p))
  intro x
  have h := horizontalCoordinates_contMDiff (𝓘(ℝ, BalancedModel n m p))
    (fun v : BalancedLocus n m p => v.val) (fun _ => x)
    (balanced_inclusion_contMDiff n m p) contMDiff_const (fun v => v.property.1.1)
  simpa only [horizontalBundleProjection_apply] using h.contMDiffAt (x := v)

noncomputable def horizontalBundleReferenceLift {n m p : ℕ} (v : BalancedLocus n m p) :
    TransferModel n m p →L[ℝ] Ambient n m p :=
  (quotientHorizontalLiftCLM (balancedToMinimal v)).restrictScalars ℝ

noncomputable def horizontalBundleReferenceCoordinate {n m p : ℕ} (v : BalancedLocus n m p) :
    Ambient n m p →L[ℝ] TransferModel n m p :=
  (quotientDerivative (balancedToMinimal v)).restrictScalars ℝ

theorem horizontalBundleReference_leftInverse {n m p : ℕ} (v : BalancedLocus n m p)
    (x : TransferModel n m p) :
    horizontalBundleReferenceCoordinate v (horizontalBundleReferenceLift v x) = x :=
  (quotientHorizontalLift_spec (balancedToMinimal v) x).1

noncomputable def horizontalBundleFrame {n m p : ℕ} (v₀ v : BalancedLocus n m p) :
    TransferModel n m p →L[ℝ] Ambient n m p :=
  (horizontalBundleProjection v).comp (horizontalBundleReferenceLift v₀)

noncomputable def horizontalBundleFramePair {n m p : ℕ} (v₀ v : BalancedLocus n m p) :
    TransferModel n m p →L[ℝ] TransferModel n m p :=
  (horizontalBundleReferenceCoordinate v₀).comp (horizontalBundleFrame v₀ v)

theorem horizontalBundleFrame_contMDiff {n m p : ℕ} (v₀ : BalancedLocus n m p) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p))
      (𝓘(ℝ, TransferModel n m p →L[ℝ] Ambient n m p)) ⊤ (horizontalBundleFrame v₀) :=
  (horizontalBundleProjection_contMDiff n m p).clm_comp contMDiff_const

theorem horizontalBundleFramePair_contMDiff {n m p : ℕ} (v₀ : BalancedLocus n m p) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p))
      (𝓘(ℝ, TransferModel n m p →L[ℝ] TransferModel n m p)) ⊤ (horizontalBundleFramePair v₀) :=
  contMDiff_const.clm_comp (horizontalBundleFrame_contMDiff v₀)

theorem horizontalBundleFramePair_self {n m p : ℕ} (v : BalancedLocus n m p) :
    horizontalBundleFramePair v v = ContinuousLinearMap.id ℝ (TransferModel n m p) := by
  apply ContinuousLinearMap.ext
  intro x
  change horizontalBundleReferenceCoordinate v
    (horizontalBundleProjection v (horizontalBundleReferenceLift v x)) = x
  rw [horizontalBundleProjection_fixes v
    ⟨horizontalBundleReferenceLift v x, (quotientHorizontalLift_spec (balancedToMinimal v) x).2⟩]
  exact horizontalBundleReference_leftInverse v x

end KempfNess.Realization
