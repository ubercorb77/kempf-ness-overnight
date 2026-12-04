import KempfNess.QuotientLocalLift
import KempfNess.QuotientMetricForm
import KempfNess.SmoothBilinearField

/-!
# The smooth Riemannian metric on the original gauge quotient

Balanced-representative independence allows the globally defined bilinear
form to be computed in any smooth local balanced section. The horizontal
lift is smooth on the actual tangent bundle there. Testing on smooth vector
fields proves smoothness in the bundle of bilinear forms, so the result is
a bundled Riemannian metric, with the original quotient topology.
-/

namespace KempfNess.Realization

open Bundle Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem quotientMetricForm_vectorFields_contMDiffAt {n m p : ℕ}
    (q₀ : TransferQuotient n m p)
    (X Y : (q : TransferQuotient n m p) → TangentSpace (𝓘(ℝ, TransferModel n m p)) q)
    (hX : ContMDiffAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n m p)).tangent ⊤
      (fun q => TotalSpace.mk' (TransferModel n m p) q (X q)) q₀)
    (hY : ContMDiffAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n m p)).tangent ⊤
      (fun q => TotalSpace.mk' (TransferModel n m p) q (Y q)) q₀) :
    ContMDiffAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) ⊤
      (fun q => quotientMetricForm q (X q) (Y q)) q₀ := by
  let v := quotientBalancedRepresentative q₀
  have hq₀ : q₀ ∈ balancedSectionDomain v := by
    have h := (balancedSection_spec v).1
    rwa [quotientBalancedRepresentative_spec q₀] at h
  have hx := (balancedSectionFunction_horizontalLift_contMDiffAt v
    (TotalSpace.mk' (TransferModel n m p) q₀ (X q₀)) hq₀).comp q₀ hX
  have hy := (balancedSectionFunction_horizontalLift_contMDiffAt v
    (TotalSpace.mk' (TransferModel n m p) q₀ (Y q₀)) hq₀).comp q₀ hY
  have h := (ambientRealPairing_contDiff n m p).contMDiff.contMDiffAt.comp q₀ (hx.prodMk_space hy)
  apply h.congr_of_eventuallyEq
  filter_upwards [(balancedSectionDomain v).isOpen.mem_nhds hq₀] with q hq
  have he := quotientMetricForm_eq_balanced (balancedSectionFunction v q)
  rw [(balancedSection_spec v).2.2.2 q hq] at he
  rw [he]
  rfl

theorem quotientMetricForm_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, TransferModel n m p))
      ((𝓘(ℝ, TransferModel n m p)).prod
        (𝓘(ℝ, TransferModel n m p →L[ℝ] TransferModel n m p →L[ℝ] ℝ))) ⊤
      (fun q : TransferQuotient n m p =>
        TotalSpace.mk' (TransferModel n m p →L[ℝ] TransferModel n m p →L[ℝ] ℝ)
          q (quotientMetricForm q)) := by
  intro q₀
  exact contMDiffAt_bilinearField_of_vectorFields quotientMetricForm q₀
    (quotientMetricForm_vectorFields_contMDiffAt q₀)

noncomputable def quotientRiemannianMetric (n m p : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, TransferModel n m p)) ⊤ (TransferModel n m p)
      (TangentSpace (𝓘(ℝ, TransferModel n m p)) (M := TransferQuotient n m p)) where
  inner := quotientMetricForm
  symm := quotientMetricForm_symm
  pos := quotientMetricForm_pos
  isVonNBounded := quotientMetricForm_isVonNBounded
  contMDiff := quotientMetricForm_contMDiff n m p

theorem quotientRiemannianMetric_balanced {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ η : TransferModel n m p) :
    (quotientRiemannianMetric n m p).inner (balancedProjection v) ξ η =
      ((quotientHorizontalLift (balancedToMinimal v) ξ).frobenius
        (quotientHorizontalLift (balancedToMinimal v) η)).re := by
  change quotientMetricForm (balancedProjection v) ξ η = _
  rw [quotientMetricForm_eq_balanced]
  exact quotientRealPairing_apply (balancedToMinimal v) ξ η

theorem quotientRiemannianMetric_energy {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TransferModel n m p) :
    (quotientRiemannianMetric n m p).inner (balancedProjection v) ξ ξ =
      quotientHorizontalEnergy (balancedToMinimal v) ξ := by
  change quotientMetricForm (balancedProjection v) ξ ξ = _
  rw [quotientMetricForm_eq_balanced]
  exact quotientRealPairing_self (balancedToMinimal v) ξ

theorem quotientRiemannianMetric_projection_formula {n m p : ℕ}
    (v : BalancedLocus n m p) (w : KempfNess.Realization n m p) :
    (quotientRiemannianMetric n m p).inner (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) w.coordinates)
      (quotientDerivative (balancedToMinimal v) w.coordinates) =
        w.energy - vectorEnergy (((balancedRealization v).orbitFrame v.property.1.1)ᴴ *ᵥ w.vector) := by
  rw [quotientRiemannianMetric_energy, quotientHorizontalEnergy_formula]
  rfl

theorem quotientRiemannianMetric_inverse_formula {n m p : ℕ}
    (v : BalancedLocus n m p) (w : KempfNess.Realization n m p) :
    (quotientRiemannianMetric n m p).inner (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) w.coordinates)
      (quotientDerivative (balancedToMinimal v) w.coordinates) = w.energy -
        (KempfNess.frobenius (((balancedRealization v).orbitOperatorEquiv v.property.1.1).symm
          ((balancedRealization v).orbitAdjoint w)) ((balancedRealization v).orbitAdjoint w)).re := by
  rw [quotientRiemannianMetric_energy, quotientHorizontalEnergy_inverse_formula]
  rfl

theorem quotientRiemannianMetric_horizontal_isometry {n m p : ℕ}
    (v : BalancedLocus n m p)
    (ξ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v)
    (hξ : (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0)
    (hη : (balancedRealization v).orbitAdjoint (balancedTangentVector v η) = 0) :
    (quotientRiemannianMetric n m p).inner (balancedProjection v)
      (balancedProjectionDerivative v ξ) (balancedProjectionDerivative v η) =
        ((balancedTangentVector v ξ).frobenius (balancedTangentVector v η)).re := by
  rw [quotientRiemannianMetric_balanced, balancedProjectionDerivative_apply,
    balancedProjectionDerivative_apply, quotientHorizontalLift_eq_projection,
    quotientHorizontalLift_eq_projection]
  change (((balancedRealization v).horizontalProjection v.property.1.1
    (balancedTangentVector v ξ)).frobenius
      ((balancedRealization v).horizontalProjection v.property.1.1 (balancedTangentVector v η))).re = _
  rw [horizontalProjection_fixes_adjoint_kernel _ _ _ hξ,
    horizontalProjection_fixes_adjoint_kernel _ _ _ hη]

end KempfNess.Realization
