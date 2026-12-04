import KempfNess.FrobeniusMetric
import KempfNess.BalancedGeometry
import KempfNess.EnergyCompact
import KempfNess.SmoothBilinearField

/-!
# The induced Frobenius metric on the balanced manifold

The actual inclusion derivative pulls back the ambient real Frobenius form.
Its proved left inverse supplies both strict positivity and a bound on metric
unit balls. The tangent map proves smoothness in the actual tangent bundle.
-/

namespace KempfNess.Realization

open Bundle
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def balancedMetricForm {n m p : ℕ} (v : BalancedLocus n m p) :
    TangentSpace (𝓘(ℝ, BalancedModel n m p)) v →L[ℝ]
      TangentSpace (𝓘(ℝ, BalancedModel n m p)) v →L[ℝ] ℝ :=
  show BalancedModel n m p →L[ℝ] BalancedModel n m p →L[ℝ] ℝ from
    (ambientRealPairing n m p).bilinearComp (balancedInclusionDerivative v) (balancedInclusionDerivative v)

theorem balancedMetricForm_apply {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    balancedMetricForm v ξ η = ((balancedTangentVector v ξ).frobenius (balancedTangentVector v η)).re := by
  change ambientRealPairing n m p (balancedTangentVector v ξ).coordinates
    (balancedTangentVector v η).coordinates = _
  exact ambientRealPairing_apply (balancedTangentVector v ξ) (balancedTangentVector v η)

theorem balancedMetricForm_self {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    balancedMetricForm v ξ ξ = (balancedTangentVector v ξ).energy :=
  balancedMetricForm_apply v ξ ξ

theorem balancedMetricForm_symm {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    balancedMetricForm v ξ η = balancedMetricForm v η ξ := by
  change ambientRealPairing n m p (balancedInclusionDerivative v ξ) (balancedInclusionDerivative v η) =
    ambientRealPairing n m p (balancedInclusionDerivative v η) (balancedInclusionDerivative v ξ)
  exact ambientRealPairing_symm _ _

theorem balancedMetricForm_pos {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) (hξ : ξ ≠ 0) :
    0 < balancedMetricForm v ξ ξ := by
  rw [balancedMetricForm_self, energy_pos_iff]
  intro he
  apply hξ
  apply balancedInclusionDerivative_injective v
  change (balancedTangentVector v ξ).coordinates = balancedInclusionDerivative v 0
  rw [he, map_zero]
  rfl

theorem balancedMetricForm_isVonNBounded {n m p : ℕ} (v : BalancedLocus n m p) :
    Bornology.IsVonNBounded ℝ
      {ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v | balancedMetricForm v ξ ξ < 1} := by
  change Bornology.IsVonNBounded ℝ {ξ : BalancedModel n m p | balancedMetricForm v ξ ξ < 1}
  apply (NormedSpace.isVonNBounded_iff ℝ).mpr
  apply isBounded_iff_forall_norm_le.mpr
  let L := fderiv ℝ (fun x => (balancedAmbientChart v x).2) v.val
  refine ⟨‖L‖ * 2, ?_⟩
  intro ξ hξ
  have he : (balancedTangentVector v ξ).energy < 1 := by
    change balancedMetricForm v ξ ξ < 1 at hξ
    rwa [balancedMetricForm_self] at hξ
  have hl : L (balancedInclusionDerivative v ξ) = ξ :=
    congrArg (fun f : BalancedModel n m p →L[ℝ] BalancedModel n m p => f ξ)
      (balancedInclusionDerivative_left_inverse v)
  calc
    ‖ξ‖ = ‖L (balancedInclusionDerivative v ξ)‖ := congrArg norm hl.symm
    _ ≤ ‖L‖ * ‖(balancedTangentVector v ξ).coordinates‖ := L.le_opNorm _
    _ ≤ ‖L‖ * ((balancedTangentVector v ξ).energy + 1) :=
      mul_le_mul_of_nonneg_left (coordinates_norm_le_energy_add_one _) (norm_nonneg _)
    _ ≤ ‖L‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem balancedTangentCoordinates_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p)).tangent (𝓘(ℝ, Ambient n m p)) ⊤
      (fun z : TangentBundle (𝓘(ℝ, BalancedModel n m p)) (BalancedLocus n m p) =>
        (balancedTangentVector z.proj z.2).coordinates) :=
  (contMDiff_snd_tangentBundle_modelSpace (Ambient n m p) (𝓘(ℝ, Ambient n m p))).comp
    ((balanced_inclusion_contMDiff n m p).contMDiff_tangentMap (m := ⊤) (by simp))

theorem balancedMetricForm_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p))
      ((𝓘(ℝ, BalancedModel n m p)).prod
        (𝓘(ℝ, BalancedModel n m p →L[ℝ] BalancedModel n m p →L[ℝ] ℝ))) ⊤
      (fun v : BalancedLocus n m p =>
        TotalSpace.mk' (BalancedModel n m p →L[ℝ] BalancedModel n m p →L[ℝ] ℝ)
          v (balancedMetricForm v)) := by
  intro v₀
  refine contMDiffAt_bilinearField_of_vectorFields (E := BalancedModel n m p)
    (M := BalancedLocus n m p) balancedMetricForm v₀ ?_
  intro X Y hX hY
  have hx := (balancedTangentCoordinates_contMDiff n m p).contMDiffAt.comp v₀ hX
  have hy := (balancedTangentCoordinates_contMDiff n m p).contMDiffAt.comp v₀ hY
  change ContMDiffAt (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ)) ⊤
    (fun v => ambientRealPairing n m p (balancedInclusionDerivative v (X v))
      (balancedInclusionDerivative v (Y v))) v₀
  have hl : ContMDiffAt (𝓘(ℝ, BalancedModel n m p))
      (𝓘(ℝ, Ambient n m p →L[ℝ] ℝ)) ⊤
      (fun v => ambientRealPairing n m p (balancedInclusionDerivative v (X v))) v₀ :=
    (ambientRealPairing n m p).contDiff.contMDiff.contMDiffAt.comp
      (f := fun v => balancedInclusionDerivative v (X v)) v₀ hx
  exact hl.clm_apply hy

noncomputable def balancedRiemannianMetric (n m p : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, BalancedModel n m p)) ⊤ (BalancedModel n m p)
      (TangentSpace (𝓘(ℝ, BalancedModel n m p)) (M := BalancedLocus n m p)) where
  inner := balancedMetricForm
  symm := balancedMetricForm_symm
  pos := balancedMetricForm_pos
  isVonNBounded := balancedMetricForm_isVonNBounded
  contMDiff := balancedMetricForm_contMDiff n m p

theorem balancedRiemannianMetric_induced {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedRiemannianMetric n m p).inner v ξ η =
      ((balancedTangentVector v ξ).frobenius (balancedTangentVector v η)).re :=
  balancedMetricForm_apply v ξ η

end KempfNess.Realization
