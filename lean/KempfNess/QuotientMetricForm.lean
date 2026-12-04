import KempfNess.FrobeniusMetric
import KempfNess.BalancedProjection
import KempfNess.EnergyCompact

/-!
# The representative-independent quotient bilinear form

The positive form on the actual quotient tangent space is the real Frobenius
pairing of its horizontal lifts. Polarization upgrades balanced-representative
independence of the energy to independence of the whole form. A chosen balanced
representative defines the global field; no regularity of that choice is used.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def quotientRealPairing {n m p : ℕ} (v : MinimalLocus n m p) :
    TransferModel n m p →L[ℝ] TransferModel n m p →L[ℝ] ℝ :=
  (ambientRealPairing n m p).bilinearComp
    ((quotientHorizontalLiftCLM v).restrictScalars ℝ)
    ((quotientHorizontalLiftCLM v).restrictScalars ℝ)

theorem quotientRealPairing_apply {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ η : TransferModel n m p) : quotientRealPairing v ξ η =
      ((quotientHorizontalLift v ξ).frobenius (quotientHorizontalLift v η)).re := by
  change ambientRealPairing n m p (quotientHorizontalLift v ξ).coordinates
    (quotientHorizontalLift v η).coordinates = _
  exact ambientRealPairing_apply (quotientHorizontalLift v ξ) (quotientHorizontalLift v η)

theorem quotientRealPairing_self {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TransferModel n m p) : quotientRealPairing v ξ ξ = quotientHorizontalEnergy v ξ :=
  quotientRealPairing_apply v ξ ξ

theorem quotientRealPairing_symm {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ η : TransferModel n m p) : quotientRealPairing v ξ η = quotientRealPairing v η ξ := by
  change ambientRealPairing n m p (quotientHorizontalLift v ξ).coordinates
    (quotientHorizontalLift v η).coordinates =
      ambientRealPairing n m p (quotientHorizontalLift v η).coordinates
        (quotientHorizontalLift v ξ).coordinates
  exact ambientRealPairing_symm _ _

theorem quotientRealPairing_balanced_invariant {n m p : ℕ}
    (v w : BalancedLocus n m p) (hq : balancedProjection v = balancedProjection w) :
    quotientRealPairing (balancedToMinimal w) = quotientRealPairing (balancedToMinimal v) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ContinuousLinearMap.ext
  intro η
  have he (ζ : TransferModel n m p) :=
    quotientHorizontalEnergy_balanced_invariant (balancedToMinimal v) (balancedToMinimal w)
      hq v.property.2 w.property.2 ζ
  have hsum := he (ξ + η)
  have hξ := he ξ
  have hη := he η
  simp only [← quotientRealPairing_self, map_add, ContinuousLinearMap.add_apply] at hsum hξ hη
  rw [quotientRealPairing_symm (balancedToMinimal v) η ξ,
    quotientRealPairing_symm (balancedToMinimal w) η ξ] at hsum
  linarith

noncomputable def quotientBalancedRepresentative {n m p : ℕ} (q : TransferQuotient n m p) :
    BalancedLocus n m p := Classical.choose (balancedProjection_surjective n m p q)

theorem quotientBalancedRepresentative_spec {n m p : ℕ} (q : TransferQuotient n m p) :
    balancedProjection (quotientBalancedRepresentative q) = q :=
  Classical.choose_spec (balancedProjection_surjective n m p q)

noncomputable def quotientMetricForm {n m p : ℕ} (q : TransferQuotient n m p) :
    TangentSpace (𝓘(ℝ, TransferModel n m p)) q →L[ℝ]
      TangentSpace (𝓘(ℝ, TransferModel n m p)) q →L[ℝ] ℝ :=
  quotientRealPairing (balancedToMinimal (quotientBalancedRepresentative q))

theorem quotientMetricForm_eq_balanced {n m p : ℕ} (v : BalancedLocus n m p) :
    quotientMetricForm (balancedProjection v) = quotientRealPairing (balancedToMinimal v) :=
  quotientRealPairing_balanced_invariant v (quotientBalancedRepresentative (balancedProjection v))
    (quotientBalancedRepresentative_spec _).symm

theorem quotientMetricForm_symm {n m p : ℕ} (q : TransferQuotient n m p)
    (ξ η : TangentSpace (𝓘(ℝ, TransferModel n m p)) q) :
    quotientMetricForm q ξ η = quotientMetricForm q η ξ :=
  quotientRealPairing_symm _ _ _

theorem quotientMetricForm_pos {n m p : ℕ} (q : TransferQuotient n m p)
    (ξ : TangentSpace (𝓘(ℝ, TransferModel n m p)) q) (hξ : ξ ≠ 0) :
    0 < quotientMetricForm q ξ ξ := by
  change 0 < quotientRealPairing (balancedToMinimal (quotientBalancedRepresentative q)) ξ ξ
  rw [quotientRealPairing_self]
  exact (quotientHorizontalEnergy_pos_iff _ ξ).mpr hξ

theorem quotientMetricForm_isVonNBounded {n m p : ℕ} (q : TransferQuotient n m p) :
    Bornology.IsVonNBounded ℝ
      {ξ : TangentSpace (𝓘(ℝ, TransferModel n m p)) q | quotientMetricForm q ξ ξ < 1} := by
  change Bornology.IsVonNBounded ℝ {ξ : TransferModel n m p | quotientMetricForm q ξ ξ < 1}
  apply (NormedSpace.isVonNBounded_iff ℝ).mpr
  apply isBounded_iff_forall_norm_le.mpr
  let v := balancedToMinimal (quotientBalancedRepresentative q)
  refine ⟨‖quotientDerivative v‖ * 2, ?_⟩
  intro ξ hξ
  have he : (quotientHorizontalLift v ξ).energy < 1 := by
    change quotientRealPairing v ξ ξ < 1 at hξ
    rw [quotientRealPairing_self] at hξ
    exact hξ
  calc
    ‖ξ‖ = ‖quotientDerivative v (quotientHorizontalLift v ξ).coordinates‖ :=
      congrArg norm (quotientHorizontalLift_spec v ξ).1.symm
    _ ≤ ‖quotientDerivative v‖ * ‖(quotientHorizontalLift v ξ).coordinates‖ :=
      (quotientDerivative v).le_opNorm _
    _ ≤ ‖quotientDerivative v‖ * ((quotientHorizontalLift v ξ).energy + 1) :=
      mul_le_mul_of_nonneg_left (coordinates_norm_le_energy_add_one _) (norm_nonneg _)
    _ ≤ ‖quotientDerivative v‖ * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

end KempfNess.Realization
