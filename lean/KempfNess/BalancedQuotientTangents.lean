import KempfNess.BalancedProjection

/-!
# Horizontal and vertical tangents of the balanced quotient projection

The real manifold derivative is onto. Its kernel consists precisely of
actual unitary-orbit velocities, and every quotient tangent has a unique
horizontal balanced-manifold lift. The checked energy agrees with ambient
Frobenius energy on these horizontal tangent vectors.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem balancedProjectionDerivative_zero_iff_transferVariation_zero {n m p : ℕ}
    (v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    balancedProjectionDerivative v ξ = 0 ↔
      (balancedRealization v).rationalTransferVariation (balancedTangentVector v ξ) = 0 := by
  rw [balancedProjectionDerivative_apply]
  exact quotientDerivative_zero_iff_rationalTransferVariation_zero _ _

theorem balancedProjectionDerivative_zero_iff_unitaryOrbitVelocity {n m p : ℕ}
    (v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    balancedProjectionDerivative v ξ = 0 ↔
      (balancedRealization v).IsUnitaryOrbitVelocity (balancedTangentVector v ξ) :=
  (balancedProjectionDerivative_zero_iff_transferVariation_zero v ξ).trans
    (balanced_vertical_iff_transferVariation_zero v ξ).symm

theorem balanced_existsUnique_horizontal_quotient_lift {n m p : ℕ}
    (v : BalancedLocus n m p)
    (ζ : TangentSpace (𝓘(ℝ, TransferModel n m p)) (balancedProjection v)) :
    ∃! ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
      balancedProjectionDerivative v ξ = ζ ∧
        (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0 := by
  obtain ⟨w, hw, huniq⟩ := existsUnique_horizontal_quotient_lift (balancedToMinimal v) ζ
  have ha : (balancedRealization v).orbitAdjoint w = 0 := hw.2
  have hm : (balancedRealization v).momentVariation w = 0 := by
    simp only [momentVariation, ha, Matrix.conjTranspose_zero, zero_add]
  obtain ⟨ξ, hξ⟩ := (exists_balancedTangentVector_iff v w).mpr hm
  refine ⟨ξ, ⟨?_, ?_⟩, ?_⟩
  · rw [balancedProjectionDerivative_apply, hξ]
    exact hw.1
  · rw [hξ]
    exact hw.2
  · intro η hη
    apply balancedTangentVector_injective v
    exact (huniq _ ⟨(balancedProjectionDerivative_apply v η).symm.trans hη.1,
      hη.2⟩).trans hξ.symm

theorem balancedProjectionDerivative_surjective {n m p : ℕ} (v : BalancedLocus n m p) :
    Function.Surjective (balancedProjectionDerivative v) := by
  intro ζ
  obtain ⟨ξ, hξ, _⟩ := balanced_existsUnique_horizontal_quotient_lift v ζ
  exact ⟨ξ, hξ.1⟩

theorem balancedProjectionDerivative_kernel_finrank {n m p : ℕ} (v : BalancedLocus n m p) :
    Module.finrank ℝ (LinearMap.ker (balancedProjectionDerivative v)) = n * n := by
  have hd := LinearMap.finrank_range_add_finrank_ker
    (balancedProjectionDerivative v : BalancedModel n m p →ₗ[ℝ] TransferModel n m p)
  have hr : LinearMap.range
      (balancedProjectionDerivative v : BalancedModel n m p →ₗ[ℝ] TransferModel n m p) = ⊤ :=
    LinearMap.range_eq_top.mpr (balancedProjectionDerivative_surjective v)
  rw [hr, finrank_top, transferModel_finrank_real, balancedModel_finrank] at hd
  change 2 * n * (m + p) + Module.finrank ℝ (LinearMap.ker (balancedProjectionDerivative v)) =
    n * n + 2 * n * (m + p) at hd
  omega

noncomputable def balancedQuotientHorizontalLift {n m p : ℕ} (v : BalancedLocus n m p)
    (ζ : TangentSpace (𝓘(ℝ, TransferModel n m p)) (balancedProjection v)) :
    TangentSpace (𝓘(ℝ, BalancedModel n m p)) v :=
  Classical.choose (balanced_existsUnique_horizontal_quotient_lift v ζ)

theorem balancedQuotientHorizontalLift_spec {n m p : ℕ} (v : BalancedLocus n m p)
    (ζ : TangentSpace (𝓘(ℝ, TransferModel n m p)) (balancedProjection v)) :
    balancedProjectionDerivative v (balancedQuotientHorizontalLift v ζ) = ζ ∧
      (balancedRealization v).orbitAdjoint
        (balancedTangentVector v (balancedQuotientHorizontalLift v ζ)) = 0 :=
  (Classical.choose_spec (balanced_existsUnique_horizontal_quotient_lift v ζ)).1

theorem balancedQuotientHorizontalLift_native {n m p : ℕ} (v : BalancedLocus n m p)
    (ζ : TangentSpace (𝓘(ℝ, TransferModel n m p)) (balancedProjection v)) :
    balancedTangentVector v (balancedQuotientHorizontalLift v ζ) =
      quotientHorizontalLift (balancedToMinimal v) ζ := by
  have hd : quotientDerivative (balancedToMinimal v)
      (balancedTangentVector v (balancedQuotientHorizontalLift v ζ)).coordinates = ζ :=
    (balancedProjectionDerivative_apply v _).symm.trans (balancedQuotientHorizontalLift_spec v ζ).1
  exact (quotientHorizontalLift_eq_of_lift (balancedToMinimal v) ζ _ hd
    (balancedQuotientHorizontalLift_spec v ζ).2).symm

theorem balanced_horizontal_iff_orthogonal_projection_kernel {n m p : ℕ}
    (v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0 ↔
      ∀ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
        balancedProjectionDerivative v η = 0 →
          ((balancedTangentVector v η).frobenius (balancedTangentVector v ξ)).re = 0 := by
  rw [balanced_horizontal_iff_orthogonal_unitary]
  constructor
  · intro h η hη
    exact h _ ((balancedProjectionDerivative_zero_iff_unitaryOrbitVelocity v η).mp hη)
  · intro h w hw
    obtain ⟨X, hX, rfl⟩ := (unitaryOrbitVelocity_iff _ _).mp hw
    have hm := (momentVariation_tangent_zero_iff (balancedRealization v) v.property.1.1
      v.property.2 X).mpr hX
    obtain ⟨η, hη⟩ := (exists_balancedTangentVector_iff v _).mpr hm
    have hvη : balancedProjectionDerivative v η = 0 := by
      apply (balancedProjectionDerivative_zero_iff_unitaryOrbitVelocity v η).mpr
      rw [hη]
      exact (unitaryOrbitVelocity_iff _ _).mpr ⟨X, hX, rfl⟩
    simpa only [hη] using h η hvη

theorem balancedProjection_horizontal_energy {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v)
    (hξ : (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0) :
    quotientHorizontalEnergy (balancedToMinimal v) (balancedProjectionDerivative v ξ) =
      (balancedTangentVector v ξ).energy := by
  unfold quotientHorizontalEnergy
  rw [quotientHorizontalLift_eq_of_lift _ _ (balancedTangentVector v ξ)
    (balancedProjectionDerivative_apply v ξ).symm hξ]

theorem balancedQuotientHorizontalLift_energy {n m p : ℕ} (v : BalancedLocus n m p)
    (ζ : TangentSpace (𝓘(ℝ, TransferModel n m p)) (balancedProjection v)) :
    (balancedTangentVector v (balancedQuotientHorizontalLift v ζ)).energy =
      quotientHorizontalEnergy (balancedToMinimal v) ζ := by
  rw [balancedQuotientHorizontalLift_native]
  rfl

end KempfNess.Realization
