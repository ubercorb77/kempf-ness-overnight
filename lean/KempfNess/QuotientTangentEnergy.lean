import KempfNess.QuotientTangentLifts

/-!
# Positive horizontal energy on actual quotient tangent vectors

The horizontal norm descends pointwise to the actual quotient tangent space.
It has the source projection and inverse-operator formulas and is strictly
positive on nonzero vectors. At balanced representatives it is independent
of the representative. A smoothly varying metric tensor is not assumed.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise PowerSeries LaurentSeries

theorem markovVariation_eq_of_rationalTransferVariation_eq {n m p : ℕ}
    (v w v' w' : KempfNess.Realization n m p)
    (h : v.rationalTransferVariation w = v'.rationalTransferVariation w') :
    ∀ k, v.markovVariation w k = v'.markovVariation w' k := by
  have he := congrArg (fun M : Matrix (Fin p) (Fin m) (RatFunc ℂ) =>
    M.map rationalInfinityHom) h
  change (v.rationalTransferVariation w).map rationalInfinityHom =
    (v'.rationalTransferVariation w').map rationalInfinityHom at he
  rw [rationalTransferVariation_infinity, rationalTransferVariation_infinity] at he
  have hs : v.markovVariationSeries w = v'.markovVariationSeries w' := by
    apply Matrix.ext
    intro i j
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    exact mul_left_cancel₀ laurent_variable_ne_zero
      (congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he)
  intro k
  simpa only [markovVariationSeries_coeff] using
    congrArg (fun M : Matrix (Fin p) (Fin m) (PowerSeries ℂ) => M.map (PowerSeries.coeff ℂ k)) hs

theorem quotientDerivative_eq_iff_transferVariation_eq_of_base_eq {n m p : ℕ}
    (v v' : MinimalLocus n m p) (hq : transferQuotientMk v = transferQuotientMk v')
    (w w' : KempfNess.Realization n m p) :
    quotientDerivative v w.coordinates = quotientDerivative v' w'.coordinates ↔
      (minimalRealization v).rationalTransferVariation w =
        (minimalRealization v').rationalTransferVariation w' := by
  constructor
  · intro h
    apply rationalTransferVariation_eq_of_markovVariation_eq
    intro k
    rw [← quotientMarkovDerivative_apply_quotientDerivative v w k,
      ← quotientMarkovDerivative_apply_quotientDerivative v' w' k, hq, h]
  · intro h
    apply sub_eq_zero.mp
    apply (quotientMarkovDerivative_separates (transferQuotientMk v) _).mp
    intro k
    have he : quotientMarkovDerivative (transferQuotientMk v) k
        (quotientDerivative v' w'.coordinates) = (minimalRealization v').markovVariation w' k := by
      rw [hq, quotientMarkovDerivative_apply_quotientDerivative]
    rw [map_sub, quotientMarkovDerivative_apply_quotientDerivative, he,
      markovVariation_eq_of_rationalTransferVariation_eq _ _ _ _ h k, sub_self]

noncomputable def quotientHorizontalEnergy {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v)) : ℝ :=
  (quotientHorizontalLift v ξ).energy

theorem quotientHorizontalEnergy_nonneg {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v)) :
    0 ≤ quotientHorizontalEnergy v ξ := energy_nonneg _

theorem quotientHorizontalEnergy_zero_iff {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v)) :
    quotientHorizontalEnergy v ξ = 0 ↔ ξ = 0 := by
  change (quotientHorizontalLift v ξ).energy = 0 ↔ ξ = 0
  rw [energy_eq_zero_iff, ← quotientHorizontalLift_zero v]
  exact (quotientHorizontalLift_injective v).eq_iff

theorem quotientHorizontalEnergy_pos_iff {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v)) :
    0 < quotientHorizontalEnergy v ξ ↔ ξ ≠ 0 := by
  rw [lt_iff_le_and_ne]
  simp only [quotientHorizontalEnergy_nonneg, true_and, ne_eq, eq_comm (a := (0 : ℝ)),
    quotientHorizontalEnergy_zero_iff]

theorem quotientHorizontalEnergy_projection {n m p : ℕ}
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) :
    quotientHorizontalEnergy v (quotientDerivative v w.coordinates) =
      ((minimalRealization v).horizontalProjection v.property.1 w).energy := by
  rw [quotientHorizontalEnergy, quotientHorizontalLift_eq_projection]

theorem quotientHorizontalEnergy_formula {n m p : ℕ}
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) :
    quotientHorizontalEnergy v (quotientDerivative v w.coordinates) =
      w.energy - vectorEnergy (((minimalRealization v).orbitFrame v.property.1)ᴴ *ᵥ w.vector) := by
  rw [quotientHorizontalEnergy_projection, horizontalProjection_energy]

theorem quotientHorizontalEnergy_inverse_formula {n m p : ℕ}
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) :
    quotientHorizontalEnergy v (quotientDerivative v w.coordinates) = w.energy -
      (KempfNess.frobenius (((minimalRealization v).orbitOperatorEquiv v.property.1).symm
        ((minimalRealization v).orbitAdjoint w)) ((minimalRealization v).orbitAdjoint w)).re := by
  rw [quotientHorizontalEnergy_projection, horizontalProjection_energy_inverse]

theorem quotientHorizontalEnergy_balanced_invariant {n m p : ℕ}
    (v v' : MinimalLocus n m p) (hq : transferQuotientMk v = transferQuotientMk v')
    (hmu : (minimalRealization v).MomentZero) (hmu' : (minimalRealization v').MomentZero)
    (ξ : TransferModel n m p) : quotientHorizontalEnergy v' ξ = quotientHorizontalEnergy v ξ := by
  have hd : quotientDerivative v' (quotientHorizontalLift v' ξ).coordinates =
      quotientDerivative v (quotientHorizontalLift v ξ).coordinates :=
    (quotientHorizontalLift_spec v' ξ).1.trans (quotientHorizontalLift_spec v ξ).1.symm
  have hvar := (quotientDerivative_eq_iff_transferVariation_eq_of_base_eq v' v hq.symm _ _).mp hd
  have he := balanced_transfer_projectedEnergy_independent (minimalRealization v)
    (minimalRealization v') (quotientHorizontalLift v ξ) (quotientHorizontalLift v' ξ)
    v.property v'.property hmu hmu' ((transferQuotientMk_eq_iff v v').mp hq) hvar
  rw [horizontalProjection_fixes_adjoint_kernel _ _ _ (quotientHorizontalLift_spec v ξ).2,
    horizontalProjection_fixes_adjoint_kernel _ _ _ (quotientHorizontalLift_spec v' ξ).2] at he
  exact he

end KempfNess.Realization
