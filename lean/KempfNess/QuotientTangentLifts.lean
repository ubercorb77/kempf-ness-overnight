import KempfNess.QuotientSubmersion

/-!
# Horizontal lifts of actual quotient tangent vectors

Equality under the actual quotient differential is exactly equality of
rational transfer variations. Every tangent vector of the quotient manifold
therefore has a unique native lift in the adjoint kernel. This is a pointwise
tangent-space result; smooth dependence of the distribution is separate.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem quotientDerivative_eq_iff_transferVariation_eq {n m p : ℕ}
    (v : MinimalLocus n m p) (w z : KempfNess.Realization n m p) :
    quotientDerivative v w.coordinates = quotientDerivative v z.coordinates ↔
      (minimalRealization v).rationalTransferVariation w =
        (minimalRealization v).rationalTransferVariation z := by
  constructor
  · intro h
    apply rationalTransferVariation_eq_of_markovVariation_eq
    intro k
    rw [← quotientMarkovDerivative_apply_quotientDerivative v w k,
      ← quotientMarkovDerivative_apply_quotientDerivative v z k, h]
  · intro h
    apply sub_eq_zero.mp
    apply (quotientMarkovDerivative_separates (transferQuotientMk v) _).mp
    intro k
    rw [map_sub, quotientMarkovDerivative_apply_quotientDerivative,
      quotientMarkovDerivative_apply_quotientDerivative,
      ((rationalTransferVariation_eq_iff_markovVariation_eq _ _ _).mp h) k, sub_self]

theorem horizontalProjection_quotientDerivative {n m p : ℕ}
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) :
    quotientDerivative v ((minimalRealization v).horizontalProjection v.property.1 w).coordinates =
      quotientDerivative v w.coordinates :=
  (quotientDerivative_eq_iff_transferVariation_eq v _ _).mpr
    (horizontalProjection_rationalTransferVariation (minimalRealization v) v.property.1 w)

theorem existsUnique_horizontal_quotient_lift {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v)) :
    ∃! w : KempfNess.Realization n m p,
      quotientDerivative v w.coordinates = ξ ∧ (minimalRealization v).orbitAdjoint w = 0 := by
  obtain ⟨x, hx⟩ := quotientDerivative_surjective v ξ
  let w := (coordinateEquiv n m p).symm x
  obtain ⟨u, hu, huniq⟩ := existsUnique_horizontal_transfer_lift
    (minimalRealization v) w v.property
  refine ⟨u, ⟨((quotientDerivative_eq_iff_transferVariation_eq v u w).mpr hu.1).trans hx,
    hu.2⟩, ?_⟩
  intro z hz
  exact huniq z ⟨(quotientDerivative_eq_iff_transferVariation_eq v z w).mp
    (hz.1.trans hx.symm), hz.2⟩

noncomputable def quotientHorizontalLift {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v)) :
    KempfNess.Realization n m p := Classical.choose (existsUnique_horizontal_quotient_lift v ξ)

theorem quotientHorizontalLift_spec {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v)) :
    quotientDerivative v (quotientHorizontalLift v ξ).coordinates = ξ ∧
      (minimalRealization v).orbitAdjoint (quotientHorizontalLift v ξ) = 0 :=
  (Classical.choose_spec (existsUnique_horizontal_quotient_lift v ξ)).1

theorem quotientHorizontalLift_eq_of_lift {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v))
    (w : KempfNess.Realization n m p) (hw : quotientDerivative v w.coordinates = ξ)
    (ha : (minimalRealization v).orbitAdjoint w = 0) : quotientHorizontalLift v ξ = w :=
  ((Classical.choose_spec (existsUnique_horizontal_quotient_lift v ξ)).2 w ⟨hw, ha⟩).symm

theorem quotientHorizontalLift_eq_projection {n m p : ℕ} (v : MinimalLocus n m p)
    (w : KempfNess.Realization n m p) :
    quotientHorizontalLift v (quotientDerivative v w.coordinates) =
      (minimalRealization v).horizontalProjection v.property.1 w :=
  quotientHorizontalLift_eq_of_lift v _ _ (horizontalProjection_quotientDerivative v w)
    (horizontalProjection_adjoint_zero (minimalRealization v) v.property.1 w)

theorem quotientHorizontalLift_zero {n m p : ℕ} (v : MinimalLocus n m p) :
    quotientHorizontalLift v 0 = zeroSystem n m p := by
  apply quotientHorizontalLift_eq_of_lift
  · exact map_zero (quotientDerivative v)
  · simp [orbitAdjoint, zeroSystem]

theorem quotientHorizontalLift_injective {n m p : ℕ} (v : MinimalLocus n m p) :
    Function.Injective (quotientHorizontalLift v) := by
  intro ξ η h
  have he := congrArg (fun w => quotientDerivative v w.coordinates) h
  simpa only [(quotientHorizontalLift_spec v ξ).1, (quotientHorizontalLift_spec v η).1] using he

end KempfNess.Realization
