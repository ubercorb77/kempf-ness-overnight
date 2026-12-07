import KempfNess.MetricTwoRoot
import KempfNess.MetricTwoElementary

/-! The complete order-two elementary metric theorem includes the original transfer, signed balancing root, positive denominator and full horizontal pairing. -/

namespace KempfNess.MetricTwo

open Matrix Realization GramNormal
open scoped Topology Manifold Matrix.Norms.Operator

theorem elementary_denominator_positive (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (l psi : Fin 2 → ℂ) (hl : Function.Injective l) (hpsi : ∀ i, psi i ≠ 0) :
    0 < ((elementaryFamily (K 0 1) l psi).orbitTangent generator).energy := by
  rw [← spectralFamily_elementary K hK]
  exact generator_energy_pos _ (symmetricSpectralFamily_minimal _ l psi hl hpsi).1

theorem horizontal_pairing_elementary (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (l psi : Fin 2 → ℂ) (hl : Function.Injective l) (hpsi : ∀ i, psi i ≠ 0)
    (i j : Fin 2 ⊕ Fin 2) :
    let g := SkewExponential.halfGauge (SkewExponential.generator K)
    let v := symmetricSpectralFamily g l psi
    let hc := (symmetricSpectralFamily_minimal g l psi hl hpsi).1
    (v.horizontalProjection hc (spectralCoordinateLift g psi i)).frobenius
      (v.horizontalProjection hc (spectralCoordinateLift g psi j)) =
      elementaryMetric (K 0 1) l psi i j := by
  dsimp only
  rw [horizontal_pairing_formula _ _ _ _
    (symmetricSpectralFamily_transpose _ (halfGauge_transpose_inverse K hK) l psi)
    (spectralCoordinateLift_transpose _ (halfGauge_transpose_inverse K hK) psi i)
    (spectralCoordinateLift_transpose _ (halfGauge_transpose_inverse K hK) psi j)]
  rw [spectralCoordinateLift_gram _ psi hpsi, halfGauge_gram_hyperbolic K hK,
    spectralLiftGram_elementary, pairing_self_real]
  simp only [spectralLift_elementary K hK, spectralFamily_elementary K hK]
  rw [← Realization.frobenius_star_comm (elementaryLift (K 0 1) psi j)
    ((elementaryFamily (K 0 1) l psi).orbitTangent generator)]
  rfl

theorem exists_order_two_metric (l r psi : Fin 2 → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i) :
    ∃ t : ℝ, 0 ≤ t ∧
      OrderTwo.rootFunction (OrderTwo.poleGap (l 0) (l 1))
        (OrderTwo.residueTotal (r 0) (r 1)) t = OrderTwo.residueShear (r 0) (r 1) ∧
      ∃ a : ℝ, (a = t ∨ a = -t) ∧ ∃ v : BalancedLocus 2 1 1,
        minimalRealization (balancedToMinimal v) = elementaryFamily a l psi ∧
        (minimalRealization (balancedToMinimal v)).rationalTransfer 0 0 =
          ∑ k, RatFunc.C (r k) / (RatFunc.X - RatFunc.C (l k)) ∧
        (∀ i j : Fin 2 ⊕ Fin 2,
          quotientMetricForm (balancedProjection v)
            (quotientDerivative (balancedToMinimal v) (elementaryLift a psi i).coordinates)
            (quotientDerivative (balancedToMinimal v) (elementaryLift a psi j).coordinates) =
          (elementaryMetric a l psi i j).re) ∧
        (elementaryLiftGram a psi - elementaryMetric a l psi).rank = 1 ∧
        0 < ((elementaryFamily a l psi).orbitTangent generator).energy := by
  obtain ⟨t, ht0, ht, K, hK, hsign, hmu, _, _⟩ :=
    exists_balanced_hyperbolic_parameter l r psi hl hr hroot
  let g := SkewExponential.halfGauge (SkewExponential.generator K)
  have hp := SISOGram.roots_ne_zero r psi hr hroot
  let v : BalancedLocus 2 1 1 := ⟨(symmetricSpectralFamily g l psi).coordinates,
    symmetricSpectralFamily_minimal g l psi hl hp, hmu⟩
  have hs : minimalRealization (balancedToMinimal v) = elementaryFamily (K 0 1) l psi :=
    spectralFamily_elementary K hK l psi
  refine ⟨t, ht0, ht, K 0 1, hsign, v, hs, ?_, ?_,
    elementary_correction_rank_one K hK l psi hl hp,
    elementary_denominator_positive K hK l psi hl hp⟩
  · change (symmetricSpectralFamily g l psi).rationalTransfer 0 0 = _
    rw [symmetricSpectralFamily_transfer]
    simp only [hroot]
  · exact quotientMetricForm_elementary v K hK l psi hs hp

end KempfNess.MetricTwo
