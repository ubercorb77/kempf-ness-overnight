import KempfNess.MetricDual
import KempfNess.RiemannianSubmersion

/-!
# Gradients of arbitrary differentiable quotient losses

The gradients below are constructed by positive metric duality, using the
actual manifold differential. The ambient gradient is taken on the open
minimal locus, so a quotient loss needs no extension outside its domain.
No analyticity assumption is imposed on the loss.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem ambientRealPairing_pos {n m p : ℕ} (x : Ambient n m p) (hx : x ≠ 0) :
    0 < ambientRealPairing n m p x x := by
  let v := (coordinateEquiv n m p).symm x
  change 0 < ambientRealPairing n m p v.coordinates v.coordinates
  rw [ambientRealPairing_self]
  apply (energy_pos_iff v).mpr
  intro he
  apply hx
  exact congrArg coordinates he

noncomputable def quotientGradient {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (q : TransferQuotient n m p) : TangentSpace (𝓘(ℝ, TransferModel n m p)) q :=
  metricDualVector (E := TransferModel n m p) (quotientMetricForm q) (quotientMetricForm_pos q)
    (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E q)

theorem quotientGradient_spec {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (q : TransferQuotient n m p) (ξ : TangentSpace (𝓘(ℝ, TransferModel n m p)) q) :
    (quotientRiemannianMetric n m p).inner q (quotientGradient E q) ξ =
      mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E q ξ :=
  metricDualVector_spec (E := TransferModel n m p)
    (quotientMetricForm q) (quotientMetricForm_pos q) _ ξ

theorem quotientGradient_unique {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (q : TransferQuotient n m p) (G : TangentSpace (𝓘(ℝ, TransferModel n m p)) q)
    (hG : ∀ ξ, (quotientRiemannianMetric n m p).inner q G ξ =
      mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E q ξ) : G = quotientGradient E q :=
  metricDualVector_unique (E := TransferModel n m p)
    (quotientMetricForm q) (quotientMetricForm_pos q) _ G hG

noncomputable def minimalLossGradient {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : MinimalLocus n m p) : KempfNess.Realization n m p :=
  (coordinateEquiv n m p).symm
    (metricDualVector (ambientRealPairing n m p) ambientRealPairing_pos
      (mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ)) (E ∘ transferQuotientMk) v))

theorem minimalLossGradient_spec {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) :
    ((minimalLossGradient E v).frobenius w).re =
      mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ)) (E ∘ transferQuotientMk) v w.coordinates := by
  rw [← ambientRealPairing_apply]
  exact metricDualVector_spec (ambientRealPairing n m p) ambientRealPairing_pos _ w.coordinates

theorem minimalLossGradient_chainRule {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : MinimalLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v))
    (w : KempfNess.Realization n m p) :
    ((minimalLossGradient E v).frobenius w).re =
      mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v)
        (quotientDerivative v w.coordinates) := by
  rw [minimalLossGradient_spec, mfderiv_comp v hE
    ((transferQuotientMk_real_contMDiff n m p).mdifferentiableAt (by simp)),
    transferQuotientMk_real_mfderiv]
  rfl

theorem minimalLossGradient_horizontal {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : MinimalLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v)) :
    (minimalRealization v).orbitAdjoint (minimalLossGradient E v) = 0 := by
  let G := minimalLossGradient E v
  have hz := minimalLossGradient_chainRule E v hE
    ((minimalRealization v).orbitTangent ((minimalRealization v).orbitAdjoint G))
  rw [quotientDerivative_orbitTangent, map_zero] at hz
  have hc := congrArg Complex.re
    (frobenius_star_comm G ((minimalRealization v).orbitTangent ((minimalRealization v).orbitAdjoint G)))
  simp only [Complex.star_def, Complex.conj_re, orbitAdjoint_pairing] at hc
  apply (KempfNess.frobenius_self_re_eq_zero_iff ((minimalRealization v).orbitAdjoint G)).mp
  exact hc.symm.trans hz

theorem minimalLossGradient_momentVariation_zero {n m p : ℕ}
    (E : TransferQuotient n m p → ℝ) (v : MinimalLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v)) :
    (minimalRealization v).momentVariation (minimalLossGradient E v) = 0 := by
  simp only [momentVariation, minimalLossGradient_horizontal E v hE,
    Matrix.conjTranspose_zero, add_zero]

end KempfNess.Realization
