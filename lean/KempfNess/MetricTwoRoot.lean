import KempfNess.MetricTwoExponential
import KempfNess.OrderTwoBalance
import KempfNess.ReducedMinimum

/-! Every balanced reduced parameter has magnitude equal to the source scalar root, and an appropriate sign exists. -/

namespace KempfNess.MetricTwo

open Matrix Realization GramNormal
open scoped Matrix.Norms.Operator

theorem sourceGauge_family {n : ℕ} (l r psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    Realization.gauge (ReducedEnergy.sourceGauge psi hpsi K) (SISOGram.canonical l r) =
      symmetricSpectralFamily (SkewExponential.halfGauge (SkewExponential.generator K)) l psi := by
  have he : Realization.gauge (SISOGram.diagonalUnit psi hpsi) (SISOGram.canonical l r) =
      (⟨Matrix.diagonal l, fun i _ => psi i, fun _ i => psi i⟩ : KempfNess.Realization n 1 1) := by
    simp only [Realization.gauge, Realization.conjugate, SISOGram.canonical,
      SISOGram.diagonalUnit, Realization.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · change Matrix.diagonal psi * Matrix.diagonal l *
        Matrix.diagonal (fun i => (psi i)⁻¹) = Matrix.diagonal l
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext i
      simp [mul_comm, mul_left_comm, mul_assoc, hpsi i]
    · ext i j
      simp [Matrix.diagonal_mul]
    · ext i j
      simp [Matrix.mul_diagonal, ← hroot j, pow_two, hpsi j]
  rw [ReducedEnergy.sourceGauge, Realization.gauge_mul, he]
  rfl

theorem canonical_two (l r : Fin 2 → ℂ) :
    SISOGram.canonical l r = OrderTwo.canonical (l 0) (l 1) (r 0) (r 1) := by
  unfold SISOGram.canonical OrderTwo.canonical
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem root_norm_identity (psi r : ℂ) (hs : psi ^ 2 = r) :
    star psi * psi = (‖r‖ : ℂ) := by
  rw [OrderTwo.norm_square_complex, ← Complex.ofReal_pow, ← norm_pow, hs]

theorem balanced_parameter_eq_signed_root (l r psi : Fin 2 → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (hmu : (symmetricSpectralFamily
      (SkewExponential.halfGauge (SkewExponential.generator K)) l psi).MomentZero)
    (t : ℝ) (ht0 : 0 ≤ t)
    (ht : OrderTwo.rootFunction (OrderTwo.poleGap (l 0) (l 1))
      (OrderTwo.residueTotal (r 0) (r 1)) t = OrderTwo.residueShear (r 0) (r 1)) :
    K 0 1 = t ∨ K 0 1 = -t := by
  let hp := SISOGram.roots_ne_zero r psi hr hroot
  have hlp : l 0 ≠ l 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hl h)
  have hm : (Realization.gauge (ReducedEnergy.sourceGauge psi hp K)
      (OrderTwo.canonical (l 0) (l 1) (r 0) (r 1))).MomentZero := by
    rw [← canonical_two, sourceGauge_family l r psi hp hroot K]
    exact hmu
  have hg := OrderTwo.balanced_gram_unique (l 0) (l 1) (r 0) (r 1) hlp
    (hr 0) (hr 1) t ht (ReducedEnergy.sourceGauge psi hp K) hm
  change frameGram (ReducedEnergy.sourceGauge psi hp K) = _ at hg
  rw [ReducedEnergy.sourceGauge_gram psi hp K hK, exp_skew_hyperbolic K hK] at hg
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hg
  dsimp only at h00
  simp only [ReducedEnergy.sourceGram_entry, hyperbolicMatrix, OrderTwo.gramData,
    Complex.ofReal_mul] at h00
  have hn := root_norm_identity (psi 0) (r 0) (hroot 0)
  have hc : Real.cosh (K 0 1) = Real.cosh t := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hr 0)))
    calc
      (‖r 0‖ : ℂ) * (Real.cosh (K 0 1) : ℂ) =
          star (psi 0) * (Real.cosh (K 0 1) : ℂ) * psi 0 := by rw [← hn]; ring
      _ = _ := h00
  have ha : |K 0 1| = t := by
    rw [← abs_of_nonneg ht0]
    exact le_antisymm (Real.cosh_le_cosh.mp hc.le) (Real.cosh_le_cosh.mp hc.ge)
  rcases le_total 0 (K 0 1) with hpos | hneg
  · left
    simpa only [abs_of_nonneg hpos] using ha
  · right
    rw [abs_of_nonpos hneg] at ha
    linarith

theorem exists_balanced_hyperbolic_parameter (l r psi : Fin 2 → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i) :
    ∃ t : ℝ, 0 ≤ t ∧
      OrderTwo.rootFunction (OrderTwo.poleGap (l 0) (l 1))
        (OrderTwo.residueTotal (r 0) (r 1)) t = OrderTwo.residueShear (r 0) (r 1) ∧
      ∃ K : Matrix (Fin 2) (Fin 2) ℝ, Kᵀ = -K ∧ (K 0 1 = t ∨ K 0 1 = -t) ∧
        (symmetricSpectralFamily
          (SkewExponential.halfGauge (SkewExponential.generator K)) l psi).MomentZero ∧
        (SkewExponential.halfGauge (SkewExponential.generator K) : Matrix (Fin 2) (Fin 2) ℂ) =
          hyperbolicMatrix (K 0 1 / 2) ∧
        frameGram (SkewExponential.halfGauge (SkewExponential.generator K)) =
          hyperbolicMatrix (K 0 1) := by
  have hlp : l 0 ≠ l 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hl h)
  obtain ⟨t, ⟨ht0, ht⟩, _⟩ := OrderTwo.existsUnique_root_from_data (l 0) (l 1) (r 0) (r 1) hlp
  obtain ⟨K, hK, hmu, _, _⟩ := ReducedEnergy.exists_reduced_minimum l r psi hl hr hroot
  rw [sourceGauge_family l r psi _ hroot K] at hmu
  exact ⟨t, ht0, ht, K, hK, balanced_parameter_eq_signed_root l r psi hl hr hroot K hK hmu t ht0 ht,
    hmu, halfGauge_hyperbolic K hK, halfGauge_gram_hyperbolic K hK⟩

end KempfNess.MetricTwo
