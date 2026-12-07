import KempfNess.ReducedEnergy
import KempfNess.SkewExponential

/-!
Every reduced parameter is realized by an actual gauge, and the reduced and full orbit energies attain the same minimum.
-/

namespace KempfNess.ReducedEnergy
open Matrix Realization GramNormal SISOGram NormedSpace
open scoped ComplexOrder Matrix.Norms.Operator

noncomputable def value {n : ℕ} (l psi : Fin n → ℂ) (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (expression l psi (exp ℂ (SkewExponential.generator K))).re

noncomputable def sourceGauge {n : ℕ} (psi : Fin n → ℂ) (hpsi : ∀ i, psi i ≠ 0)
    (K : Matrix (Fin n) (Fin n) ℝ) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  SkewExponential.halfGauge (SkewExponential.generator K) * diagonalUnit psi hpsi

theorem sourceGauge_gram {n : ℕ} (psi : Fin n → ℂ) (hpsi : ∀ i, psi i ≠ 0)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    frameGram (sourceGauge psi hpsi K) = sourceGram psi (exp ℂ (SkewExponential.generator K)) := by
  rw [sourceGauge, frameGram_right_congruence,
    SkewExponential.halfGauge_gram _ (SkewExponential.generator_hermitian K hK)]
  simp only [diagonalUnit, Master.diagonal_conjTranspose_function, sourceGram]

theorem sourceGauge_energy_complex {n : ℕ} (l r psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (((gauge (sourceGauge psi hpsi K) (canonical l r)).energy : ℝ) : ℂ) =
      expression l psi (exp ℂ (SkewExponential.generator K)) := by
  rw [Shear.gramEnergy_gauge]
  change ((Shear.gramEnergy (canonical l r) (frameGram (sourceGauge psi hpsi K)) : ℝ) : ℂ) = _
  rw [sourceGauge_gram psi hpsi K hK]
  exact gramEnergy_complex_expression l r psi hpsi hroot _
    (Matrix.IsHermitian.exp ℂ (SkewExponential.generator_hermitian K hK))
    (SkewExponential.exp_generator_orthogonal K hK)

theorem sourceGauge_energy {n : ℕ} (l r psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (gauge (sourceGauge psi hpsi K) (canonical l r)).energy = value l psi K := by
  have he := congrArg Complex.re (sourceGauge_energy_complex l r psi hpsi hroot K hK)
  simpa only [Complex.ofReal_re, value] using he

theorem expression_im_zero {n : ℕ} (l r psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (expression l psi (exp ℂ (SkewExponential.generator K))).im = 0 := by
  rw [← sourceGauge_energy_complex l r psi hpsi hroot K hK]
  rfl

theorem exists_reduced_minimum {n : ℕ} (l r psi : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, Kᵀ = -K ∧
      (gauge (sourceGauge psi (roots_ne_zero r psi hr hroot) K) (canonical l r)).MomentZero ∧
      (∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        value l psi K ≤ (gauge q (canonical l r)).energy) ∧
      (∀ L : Matrix (Fin n) (Fin n) ℝ, Lᵀ = -L → value l psi K ≤ value l psi L) := by
  let hp := roots_ne_zero r psi hr hroot
  have hv := canonical_minimal l r hl hr
  obtain ⟨g, _, hmu, hmin⟩ := minimal_exists_balanced_minimum (canonical l r) hv
  obtain ⟨K, hK, hGram⟩ := balanced_modal_exists_real_skew_exp (canonical l r) hv
    l r psi hl hr hroot rfl rfl rfl g hmu
  have he : (gauge g (canonical l r)).energy = value l psi K := by
    rw [← sourceGauge_energy l r psi hp hroot K hK,
      Shear.gramEnergy_gauge, Shear.gramEnergy_gauge]
    change Shear.gramEnergy (canonical l r) (frameGram g) =
      Shear.gramEnergy (canonical l r) (frameGram (sourceGauge psi hp K))
    rw [sourceGauge_gram psi hp K hK, hGram]
    rfl
  have hfull : ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      value l psi K ≤ (gauge q (canonical l r)).energy := by
    intro q
    rw [← he]
    exact hmin q
  refine ⟨K, hK, ?_, hfull, ?_⟩
  · apply momentZero_of_energy_minimum
    intro q
    rw [← gauge_mul, sourceGauge_energy l r psi hp hroot K hK]
    exact hfull (q * sourceGauge psi hp K)
  · intro L hL
    rw [← sourceGauge_energy l r psi hp hroot L hL]
    exact hfull (sourceGauge psi hp L)

theorem reduced_and_full_minima {n : ℕ} (l r psi : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, Kᵀ = -K ∧
      IsLeast {e : ℝ | ∃ L : Matrix (Fin n) (Fin n) ℝ, Lᵀ = -L ∧ value l psi L = e}
        (value l psi K) ∧
      IsLeast {e : ℝ | ∃ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        (gauge q (canonical l r)).energy = e} (value l psi K) := by
  obtain ⟨K, hK, _, hfull, hred⟩ := exists_reduced_minimum l r psi hl hr hroot
  let hp := roots_ne_zero r psi hr hroot
  refine ⟨K, hK, ⟨⟨K, hK, rfl⟩, ?_⟩,
    ⟨⟨sourceGauge psi hp K, sourceGauge_energy l r psi hp hroot K hK⟩, ?_⟩⟩
  · rintro e ⟨L, hL, rfl⟩
    exact hred L hL
  · rintro e ⟨q, rfl⟩
    exact hfull q

end KempfNess.ReducedEnergy
