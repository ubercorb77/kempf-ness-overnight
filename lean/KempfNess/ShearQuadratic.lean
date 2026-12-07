import KempfNess.ShearGram
import Mathlib.Topology.Algebra.Order.Field

/-!
Correct quadratic shear expansion and its unique minimizer.
Reference Theorem 6.2 requires conjugating g in the linear energy term.
Exact remainders control both fixed-data and simultaneous data/shear limits.
-/

namespace KempfNess.Shear

open Matrix OrderTwo Realization Filter
open scoped ComplexOrder Topology

noncomputable def quadratic (E Ω : ℝ) (b c g : ℂ) : ℝ :=
  E + 2 * (star g * (b - c)).re + Ω * Complex.normSq g

noncomputable def optimalShear (Ω : ℝ) (b c : ℂ) : ℂ := (c - b) / (Ω : ℂ)

theorem quadratic_gap (E Ω : ℝ) (b c g : ℂ) (hΩ : Ω ≠ 0) :
    quadratic E Ω b c g - quadratic E Ω b c (optimalShear Ω b c) =
      Ω * Complex.normSq (g - optimalShear Ω b c) := by
  simp only [quadratic, optimalShear, Complex.normSq_apply, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp [hΩ]
  ring

theorem quadratic_global_minimum (E Ω : ℝ) (b c : ℂ) (hΩ : 0 < Ω) (g : ℂ) :
    quadratic E Ω b c (optimalShear Ω b c) ≤ quadratic E Ω b c g := by
  have he := quadratic_gap E Ω b c g (ne_of_gt hΩ)
  have hp := mul_nonneg hΩ.le (Complex.normSq_nonneg (g - optimalShear Ω b c))
  linarith

theorem quadratic_minimum_unique (E Ω : ℝ) (b c g : ℂ) (hΩ : 0 < Ω) :
    quadratic E Ω b c g = quadratic E Ω b c (optimalShear Ω b c) ↔
      g = optimalShear Ω b c := by
  rw [← sub_eq_zero, quadratic_gap E Ω b c g (ne_of_gt hΩ), mul_eq_zero]
  simp only [ne_of_gt hΩ, false_or, Complex.normSq_eq_zero, sub_eq_zero]

theorem linearized_stress_equation (Ω : ℝ) (b c : ℂ) (hΩ : Ω ≠ 0) :
    b - c + (Ω : ℂ) * optimalShear Ω b c = 0 := by
  have hn : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  unfold optimalShear
  field_simp [hn]

theorem linearized_stress_unique (Ω : ℝ) (b c g : ℂ) (hΩ : Ω ≠ 0) :
    b - c + (Ω : ℂ) * g = 0 ↔ g = optimalShear Ω b c := by
  have hn : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  constructor
  · intro hg
    apply (mul_left_cancel₀ hn)
    have ho := linearized_stress_equation Ω b c hΩ
    linear_combination hg - ho
  · rintro rfl
    exact linearized_stress_equation Ω b c hΩ

theorem gramEnergy_quadratic_remainder {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hA : v.A = Matrix.diagonal ![l₁, l₂]) (g : ℂ)
    (hg : Complex.normSq g ≠ 1) :
    gramEnergy v (shearGram g) -
      quadratic v.energy (stiffness v l₁ l₂) (inputGram v 0 1) (outputGram v 0 1) g =
      Complex.normSq g * (stiffness v l₁ l₂ * Complex.normSq g -
        2 * (star g * outputGram v 0 1).re) / (1 - Complex.normSq g) := by
  rw [gramEnergy_shear v l₁ l₂ hA g hg]
  unfold quadratic
  rw [energy_diagonal_base v l₁ l₂ hA]
  simp only [stiffness, mul_sub, Complex.sub_re]
  have hd : 1 - Complex.normSq g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  field_simp [hd]
  ring

theorem gramEnergy_shear_attained {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (g : ℂ) (hg : Complex.normSq g < 1) :
    ∃ h : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (h : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (h : Matrix (Fin 2) (Fin 2) ℂ) = shearGram g ∧
      (gauge h v).energy = gramEnergy v (shearGram g) := by
  obtain ⟨h, _, hh⟩ := exists_gauge_with_gram (shearGram g) (shearGram_posDef g hg)
  exact ⟨h, hh, by rw [gramEnergy_gauge, hh]⟩


theorem gramEnergy_second_order {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hA : v.A = Matrix.diagonal ![l₁, l₂]) :
    Tendsto (fun g : ℂ => (gramEnergy v (shearGram g) -
      quadratic v.energy (stiffness v l₁ l₂) (inputGram v 0 1) (outputGram v 0 1) g) /
        ‖g‖ ^ 2) (nhdsWithin 0 ({0}ᶜ : Set ℂ)) (𝓝 0) := by
  have hx : ContinuousAt Complex.normSq (0 : ℂ) := Complex.continuous_normSq.continuousAt
  have hr : ContinuousAt (fun g : ℂ => (star g * outputGram v 0 1).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      (continuous_star.continuousAt.mul continuousAt_const)
  have hc : ContinuousAt (fun g : ℂ =>
      (stiffness v l₁ l₂ * Complex.normSq g - 2 * (star g * outputGram v 0 1).re) /
        (1 - Complex.normSq g)) 0 :=
    ((continuousAt_const.mul hx).sub (continuousAt_const.mul hr)).div
      (continuousAt_const.sub hx) (by norm_num)
  have hlim : Tendsto (fun g : ℂ =>
      (stiffness v l₁ l₂ * Complex.normSq g - 2 * (star g * outputGram v 0 1).re) /
        (1 - Complex.normSq g)) (nhdsWithin 0 ({0}ᶜ : Set ℂ)) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ g : ℂ in nhdsWithin 0 ({0}ᶜ : Set ℂ), Complex.normSq g < 1 :=
    (hx.tendsto.eventually_lt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ g : ℂ in nhdsWithin 0 ({0}ᶜ : Set ℂ), g ≠ 0 := by
    simpa using (self_mem_nhdsWithin :
      ∀ᶠ g : ℂ in nhdsWithin 0 ({0}ᶜ : Set ℂ), g ∈ ({0}ᶜ : Set ℂ))
  apply hlim.congr'
  filter_upwards [hsmall, hne] with g hg hg0
  rw [gramEnergy_quadratic_remainder v l₁ l₂ hA g (ne_of_lt hg),
    ← Complex.normSq_eq_norm_sq]
  have hn : Complex.normSq g ≠ 0 := fun h => hg0 (Complex.normSq_eq_zero.mp h)
  have hd : 1 - Complex.normSq g ≠ 0 := ne_of_gt (sub_pos.mpr hg)
  field_simp [hn, hd]
  ring

theorem source_quadratic_minimum {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hl : l₁ ≠ l₂) (g : ℂ) :
    quadratic v.energy (stiffness v l₁ l₂) (inputGram v 0 1) (outputGram v 0 1)
      (optimalShear (stiffness v l₁ l₂) (inputGram v 0 1) (outputGram v 0 1)) ≤
    quadratic v.energy (stiffness v l₁ l₂) (inputGram v 0 1) (outputGram v 0 1) g :=
  quadratic_global_minimum _ _ _ _ (stiffness_pos v l₁ l₂ hl) g

theorem source_optimalShear {m p : ℕ} (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ)
    (σ₁ σ₂ : ℝ) (h1 : (outputGram v 0 0).re = σ₁) (h2 : (outputGram v 1 1).re = σ₂) :
    optimalShear (stiffness v l₁ l₂) (inputGram v 0 1) (outputGram v 0 1) =
      (outputGram v 0 1 - inputGram v 0 1) / ((poleGap l₁ l₂ + σ₁ + σ₂ : ℝ) : ℂ) := by
  rw [stiffness_eq_source v l₁ l₂ σ₁ σ₂ h1 h2]
  rfl

/- The exact remainder also controls simultaneous perturbations of the
   realization data and the shear, as in the source's conformal-baseline test. -/
theorem gramEnergy_second_order_along {ι : Type*} {L : Filter ι} {m p : ℕ}
    (v : ι → KempfNess.Realization 2 m p) (l₁ l₂ g : ι → ℂ)
    (hA : ∀ i, (v i).A = Matrix.diagonal ![l₁ i, l₂ i]) (Ω₀ : ℝ) (c₀ : ℂ)
    (hΩ : Tendsto (fun i => stiffness (v i) (l₁ i) (l₂ i)) L (𝓝 Ω₀))
    (hc : Tendsto (fun i => outputGram (v i) 0 1) L (𝓝 c₀))
    (hg : Tendsto g L (𝓝 0)) :
    Tendsto (fun i => (gramEnergy (v i) (shearGram (g i)) -
      quadratic (v i).energy (stiffness (v i) (l₁ i) (l₂ i))
        (inputGram (v i) 0 1) (outputGram (v i) 0 1) (g i)) / ‖g i‖ ^ 2) L (𝓝 0) := by
  have hx : Tendsto (fun i => Complex.normSq (g i)) L (𝓝 0) := by
    simpa using (Complex.continuous_normSq.tendsto (0 : ℂ)).comp hg
  have hs : Tendsto (fun i => star (g i)) L (𝓝 0) := by
    simpa using (continuous_star.tendsto (0 : ℂ)).comp hg
  have hr : Tendsto (fun i => (star (g i) * outputGram (v i) 0 1).re) L (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, Complex.zero_re] using
      (Complex.continuous_re.tendsto (0 * c₀)).comp (hs.mul hc)
  have hlim : Tendsto (fun i =>
      (stiffness (v i) (l₁ i) (l₂ i) * Complex.normSq (g i) -
        2 * (star (g i) * outputGram (v i) 0 1).re) / (1 - Complex.normSq (g i)))
      L (𝓝 0) := by
    have he := ((hΩ.mul hx).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ι => (2 : ℝ)) L (𝓝 2)).mul hr)).div
        ((tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) L (𝓝 1)).sub hx)
        (by norm_num)
    simpa using he
  have hsmall : ∀ᶠ i in L, Complex.normSq (g i) < 1 := hx.eventually_lt_const (by norm_num)
  apply hlim.congr'
  filter_upwards [hsmall] with i hi
  rw [gramEnergy_quadratic_remainder (v i) (l₁ i) (l₂ i) (hA i) (g i) (ne_of_lt hi),
    ← Complex.normSq_eq_norm_sq]
  by_cases hn : Complex.normSq (g i) = 0
  · simp [Complex.normSq_eq_zero.mp hn]
  · have hd : 1 - Complex.normSq (g i) ≠ 0 := ne_of_gt (sub_pos.mpr hi)
    field_simp [hn, hd]
    ring

end KempfNess.Shear
