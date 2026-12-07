import KempfNess.OrderTwoCanonical
import KempfNess.OrderTwoGram
import KempfNess.OrderTwoAlgebra
import Mathlib.Topology.Algebra.Order.Field

/-!
Checked counterexample to the printed quadratic in reference Theorem 6.2.
A minimal SISO family approaches a conformal balanced baseline while the
printed error divided by squared shear tends to -8. Actual gauge energy,
positive definiteness and all source coefficients are checked explicitly.
-/

namespace KempfNess.Shear.Counterexample

open Matrix OrderTwo Realization Filter
open scoped ComplexOrder Topology

noncomputable def unitPhase (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩

theorem unitPhase_normSq (t : ℝ) : Complex.normSq (unitPhase t) = 1 := by
  have hp : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + t ^ 2)
  simp only [unitPhase, Complex.normSq_apply]
  field_simp [hp]
  ring

theorem unitPhase_norm (t : ℝ) : ‖unitPhase t‖ = 1 := by
  have h := unitPhase_normSq t
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (unitPhase t)]

@[simp] theorem unitPhase_zero : unitPhase 0 = 1 := by
  apply Complex.ext <;> norm_num [unitPhase]

noncomputable def shear (t : ℝ) : ℂ := (t : ℂ) * Complex.I

theorem displayed_linear_term (t : ℝ) :
    2 * (shear t * (1 - unitPhase t)).re = 4 * t ^ 2 / (1 + t ^ 2) := by
  simp only [shear, unitPhase, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

theorem conjugated_linear_term (t : ℝ) :
    2 * (star (shear t) * (1 - unitPhase t)).re = -4 * t ^ 2 / (1 + t ^ 2) := by
  simp only [shear, unitPhase, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

noncomputable def curveEnergy (t : ℝ) : ℝ :=
  2 + 1 / (1 - t ^ 2) + 2 / (1 + t ^ 2)

noncomputable def displayedQuadratic (t : ℝ) : ℝ :=
  5 + 2 * (shear t * (1 - unitPhase t)).re + 3 * t ^ 2

noncomputable def correctedQuadratic (t : ℝ) : ℝ :=
  5 + 2 * (star (shear t) * (1 - unitPhase t)).re + 3 * t ^ 2

theorem corrected_remainder (t : ℝ) (ht : t ^ 2 ≠ 1) :
    curveEnergy t - correctedQuadratic t = t ^ 4 * (3 * t ^ 2 - 1) / (1 - t ^ 4) := by
  have hp : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + t ^ 2)
  have hm : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h4 : 1 - t ^ 4 ≠ 0 := by
    rw [show 1 - t ^ 4 = (1 - t ^ 2) * (1 + t ^ 2) by ring]
    exact mul_ne_zero hm hp
  unfold curveEnergy correctedQuadratic
  rw [conjugated_linear_term]
  field_simp [hp, hm, h4]
  ring

theorem displayed_remainder (t : ℝ) (ht : t ^ 2 ≠ 1) :
    curveEnergy t - displayedQuadratic t =
      t ^ 4 * (3 * t ^ 2 - 1) / (1 - t ^ 4) - 8 * t ^ 2 / (1 + t ^ 2) := by
  have h := corrected_remainder t ht
  unfold displayedQuadratic correctedQuadratic at *
  rw [displayed_linear_term]
  rw [conjugated_linear_term] at h
  linear_combination h

noncomputable def curveGram (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, shear t; star (shear t), 1]

theorem shear_normSq (t : ℝ) : Complex.normSq (shear t) = t ^ 2 := by
  simp [shear, Complex.normSq_apply]
  ring

theorem shear_conj_product (t : ℝ) : shear t * star (shear t) = ((t ^ 2 : ℝ) : ℂ) := by
  have he := (Complex.normSq_eq_conj_mul_self (z := shear t)).symm
  rw [shear_normSq] at he
  simpa only [mul_comm] using he

theorem curveGram_posDef (t : ℝ) (ht : t ^ 2 < 1) : (curveGram t).PosDef := by
  apply hermitian_two_posDef 1 1 (shear t) (by norm_num)
  simpa only [one_mul, shear_normSq] using sub_pos.mpr ht

theorem curveGram_det_factor (t : ℝ) :
    (1 : ℂ) * 1 - shear t * star (shear t) = ((1 - t ^ 2 : ℝ) : ℂ) := by
  rw [shear_conj_product]
  push_cast
  ring

theorem curveGram_inv (t : ℝ) (ht : t ^ 2 ≠ 1) :
    (curveGram t)⁻¹ =
      !![(1 : ℂ) / (1 - (t : ℂ) ^ 2), -shear t / (1 - (t : ℂ) ^ 2);
         -star (shear t) / (1 - (t : ℂ) ^ 2), 1 / (1 - (t : ℂ) ^ 2)] := by
  have hd : (1 : ℂ) * 1 - shear t * star (shear t) ≠ 0 := by
    rw [curveGram_det_factor]
    exact_mod_cast sub_ne_zero.mpr (Ne.symm ht)
  simpa only [curveGram, curveGram_det_factor, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow] using two_inverse 1 1 (shear t) (star (shear t)) hd

theorem curve_state_trace (t : ℝ) (ht : t ^ 2 ≠ 1) :
    Matrix.trace ((canonical 0 1 1 (unitPhase t)).Aᴴ * curveGram t *
      (canonical 0 1 1 (unitPhase t)).A * (curveGram t)⁻¹) =
      ((1 / (1 - t ^ 2) : ℝ) : ℂ) := by
  rw [curveGram_inv t ht]
  norm_num [canonical, curveGram, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_pow]

theorem curve_input_trace (t : ℝ) :
    Matrix.trace ((canonical 0 1 1 (unitPhase t)).Bᴴ * curveGram t *
      (canonical 0 1 1 (unitPhase t)).B) = (2 : ℂ) := by
  norm_num [canonical, curveGram, shear, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.conjTranspose_apply]
  ring

theorem curve_cross_term (t : ℝ) :
    shear t * star (unitPhase t) + star (shear t) * unitPhase t =
      ((4 * t ^ 2 / (1 + t ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [shear, unitPhase, Complex.add_re, Complex.add_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

theorem curve_output_trace (t : ℝ) (ht : t ^ 2 ≠ 1) :
    Matrix.trace ((canonical 0 1 1 (unitPhase t)).C * (curveGram t)⁻¹ *
      (canonical 0 1 1 (unitPhase t)).Cᴴ) = ((2 / (1 + t ^ 2) : ℝ) : ℂ) := by
  have hd : (1 : ℂ) * 1 - shear t * star (shear t) ≠ 0 := by
    rw [curveGram_det_factor]
    exact_mod_cast sub_ne_zero.mpr (Ne.symm ht)
  have hz : star (unitPhase t) * unitPhase t = 1 := by
    calc
      _ = (Complex.normSq (unitPhase t) : ℂ) := Complex.normSq_eq_conj_mul_self.symm
      _ = 1 := by rw [unitPhase_normSq, Complex.ofReal_one]
  have he := two_output_trace 1 1 (shear t) (star (shear t)) 1 (unitPhase t) hd
  change Matrix.trace ((canonical 0 1 1 (unitPhase t)).C * (curveGram t)⁻¹ *
    (canonical 0 1 1 (unitPhase t)).Cᴴ) = _ at he
  rw [he]
  simp only [star_one, mul_one, one_mul, hz, curve_cross_term, shear_conj_product]
  have hp : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + t ^ 2)
  have hm : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hr : (2 - 4 * t ^ 2 / (1 + t ^ 2)) / (1 - t ^ 2) = 2 / (1 + t ^ 2) := by
    field_simp [hp, hm]
    ring
  have hc := congrArg Complex.ofReal hr
  push_cast at hc
  simpa only [one_add_one_eq_two, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat] using hc

theorem curve_energy_actual (t : ℝ) (ht : t ^ 2 < 1) :
    ∃ g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) = curveGram t ∧
      (gauge g (canonical 0 1 1 (unitPhase t))).energy = curveEnergy t := by
  obtain ⟨g, _, hg⟩ := exists_gauge_with_gram (curveGram t) (curveGram_posDef t ht)
  refine ⟨g, hg, ?_⟩
  rw [gauge_energy_gram, hg, curve_state_trace t (ne_of_lt ht), curve_input_trace,
    curve_output_trace t (ne_of_lt ht)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofNat, curveEnergy]
  ring

theorem displayed_normalized_remainder (t : ℝ) (ht0 : t ≠ 0) (ht : t ^ 2 ≠ 1) :
    (curveEnergy t - displayedQuadratic t) / t ^ 2 =
      t ^ 2 * (3 * t ^ 2 - 1) / (1 - t ^ 4) - 8 / (1 + t ^ 2) := by
  rw [displayed_remainder t ht]
  have hp : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + t ^ 2)
  have hm : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h4 : 1 - t ^ 4 ≠ 0 := by
    rw [show 1 - t ^ 4 = (1 - t ^ 2) * (1 + t ^ 2) by ring]
    exact mul_ne_zero hm hp
  field_simp [hp, h4, ht0]
  ring

theorem displayed_normalized_limit :
    Tendsto (fun t : ℝ => (curveEnergy t - displayedQuadratic t) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 (-8)) := by
  have hs : ContinuousAt (fun t : ℝ => t ^ 2) 0 := continuousAt_id.pow 2
  have h4 : ContinuousAt (fun t : ℝ => t ^ 4) 0 := continuousAt_id.pow 4
  have hc : ContinuousAt (fun t : ℝ =>
      t ^ 2 * (3 * t ^ 2 - 1) / (1 - t ^ 4) - 8 / (1 + t ^ 2)) 0 :=
    ((hs.mul ((continuousAt_const.mul hs).sub continuousAt_const)).div
      (continuousAt_const.sub h4) (by norm_num)).sub
      (continuousAt_const.div (continuousAt_const.add hs) (by norm_num))
  have hlim : Tendsto (fun t : ℝ =>
      t ^ 2 * (3 * t ^ 2 - 1) / (1 - t ^ 4) - 8 / (1 + t ^ 2))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 (-8)) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ : Set ℝ), t ^ 2 < 1 :=
    (hs.tendsto.eventually_lt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ : Set ℝ), t ≠ 0 := by
    simpa using (self_mem_nhdsWithin :
      ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ : Set ℝ), t ∈ ({0}ᶜ : Set ℝ))
  apply hlim.congr'
  filter_upwards [hsmall, hne] with t ht ht0
  exact (displayed_normalized_remainder t ht0 (ne_of_lt ht)).symm

theorem displayed_not_second_order :
    ¬ Tendsto (fun t : ℝ => (curveEnergy t - displayedQuadratic t) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 0) := by
  intro h
  have he := tendsto_nhds_unique displayed_normalized_limit h
  norm_num at he

theorem curve_minimal (t : ℝ) : (canonical 0 1 1 (unitPhase t)).Minimal := by
  apply canonical_minimal _ _ _ _ (by norm_num) (by norm_num)
  intro he
  have h := unitPhase_norm t
  rw [he, norm_zero] at h
  norm_num at h

theorem curve_baseline_balanced : (canonical 0 1 1 (unitPhase 0)).MomentZero := by
  rw [unitPhase_zero]
  change (canonical 0 1 1 1).moment = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [canonical, moment, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.conjTranspose_apply]

theorem curve_port_entries (t : ℝ) :
    ((canonical 0 1 1 (unitPhase t)).B * (canonical 0 1 1 (unitPhase t)).Bᴴ) 0 1 = 1 ∧
      ((canonical 0 1 1 (unitPhase t)).Cᴴ * (canonical 0 1 1 (unitPhase t)).C) 0 1 =
        unitPhase t := by
  norm_num [canonical, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]

theorem curve_omega (t : ℝ) : poleGap (0 : ℂ) 1 + ‖(1 : ℂ)‖ + ‖unitPhase t‖ = 3 := by
  norm_num [poleGap, unitPhase_norm]


theorem shear_norm_sq (t : ℝ) : ‖shear t‖ ^ 2 = t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, shear_normSq]

theorem curve_unperturbed_gram_energy (t : ℝ) :
    (canonical 0 1 1 (unitPhase t)).energy = 5 := by
  rw [energy_eq_sum_norm_sq]
  norm_num [canonical, Fin.sum_univ_two, Fin.sum_univ_one, unitPhase_norm]

theorem curveGram_zero : curveGram 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [curveGram, shear]

noncomputable def sourceQuadraticOnCurve (t : ℝ) : ℝ :=
  let v := canonical 0 1 1 (unitPhase t)
  v.energy + 2 * (shear t * ((v.B * v.Bᴴ) 0 1 - (v.Cᴴ * v.C) 0 1)).re +
    (poleGap (0 : ℂ) 1 + ‖(1 : ℂ)‖ + ‖unitPhase t‖) * ‖shear t‖ ^ 2

theorem sourceQuadraticOnCurve_eq (t : ℝ) :
    sourceQuadraticOnCurve t = displayedQuadratic t := by
  dsimp only [sourceQuadraticOnCurve]
  rw [curve_unperturbed_gram_energy, (curve_port_entries t).1, (curve_port_entries t).2,
    curve_omega, shear_norm_sq]
  rfl

def DisplayedSecondOrderOnCurve : Prop :=
  Tendsto (fun t : ℝ => (curveEnergy t - sourceQuadraticOnCurve t) / ‖shear t‖ ^ 2)
    (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 0)

theorem not_displayedSecondOrderOnCurve : ¬ DisplayedSecondOrderOnCurve := by
  unfold DisplayedSecondOrderOnCurve
  simp only [sourceQuadraticOnCurve_eq, shear_norm_sq]
  exact displayed_not_second_order

theorem unitPhase_tendsto_zero : Tendsto unitPhase (𝓝 0) (𝓝 1) := by
  have hs : ContinuousAt (fun t : ℝ => t ^ 2) 0 := continuousAt_id.pow 2
  have ha : ContinuousAt (fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2)) 0 :=
    (continuousAt_const.sub hs).div (continuousAt_const.add hs) (by norm_num)
  have hb : ContinuousAt (fun t : ℝ => 2 * t / (1 + t ^ 2)) 0 :=
    (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add hs) (by norm_num)
  have he : unitPhase = fun t : ℝ =>
      (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) +
        ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I := by
    funext t
    exact (Complex.re_add_im (unitPhase t)).symm
  have hc : ContinuousAt unitPhase 0 := by
    rw [he]
    exact (Complex.continuous_ofReal.continuousAt.comp ha).add
      ((Complex.continuous_ofReal.continuousAt.comp hb).mul continuousAt_const)
  simpa only [unitPhase_zero] using hc.tendsto

theorem shear_tendsto_zero : Tendsto shear (𝓝 0) (𝓝 0) := by
  have hc : Continuous shear := Complex.continuous_ofReal.mul continuous_const
  simpa [shear] using hc.tendsto 0

theorem corrected_normalized_limit :
    Tendsto (fun t : ℝ => (curveEnergy t - correctedQuadratic t) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 0) := by
  have hs : ContinuousAt (fun t : ℝ => t ^ 2) 0 := continuousAt_id.pow 2
  have h4 : ContinuousAt (fun t : ℝ => t ^ 4) 0 := continuousAt_id.pow 4
  have hc : ContinuousAt (fun t : ℝ => t ^ 2 * (3 * t ^ 2 - 1) / (1 - t ^ 4)) 0 :=
    (hs.mul ((continuousAt_const.mul hs).sub continuousAt_const)).div
      (continuousAt_const.sub h4) (by norm_num)
  have hlim : Tendsto (fun t : ℝ => t ^ 2 * (3 * t ^ 2 - 1) / (1 - t ^ 4))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ : Set ℝ), t ^ 2 < 1 :=
    (hs.tendsto.eventually_lt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ : Set ℝ), t ≠ 0 := by
    simpa using (self_mem_nhdsWithin :
      ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ : Set ℝ), t ∈ ({0}ᶜ : Set ℝ))
  apply hlim.congr'
  filter_upwards [hsmall, hne] with t ht ht0
  rw [corrected_remainder t (ne_of_lt ht)]
  have hp : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + t ^ 2)
  have hm : 1 - t ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr ht)
  have hn : 1 - t ^ 4 ≠ 0 := by
    rw [show 1 - t ^ 4 = (1 - t ^ 2) * (1 + t ^ 2) by ring]
    exact mul_ne_zero hm hp
  field_simp [hn, ht0]
  ring

end KempfNess.Shear.Counterexample
