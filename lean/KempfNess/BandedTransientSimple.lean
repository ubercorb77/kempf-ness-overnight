import KempfNess.BandedTransient
import KempfNess.PackedCalculus

/-! An exact positive-off-diagonal witness has distinct stable eigenvalues and excessive Euclidean amplification. -/

namespace KempfNess.BandedTransient

open Matrix
open scoped Matrix.Norms.Elementwise ENNReal NNReal

noncomputable def normalizedPacked {n : ℕ} (d : PackedTridiagonal n) : PackedTridiagonal n :=
  let s : ℂ := (((9/10 : ℝ) / (spectralRadius ℂ d.decode).toReal : ℝ) : ℂ)
  ⟨s • d.sub, s • d.main, s • d.sup⟩

theorem normalizedPacked_decode {n : ℕ} (d : PackedTridiagonal n) :
    (normalizedPacked d).decode = normalizedTruth d := PackedTridiagonal.decode_smul d _

theorem two_spectrum_of_det (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ)
    (hd : ∀ z : ℂ, (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - A).det = (z-a)*(z-b)) :
    spectrum ℂ A = {a, b} := by
  ext z
  simp [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hd,
    isUnit_iff_ne_zero, mul_eq_zero, sub_eq_zero]
  tauto

noncomputable def simpleWitness (g : ℝ) : PackedTridiagonal 1 :=
  rawTruth g (fun _ => 10 * ((1/10000) / Real.exp (-g) - 1))
    (fun _ => 10 * (100 / Real.exp g - 1)) (fun _ => 10/3) (fun _ => 0)

theorem simpleWitness_decode (g : ℝ) :
    (simpleWitness g).decode = !![(1 : ℂ), 100; 1/10000, 1] := by
  have hs (a t : ℝ) : Real.exp t * (1 + (1/10) * (10 * (a / Real.exp t - 1))) = a := by
    field_simp [Real.exp_ne_zero]
    <;> ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PackedTridiagonal.decode, simpleWitness, rawTruth, hs, Matrix.single]

theorem simpleWitness_spectrum (g : ℝ) :
    spectrum ℂ (simpleWitness g).decode = {(11/10 : ℂ), 9/10} := by
  apply two_spectrum_of_det
  intro z
  rw [simpleWitness_decode]
  norm_num [Matrix.det_fin_two, Matrix.algebraMap_matrix_apply]
  ring

theorem simpleWitness_spectralRadius (g : ℝ) :
    spectralRadius ℂ (simpleWitness g).decode = (11/10 : ℝ≥0∞) := by
  rw [spectralRadius, simpleWitness_spectrum, iSup_insert, iSup_singleton]
  norm_num
  exact ENNReal.div_le_div_right (by norm_num : (9 : ℝ≥0∞) ≤ 11) 10

theorem simpleNormalizedWitness (g : ℝ) :
    normalizedTruth (simpleWitness g) = !![(9/11 : ℂ), 900/11; 9/110000, 9/11] := by
  rw [normalizedTruth, simpleWitness_spectralRadius, simpleWitness_decode]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem simpleNormalizedWitness_spectrum (g : ℝ) :
    spectrum ℂ (normalizedTruth (simpleWitness g)) = {(9/10 : ℂ), 81/110} := by
  apply two_spectrum_of_det
  intro z
  rw [simpleNormalizedWitness]
  norm_num [Matrix.det_fin_two, Matrix.algebraMap_matrix_apply]
  ring

theorem simpleNormalizedWitness_spectralRadius (g : ℝ) :
    spectralRadius ℂ (normalizedTruth (simpleWitness g)) = (9/10 : ℝ≥0∞) := by
  rw [spectralRadius, simpleNormalizedWitness_spectrum, iSup_insert, iSup_singleton]
  norm_num
  calc
    (81/110 : ℝ≥0∞) ≤ 99/110 := ENNReal.div_le_div_right (by norm_num) 110
    _ = 9/10 := by
      have h := ENNReal.mul_div_mul_right 9 10 (c := 11) (by norm_num) (by norm_num)
      norm_num at h
      exact h

theorem simpleNormalizedWitness_output_lower (g : ℝ) :
    (900/11 : ℝ) ≤ ‖action (normalizedTruth (simpleWitness g)) input‖ := by
  have h := PiLp.norm_apply_le (action (normalizedTruth (simpleWitness g)) input) 0
  have he : action (normalizedTruth (simpleWitness g)) input 0 = (900/11 : ℂ) := by
    rw [simpleNormalizedWitness]
    norm_num [action, input, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.single, Pi.single_apply]
  rw [he] at h
  norm_num at h
  exact h

theorem simple_source_counterexample :
    spectralRadius ℂ (normalizedPacked (simpleWitness (asymmetry 2))).decode = (9/10 : ℝ≥0∞) ∧
    spectrum ℂ (normalizedPacked (simpleWitness (asymmetry 2))).decode = {(9/10 : ℂ), 81/110} ∧
    (9/10 : ℂ) ≠ 81/110 ∧ ‖input‖ = 1 ∧
    Real.exp 3 < ‖action (normalizedPacked (simpleWitness (asymmetry 2))).decode input‖ := by
  rw [normalizedPacked_decode]
  refine ⟨simpleNormalizedWitness_spectralRadius _, simpleNormalizedWitness_spectrum _,
    by norm_num, input_norm, ?_⟩
  linarith [simpleNormalizedWitness_output_lower (asymmetry 2), exp_three_lt_twenty_seven]

theorem asymmetry_exponential_cap {n : ℕ} (hn : 0 < n) :
    Real.exp (asymmetry n * n) ≤ Real.exp 3 :=
  Real.exp_le_exp.mpr (asymmetry_cap hn).2

end KempfNess.BandedTransient
