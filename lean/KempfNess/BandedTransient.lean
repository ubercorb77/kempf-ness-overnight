import KempfNess.PackedTridiagonal
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic

/-! The exact sampler and native spectral normalization do not imply a uniform exp(3) transient bound. -/

namespace KempfNess.BandedTransient

open Matrix
open scoped Matrix.Norms.Elementwise ENNReal NNReal

noncomputable def asymmetry (n : ℕ) : ℝ := min (2/5) (3/(n : ℝ))

noncomputable def rawTruth {n : ℕ} (g : ℝ)
    (rsub rsup : Fin n → ℝ) (rre rim : Fin (n+1) → ℝ) : PackedTridiagonal n :=
  ⟨fun j => (Real.exp (-g) * (1 + (1/10) * rsub j) : ℝ),
   fun j => (3/10 : ℂ) * ((rre j : ℂ) + Complex.I * (rim j : ℂ)),
   fun j => (Real.exp g * (1 + (1/10) * rsup j) : ℝ)⟩

noncomputable def normalizedTruth {n : ℕ} (d : PackedTridiagonal n) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  (((9/10 : ℝ) / (spectralRadius ℂ d.decode).toReal : ℝ) : ℂ) • d.decode

theorem asymmetry_two : asymmetry 2 = 2/5 := by norm_num [asymmetry]

theorem asymmetry_cap {n : ℕ} (hn : 0 < n) :
    0 ≤ asymmetry n ∧ asymmetry n * n ≤ 3 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · exact le_min (by norm_num) (div_nonneg (by norm_num) hp.le)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans_eq
      (div_mul_cancel₀ 3 (ne_of_gt hp))

noncomputable def rawWitness (g : ℝ) : PackedTridiagonal 1 :=
  rawTruth g (fun _ => -10) (fun _ => 10 * (100 / Real.exp g - 1))
    (fun _ => 10/3) (fun _ => 0)

theorem rawWitness_decode (g : ℝ) :
    (rawWitness g).decode = !![(1 : ℂ), 100; 0, 1] := by
  have hs : Real.exp g * (1 + (1/10) * (10 * (100 / Real.exp g - 1))) = 100 := by
    field_simp [Real.exp_ne_zero]
    <;> ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PackedTridiagonal.decode, rawWitness, rawTruth, hs, Matrix.single]

theorem upper_spectrum (a b : ℂ) :
    spectrum ℂ !![a, b; 0, a] = {a} := by
  ext z
  simp [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two,
    Matrix.algebraMap_matrix_apply, isUnit_iff_ne_zero, mul_eq_zero, sub_eq_zero]

theorem upper_spectralRadius (a b : ℂ) :
    spectralRadius ℂ !![a, b; 0, a] = (‖a‖₊ : ℝ≥0∞) := by
  simp [spectralRadius, upper_spectrum]

theorem rawWitness_spectralRadius (g : ℝ) :
    spectralRadius ℂ (rawWitness g).decode = 1 := by
  rw [rawWitness_decode, upper_spectralRadius]
  simp

theorem normalizedWitness (g : ℝ) :
    normalizedTruth (rawWitness g) = !![(9/10 : ℂ), 90; 0, 9/10] := by
  rw [normalizedTruth, rawWitness_spectralRadius, rawWitness_decode]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem normalizedWitness_spectrum (g : ℝ) :
    spectrum ℂ (normalizedTruth (rawWitness g)) = {(9/10 : ℂ)} := by
  rw [normalizedWitness, upper_spectrum]

theorem normalizedWitness_spectralRadius (g : ℝ) :
    spectralRadius ℂ (normalizedTruth (rawWitness g)) = (9/10 : ℝ≥0∞) := by
  rw [normalizedWitness, upper_spectralRadius]
  norm_num

noncomputable def input : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

noncomputable def action (A : Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (A *ᵥ (fun i => x i))

theorem input_norm : ‖input‖ = 1 := by simp [input]

theorem normalizedWitness_output_lower (g : ℝ) :
    90 ≤ ‖action (normalizedTruth (rawWitness g)) input‖ := by
  have h := PiLp.norm_apply_le (action (normalizedTruth (rawWitness g)) input) 0
  have he : action (normalizedTruth (rawWitness g)) input 0 = (90 : ℂ) := by
    rw [normalizedWitness]
    norm_num [action, input, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.single, Pi.single_apply]
  rw [he] at h
  norm_num at h
  exact h

theorem exp_three_lt_twenty_seven : Real.exp 3 < 27 := by
  calc
    Real.exp 3 = (Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
    _ < (3 : ℝ)^3 := by
      gcongr
      exact Real.exp_one_lt_d9.trans (by norm_num)
    _ = 27 := by norm_num

theorem source_transient_bound_false :
    ¬ (∀ (rsub rsup : Fin 1 → ℝ) (rre rim : Fin 2 → ℝ)
      (x : EuclideanSpace ℂ (Fin 2)), ‖x‖ = 1 →
      ‖action (normalizedTruth (rawTruth (asymmetry 2) rsub rsup rre rim)) x‖ ≤ Real.exp 3) := by
  intro h
  have hb := h (fun _ => -10) (fun _ => 10 * (100 / Real.exp (asymmetry 2) - 1))
    (fun _ => 10/3) (fun _ => 0) input input_norm
  change ‖action (normalizedTruth (rawWitness (asymmetry 2))) input‖ ≤ Real.exp 3 at hb
  linarith [normalizedWitness_output_lower (asymmetry 2), exp_three_lt_twenty_seven]

end KempfNess.BandedTransient
