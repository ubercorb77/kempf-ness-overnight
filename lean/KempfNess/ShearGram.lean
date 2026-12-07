import KempfNess.OrderTwoAlgebra
import KempfNess.OrderTwoGram
import KempfNess.GaugeGram

/-!
Exact two-state Gram energy, with arbitrary finite input/output dimensions.
The normalized Gram matrix has upper-right entry g and lower-left entry its
conjugate. Positive Gram matrices are linked to actual realization gauges.
-/

namespace KempfNess.Shear

open Matrix OrderTwo Realization Filter
open scoped ComplexOrder Topology

noncomputable def shearGram (g : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, g; star g, 1]

theorem shearGram_posDef (g : ℂ) (hg : Complex.normSq g < 1) : (shearGram g).PosDef := by
  apply hermitian_two_posDef 1 1 g (by norm_num)
  simpa only [one_mul] using sub_pos.mpr hg

theorem conj_product (g : ℂ) : g * star g = (Complex.normSq g : ℂ) := by
  have he : (Complex.normSq g : ℂ) = star g * g := Complex.normSq_eq_conj_mul_self
  simpa only [mul_comm] using he.symm

theorem shearGram_inv (g : ℂ) (hg : Complex.normSq g ≠ 1) :
    (shearGram g)⁻¹ = ((1 / (1 - Complex.normSq g) : ℝ) : ℂ) • shearGram (-g) := by
  have hd : (1 : ℂ) * 1 - g * star g ≠ 0 := by
    rw [conj_product, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hg)
  rw [shearGram, two_inverse 1 1 g (star g) hd]
  simp only [conj_product]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearGram, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv,
      Complex.ofReal_sub, mul_comm]

theorem trace_shear (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) (g : ℂ) :
    (Matrix.trace (shearGram g * M)).re =
      (M 0 0).re + (M 1 1).re + 2 * (star g * M 0 1).re := by
  have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, shearGram, Fin.sum_univ_two,
    h10, Complex.star_def, Complex.mul_re]
  ring

theorem trace_inverse_shear (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    (g : ℂ) (hg : Complex.normSq g ≠ 1) :
    (Matrix.trace ((shearGram g)⁻¹ * M)).re =
      ((M 0 0).re + (M 1 1).re - 2 * (star g * M 0 1).re) /
        (1 - Complex.normSq g) := by
  rw [shearGram_inv g hg, Matrix.smul_mul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, trace_shear M hM (-g), star_neg, neg_mul, Complex.neg_re]
  ring

theorem diagonal_two (a b : ℂ) :
    Matrix.diagonal ![a, b] = (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem poleGap_complex (l₁ l₂ : ℂ) :
    (poleGap l₁ l₂ : ℂ) =
      star l₁ * l₁ + star l₂ * l₂ - (star l₁ * l₂ + star l₂ * l₁) := by
  unfold poleGap
  rw [← Complex.normSq_eq_norm_sq]
  have he : (Complex.normSq (l₁ - l₂) : ℂ) = star (l₁ - l₂) * (l₁ - l₂) :=
    Complex.normSq_eq_conj_mul_self
  rw [he, star_sub]
  ring

theorem trace_state_shear (l₁ l₂ g : ℂ) (hg : Complex.normSq g ≠ 1) :
    (Matrix.trace ((Matrix.diagonal ![l₁, l₂])ᴴ * shearGram g *
      Matrix.diagonal ![l₁, l₂] * (shearGram g)⁻¹)).re =
      Complex.normSq l₁ + Complex.normSq l₂ +
        poleGap l₁ l₂ * Complex.normSq g / (1 - Complex.normSq g) := by
  have hd : (1 : ℂ) * 1 - g * star g ≠ 0 := by
    rw [conj_product, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hg)
  have h1 : (Complex.normSq l₁ : ℂ) = star l₁ * l₁ := Complex.normSq_eq_conj_mul_self
  have h2 : (Complex.normSq l₂ : ℂ) = star l₂ * l₂ := Complex.normSq_eq_conj_mul_self
  have hn : (1 : ℂ) - (Complex.normSq g : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hg)
  rw [diagonal_two, shearGram, two_state_trace 1 1 g (star g) l₁ l₂ hd]
  have he : ((1 : ℂ) * 1 * (star l₁ * l₁ + star l₂ * l₂) -
      g * star g * (star l₁ * l₂ + star l₂ * l₁)) / (1 * 1 - g * star g) =
      ((Complex.normSq l₁ + Complex.normSq l₂ +
        poleGap l₁ l₂ * Complex.normSq g / (1 - Complex.normSq g) : ℝ) : ℂ) := by
    push_cast
    rw [h1, h2, poleGap_complex, conj_product]
    field_simp [hn]
    ring
  rw [he, Complex.ofReal_re]

noncomputable def gramEnergy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (v.Aᴴ * G * v.A * G⁻¹) + Matrix.trace (v.Bᴴ * G * v.B) +
    Matrix.trace (v.C * G⁻¹ * v.Cᴴ)).re

theorem gramEnergy_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (h : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge h v).energy = gramEnergy v ((h : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (h : Matrix (Fin n) (Fin n) ℂ)) := gauge_energy_gram v h

noncomputable def inputGram {n m p : ℕ} (v : KempfNess.Realization n m p) := v.B * v.Bᴴ

noncomputable def outputGram {n m p : ℕ} (v : KempfNess.Realization n m p) := v.Cᴴ * v.C

noncomputable def portTrace (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (M 0 0).re + (M 1 1).re

theorem gramEnergy_shear {m p : ℕ} (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ)
    (hA : v.A = Matrix.diagonal ![l₁, l₂]) (g : ℂ) (hg : Complex.normSq g ≠ 1) :
    gramEnergy v (shearGram g) =
      Complex.normSq l₁ + Complex.normSq l₂ +
      poleGap l₁ l₂ * Complex.normSq g / (1 - Complex.normSq g) +
      portTrace (inputGram v) + 2 * (star g * inputGram v 0 1).re +
      (portTrace (outputGram v) - 2 * (star g * outputGram v 0 1).re) /
        (1 - Complex.normSq g) := by
  have hb : Matrix.trace (v.Bᴴ * shearGram g * v.B) =
      Matrix.trace (shearGram g * inputGram v) := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    simp only [inputGram, Matrix.mul_assoc]
  have hc : Matrix.trace (v.C * (shearGram g)⁻¹ * v.Cᴴ) =
      Matrix.trace ((shearGram g)⁻¹ * outputGram v) := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    simp only [outputGram, Matrix.mul_assoc]
  simp only [gramEnergy, Complex.add_re, hA, hb, hc,
    trace_state_shear l₁ l₂ g hg,
    trace_shear (inputGram v) (isHermitian_mul_conjTranspose_self v.B) g,
    trace_inverse_shear (outputGram v) (isHermitian_transpose_mul_self v.C) g hg,
    portTrace]
  ring

theorem gramEnergy_one {n m p : ℕ} (v : KempfNess.Realization n m p) :
    gramEnergy v 1 = v.energy := by
  simpa using (gramEnergy_gauge v (1 : (Matrix (Fin n) (Fin n) ℂ)ˣ)).symm

@[simp] theorem shearGram_zero : shearGram 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearGram]

theorem energy_diagonal_base {m p : ℕ} (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ)
    (hA : v.A = Matrix.diagonal ![l₁, l₂]) :
    v.energy = Complex.normSq l₁ + Complex.normSq l₂ +
      portTrace (inputGram v) + portTrace (outputGram v) := by
  have he := gramEnergy_shear v l₁ l₂ hA 0 (by norm_num)
  simpa only [shearGram_zero, gramEnergy_one, Complex.normSq_zero, mul_zero, sub_zero,
    zero_div, add_zero, star_zero, zero_mul, Complex.zero_re, div_one] using he

noncomputable def stiffness {m p : ℕ} (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ) : ℝ :=
  poleGap l₁ l₂ + portTrace (outputGram v)

theorem output_portTrace_nonneg {m p : ℕ} (v : KempfNess.Realization 2 m p) :
    0 ≤ portTrace (outputGram v) := by
  have he : portTrace (outputGram v) = (Matrix.trace (v.Cᴴ * v.C)).re := by
    simp [portTrace, outputGram, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [he, ← frobenius_eq_trace]
  exact frobenius_self_re_nonneg v.C

theorem stiffness_pos {m p : ℕ} (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ)
    (hl : l₁ ≠ l₂) : 0 < stiffness v l₁ l₂ :=
  add_pos_of_pos_of_nonneg (poleGap_pos hl) (output_portTrace_nonneg v)

theorem stiffness_eq_source {m p : ℕ} (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ)
    (σ₁ σ₂ : ℝ) (h1 : (outputGram v 0 0).re = σ₁) (h2 : (outputGram v 1 1).re = σ₂) :
    stiffness v l₁ l₂ = poleGap l₁ l₂ + σ₁ + σ₂ := by
  simp only [stiffness, portTrace, h1, h2]
  ring

end KempfNess.Shear
