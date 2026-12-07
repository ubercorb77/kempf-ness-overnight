import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Checked two-by-two inverse, state-congruence, trace, and balance certificates.
These are polynomial/rational identities over complex numbers; no external solver is trusted.
-/

namespace KempfNess.OrderTwo

open Matrix

theorem two_inverse (a b z w : ℂ) (hd : a * b - z * w ≠ 0) :
    (!![a, z; w, b] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![b / (a * b - z * w), -z / (a * b - z * w);
         -w / (a * b - z * w), a / (a * b - z * w)] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hd] <;> ring

theorem two_state_congruence (a b z w l₁ l₂ : ℂ) (hd : a * b - z * w ≠ 0) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![a, z; w, b]
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![l₁, 0; 0, l₂]
    G * A * G⁻¹ * Aᴴ * G - Aᴴ * G * A =
      ((l₁ - l₂) * (star l₁ - star l₂) / (a * b - z * w)) •
        !![a * z * w, a * b * z; a * b * w, b * z * w] := by
  dsimp only
  rw [two_inverse a b z w hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul] <;> field_simp [hd] <;> ring

theorem diagonal_balance_certificate (D p q c s Q z w : ℂ)
    (hc : c ^ 2 - s ^ 2 = 1)
    (hroot : (D * c + p + q) * s = Q * c)
    (hzw : z * w = p * q * s ^ 2)
    (hsum : z + w = -Q * s) :
    D * p * c * s ^ 2 + (p * c + z) * (p * c + w) - p ^ 2 = 0 := by
  linear_combination p ^ 2 * hc + p * s * hroot + hzw + p * c * hsum

theorem off_diagonal_balance_certificate (D p q c s z r : ℂ)
    (hc : c ^ 2 - s ^ 2 = 1)
    (hscale : (D * c + p + q) * z = c * (r - p * q))
    (hzsq : z ^ 2 = -r * s ^ 2) :
    D * c ^ 2 * z + (p * c + z) * (q * c + z) - r = 0 := by
  linear_combination c * hscale + hzsq + r * hc

theorem two_state_hyperbolic (p q c s z w l₁ l₂ : ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hc : c ^ 2 - s ^ 2 = 1) (hz : z * w = p * q * s ^ 2) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![p * c, z; w, q * c]
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![l₁, 0; 0, l₂]
    let D := (l₁ - l₂) * (star l₁ - star l₂)
    G * A * G⁻¹ * Aᴴ * G - Aᴴ * G * A =
      !![D * p * c * s ^ 2, D * c ^ 2 * z;
         D * c ^ 2 * w, D * q * c * s ^ 2] := by
  have hd : (p * c) * (q * c) - z * w = p * q := by
    linear_combination p * q * hc - hz
  dsimp only
  rw [two_state_congruence (p * c) (q * c) z w l₁ l₂
    (by rw [hd]; exact mul_ne_zero hp hq), hd]
  have h0 : (p * c) * z * w = p * c * (p * q * s ^ 2) := by
    rw [mul_assoc, hz]
  have h1 : (q * c) * z * w = q * c * (p * q * s ^ 2) := by
    rw [mul_assoc, hz]
  rw [h0, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.smul_apply, smul_eq_mul] <;> field_simp <;> ring

theorem two_state_trace (a b z w l₁ l₂ : ℂ) (hd : a * b - z * w ≠ 0) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![a, z; w, b]
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![l₁, 0; 0, l₂]
    Matrix.trace (Aᴴ * G * A * G⁻¹) =
      (a * b * (star l₁ * l₁ + star l₂ * l₂) -
        z * w * (star l₁ * l₂ + star l₂ * l₁)) / (a * b - z * w) := by
  dsimp only
  rw [two_inverse a b z w hd]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Matrix.conjTranspose_apply]
  field_simp [hd]
  ring

theorem two_state_trace_hyperbolic (p q c s z w l₁ l₂ : ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hc : c ^ 2 - s ^ 2 = 1) (hz : z * w = p * q * s ^ 2) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![p * c, z; w, q * c]
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![l₁, 0; 0, l₂]
    Matrix.trace (Aᴴ * G * A * G⁻¹) =
      star l₁ * l₁ + star l₂ * l₂ +
      ((l₁ - l₂) * (star l₁ - star l₂)) * s ^ 2 := by
  have hd : (p * c) * (q * c) - z * w = p * q := by
    linear_combination p * q * hc - hz
  have hcc : c ^ 2 = s ^ 2 + 1 := by linear_combination hc
  dsimp only
  rw [two_state_trace (p * c) (q * c) z w l₁ l₂
    (by rw [hd]; exact mul_ne_zero hp hq), hd, hz]
  calc
    _ = c ^ 2 * (star l₁ * l₁ + star l₂ * l₂) -
        s ^ 2 * (star l₁ * l₂ + star l₂ * l₁) := by field_simp; ring
    _ = _ := by rw [hcc]; ring

theorem two_output_trace (a b z w r₁ r₂ : ℂ) (hd : a * b - z * w ≠ 0) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![a, z; w, b]
    let C : Matrix (Fin 1) (Fin 2) ℂ := !![r₁, r₂]
    Matrix.trace (C * G⁻¹ * Cᴴ) =
      (b * (star r₁ * r₁) + a * (star r₂ * r₂) -
        (z * (r₁ * star r₂) + w * (r₂ * star r₁))) / (a * b - z * w) := by
  dsimp only
  rw [two_inverse a b z w hd]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.conjTranspose_apply]
  field_simp [hd]
  ring

end KempfNess.OrderTwo
