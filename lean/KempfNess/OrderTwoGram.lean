import KempfNess.OrderTwoResidues
import KempfNess.GaugeGram
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
The displayed order-two Gram matrix is positive definite with determinant
|r1||r2|. Its normalized shear is tanh(t), including the zero-shear endpoint.
-/

namespace KempfNess.OrderTwo

open Matrix Realization
open scoped ComplexOrder

theorem hermitian_two_posDef (a b : ℝ) (z : ℂ) (ha : 0 < a)
    (hd : 0 < a * b - Complex.normSq z) :
    ( !![(a : ℂ), z; star z, (b : ℂ)]).PosDef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, z / a; 0, 1]
  let d : Fin 2 → ℂ := ![(a : ℂ), ((a * b - Complex.normSq z) / a : ℝ)]
  have hL : Function.Injective L.mulVec := by
    intro x y h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
    funext i
    fin_cases i
    · rw [h₁] at h₀
      exact add_right_cancel h₀
    · exact h₁
  have hdpos : (Matrix.diagonal d).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · change (0 : ℂ) < (a : ℂ)
      exact_mod_cast ha
    · change (0 : ℂ) < (((a * b - Complex.normSq z) / a : ℝ) : ℂ)
      exact_mod_cast div_pos hd ha
  have hn : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hz : (Complex.normSq z : ℂ) = star z * z := by
    exact Complex.normSq_eq_conj_mul_self
  have he : Lᴴ * Matrix.diagonal d * L = !![(a : ℂ), z; star z, (b : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, d, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, hz] <;>
      field_simp [hn]
  rw [← he]
  exact hdpos.conjTranspose_mul_mul_same hL

noncomputable def gramData (D : ℝ) (r₁ r₂ : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((‖r₁‖ * Real.cosh t : ℝ) : ℂ), shearEntry D r₁ r₂ t;
     star (shearEntry D r₁ r₂ t), ((‖r₂‖ * Real.cosh t : ℝ) : ℂ)]

theorem gram_real_det (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    (‖r₁‖ * Real.cosh t) * (‖r₂‖ * Real.cosh t) -
      Complex.normSq (shearEntry D r₁ r₂ t) = ‖r₁‖ * ‖r₂‖ := by
  rw [shearEntry_normSq D hD r₁ r₂ t ht]
  linear_combination (‖r₁‖ * ‖r₂‖) * (Real.cosh_sq_sub_sinh_sq t)

theorem gram_posDef (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (hr₁ : r₁ ≠ 0)
    (hr₂ : r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    (gramData D r₁ r₂ t).PosDef := by
  apply hermitian_two_posDef
  · exact mul_pos (norm_pos_iff.mpr hr₁) (Real.cosh_pos t)
  · rw [gram_real_det D hD r₁ r₂ t ht]
    exact mul_pos (norm_pos_iff.mpr hr₁) (norm_pos_iff.mpr hr₂)

theorem gram_det (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    (gramData D r₁ r₂ t).det = ((‖r₁‖ * ‖r₂‖ : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  change ((‖r₁‖ * Real.cosh t : ℝ) : ℂ) * ((‖r₂‖ * Real.cosh t : ℝ) : ℂ) -
    shearEntry D r₁ r₂ t * star (shearEntry D r₁ r₂ t) = _
  have hz : (Complex.normSq (shearEntry D r₁ r₂ t) : ℂ) =
      star (shearEntry D r₁ r₂ t) * shearEntry D r₁ r₂ t :=
    Complex.normSq_eq_conj_mul_self
  rw [mul_comm (shearEntry D r₁ r₂ t), ← hz]
  exact_mod_cast gram_real_det D hD r₁ r₂ t ht

theorem gram_normalized_shear (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    ‖shearEntry D r₁ r₂ t‖ /
      Real.sqrt ((‖r₁‖ * Real.cosh t) * (‖r₂‖ * Real.cosh t)) = Real.tanh t := by
  have hpq : 0 < ‖r₁‖ * ‖r₂‖ := mul_pos (norm_pos_iff.mpr hr₁) (norm_pos_iff.mpr hr₂)
  have he : (‖r₁‖ * Real.cosh t) * (‖r₂‖ * Real.cosh t) =
      (‖r₁‖ * ‖r₂‖) * Real.cosh t ^ 2 := by ring
  rw [shearEntry_norm D hD r₁ r₂ t ht0 ht, he, Real.sqrt_mul hpq.le,
    Real.sqrt_sq (Real.cosh_pos t).le, Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpq)]
  ring

theorem zero_shear_gram (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (hQ : residueShear r₁ r₂ = 0)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    gramData D r₁ r₂ t = Matrix.diagonal ![(‖r₁‖ : ℂ), (‖r₂‖ : ℂ)] := by
  have he := zero_shear_root D hD r₁ r₂ t hQ ht
  subst t
  have hn := shearEntry_norm D hD r₁ r₂ 0 le_rfl ht
  simp only [Real.sinh_zero, mul_zero, norm_eq_zero] at hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramData, hn]

end KempfNess.OrderTwo
