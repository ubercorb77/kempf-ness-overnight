import KempfNess.GramNormal
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

/-!
An actual half-exponential gauge for every real skew parameter, with exact Gram and orthogonality.
-/

namespace KempfNess.SkewExponential
open Matrix Realization GramNormal NormedSpace
open scoped ComplexOrder Matrix.Norms.Operator

noncomputable def generator {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ := Complex.I • K.map Complex.ofReal

theorem generator_transpose {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (generator K)ᵀ = -generator K := by
  ext i j
  have he : K j i = -K i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hK
  simp only [generator, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.neg_apply, smul_eq_mul, he, Complex.ofReal_neg, mul_neg]

theorem generator_hermitian {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (generator K).IsHermitian := by
  change (generator K)ᴴ = generator K
  ext i j
  have he : K j i = -K i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hK
  simp [generator, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, he, mul_comm]

noncomputable def halfGauge {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ := (Matrix.isUnit_exp ℂ ((1/2 : ℂ) • H)).unit

theorem halfGauge_val {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    (halfGauge H : Matrix (Fin n) (Fin n) ℂ) = exp ℂ ((1/2 : ℂ) • H) :=
  (Matrix.isUnit_exp ℂ ((1/2 : ℂ) • H)).unit_spec

theorem half_hermitian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    ((1/2 : ℂ) • H).IsHermitian := by
  change ((1/2 : ℂ) • H)ᴴ = (1/2 : ℂ) • H
  rw [Matrix.conjTranspose_smul, hH.eq]
  norm_num

theorem halfGauge_gram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    frameGram (halfGauge H) = exp ℂ H := by
  rw [frameGram, halfGauge_val, (Matrix.IsHermitian.exp ℂ (half_hermitian H hH)).eq]
  have he : (1/2 : ℂ) • H + (1/2 : ℂ) • H = H := by
    rw [← add_smul]
    norm_num
  rw [← Matrix.exp_add_of_commute ℂ _ _ (Commute.refl _), he]

theorem halfGauge_orthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᵀ = -H) :
    (halfGauge H : Matrix (Fin n) (Fin n) ℂ)ᵀ *
      (halfGauge H : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [halfGauge_val, ← Matrix.exp_transpose, Matrix.transpose_smul, hH, smul_neg,
    Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp ℂ ((1/2 : ℂ) • H)))

theorem exp_generator_posDef {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (exp ℂ (generator K)).PosDef := by
  rw [← halfGauge_gram _ (generator_hermitian K hK)]
  exact gauge_gram_posDef _

theorem exp_generator_orthogonal {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    exp ℂ (generator K) * (exp ℂ (generator K))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, generator_transpose K hK, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp ℂ (generator K)))

end KempfNess.SkewExponential
