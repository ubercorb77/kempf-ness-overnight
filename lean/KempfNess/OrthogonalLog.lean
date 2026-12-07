import Mathlib.LinearAlgebra.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

/-!
The native logarithm of a positive complex-orthogonal matrix is i times a real skew matrix.
-/

namespace KempfNess.OrthogonalLog
open Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexOrder

theorem hermitian_exp_injective {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (he : exp ℂ H = exp ℂ K) : H = K := by
  have hr : exp ℝ H = exp ℝ K := by
    simpa only [NormedSpace.exp_eq_exp ℝ ℂ] using he
  calc
    H = CFC.log (exp ℝ H) := (CFC.log_exp H hH).symm
    _ = CFC.log (exp ℝ K) := congrArg CFC.log hr
    _ = K := CFC.log_exp K hK

theorem positive_exp_log {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (hE : E.PosDef) :
    exp ℂ (CFC.log E) = E := by
  rw [NormedSpace.exp_eq_exp ℂ ℝ]
  apply CFC.exp_log E ?_ hE.isHermitian
  intro x hx
  rw [hE.isHermitian.eigenvalues_eq_spectrum_real] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hE.eigenvalues_pos i

theorem positive_log_hermitian {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) :
    (CFC.log E).IsHermitian := IsSelfAdjoint.log

theorem positive_orthogonal_log_skew {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.PosDef) (ho : E * Eᵀ = 1) : (CFC.log E)ᵀ = -CFC.log E := by
  have hi : E⁻¹ = Eᵀ := Matrix.inv_eq_right_inv ho
  apply hermitian_exp_injective _ _ (positive_log_hermitian E).transpose
    (positive_log_hermitian E).neg
  rw [Matrix.exp_transpose, Matrix.exp_neg, positive_exp_log E hE, hi]

theorem hermitian_skew_entries_pure_imaginary {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ)
    (hL : L.IsHermitian) (hs : Lᵀ = -L) (i j : Fin n) : (L i j).re = 0 := by
  have he : L.map star = -L := by
    rw [← Matrix.conjTranspose_transpose, hL.eq, hs]
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).re) he
  simp only [Matrix.map_apply, Complex.star_def, Complex.conj_re,
    Matrix.neg_apply, Complex.neg_re] at hij
  linarith

theorem imaginaryPart_skew {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ)
    (hs : Lᵀ = -L) : (L.map Complex.im)ᵀ = -(L.map Complex.im) := by
  ext i j
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).im) hs
  simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply, Complex.neg_im] using he

theorem hermitian_skew_eq_i_imaginaryPart {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ)
    (hL : L.IsHermitian) (hs : Lᵀ = -L) :
    L = Complex.I • (L.map Complex.im).map Complex.ofReal := by
  ext i j
  apply Complex.ext
  · simp [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      hermitian_skew_entries_pure_imaginary L hL hs i j]
  · simp [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

theorem positive_orthogonal_exists_real_skew_exp {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : E.PosDef) (ho : E * Eᵀ = 1) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ,
      Kᵀ = -K ∧ exp ℂ (Complex.I • K.map Complex.ofReal) = E := by
  have hs := positive_orthogonal_log_skew E hE ho
  refine ⟨(CFC.log E).map Complex.im, imaginaryPart_skew _ hs, ?_⟩
  rw [← hermitian_skew_eq_i_imaginaryPart _ (positive_log_hermitian E) hs]
  exact positive_exp_log E hE

end KempfNess.OrthogonalLog
