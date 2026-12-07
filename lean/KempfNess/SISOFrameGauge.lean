import KempfNess.SISOFrameDeterminant
import Mathlib.Data.Matrix.Kronecker

/-! Native state-adjoint and realization gauge matrices both have determinant one in SISO dimensions. -/

namespace KempfNess.SISOFrame

open Matrix Realization

def flatVector {n : ℕ} (v : KempfNess.Realization n 1 1) : Index n → ℂ :=
  v.vector ∘ (rowEquiv n).symm

noncomputable def adjointMatrix {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (StateIndex n) (StateIndex n) ℂ :=
  Matrix.kronecker (g : Matrix (Fin n) (Fin n) ℂ)
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ

theorem adjointMatrix_mulVec {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    adjointMatrix g *ᵥ stateVector X = stateVector (conjugate g X) := by
  funext ⟨i,j⟩
  simp only [adjointMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker, Matrix.kroneckerMap, Matrix.transpose_apply, stateVector, conjugate, Matrix.mul_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  change ((g : Matrix (Fin n) (Fin n) ℂ) i a *
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) b j) * X a b = _
  ring

theorem adjointMatrix_det {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (adjointMatrix g).det = 1 := by
  rw [adjointMatrix, Matrix.kronecker, Matrix.det_kronecker, Matrix.det_transpose]
  simp only [Fintype.card_fin]
  rw [← mul_pow, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_pow]

noncomputable def ambientMatrix {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Index n) (Index n) ℂ :=
  Matrix.fromBlocks (adjointMatrix g) 0 0
    (Matrix.fromBlocks (g : Matrix (Fin n) (Fin n) ℂ) 0 0
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ)

theorem ambientMatrix_flatVector {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (v : KempfNess.Realization n 1 1) :
    ambientMatrix g *ᵥ flatVector v = flatVector (gauge g v) := by
  funext a
  rcases a with ⟨i,j⟩ | (i | j)
  · simpa [ambientMatrix, flatVector, rowEquiv, Equiv.symm, Realization.gauge, vector,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Function.comp_def, stateVector] using congrFun (adjointMatrix_mulVec g v.A) (i,j)
  · simp [ambientMatrix, flatVector, rowEquiv, Equiv.symm, Realization.gauge, vector,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Function.comp_def, Matrix.mul_apply]
  · simp [ambientMatrix, flatVector, rowEquiv, Equiv.symm, Realization.gauge, vector,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Function.comp_def, Matrix.mul_apply, mul_comm]

theorem ambientMatrix_det {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (ambientMatrix g).det = 1 := by
  rw [ambientMatrix, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    adjointMatrix_det, Matrix.det_transpose, one_mul,
    ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]

end KempfNess.SISOFrame
