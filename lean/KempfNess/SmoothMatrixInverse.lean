import KempfNess.FrameNormalization

/-!
# Smooth inversion of finite complex matrices with real parameters

The determinant and adjugate are real smooth in all entries. Their explicit
inverse formula is smooth on the nonzero-determinant domain. The finite index
type is arbitrary, so this also applies to the matrix of the orbit operator.
-/

namespace KempfNess

open Matrix
open scoped Matrix.Norms.Elementwise

theorem real_contDiff_matrix_det {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype α] [DecidableEq α]
    (M : E → Matrix α α ℂ) (hM : ∀ i j, ContDiff ℝ ⊤ (fun x => M x i j)) :
    ContDiff ℝ ⊤ (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  fun_prop

theorem real_contDiff_matrix_adjugate_entry {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype α] [DecidableEq α]
    (M : E → Matrix α α ℂ) (hM : ∀ i j, ContDiff ℝ ⊤ (fun x => M x i j)) (i j : α) :
    ContDiff ℝ ⊤ (fun x => (M x).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply real_contDiff_matrix_det
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_apply]
    exact contDiff_const
  · simpa [Matrix.updateRow_apply, ha] using hM a b

theorem real_contDiffAt_matrix_inv_entry {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype α] [DecidableEq α]
    (M : E → Matrix α α ℂ) (hM : ∀ i j, ContDiff ℝ ⊤ (fun x => M x i j))
    (x : E) (hdet : (M x).det ≠ 0) (i j : α) :
    ContDiffAt ℝ ⊤ (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((real_contDiff_matrix_det M hM).contDiffAt.inv hdet).mul
    (real_contDiff_matrix_adjugate_entry M hM i j).contDiffAt

end KempfNess
