import KempfNess.OrderTwoCanonical
import KempfNess.TransferFibers

/-! A minimal repeated-pole fiber has no diagonal representative, including at balanced points. -/

namespace KempfNess.ProfileScope

open Matrix Realization

noncomputable def jordan : KempfNess.Realization 2 1 1 where
  A := !![0, 1; 0, 0]
  B := !![0; 1]
  C := !![1, 0]

theorem jordan_minimal : jordan.Minimal := by
  constructor
  · apply controllable_of_reachFrame_det_ne_zero _ OrderTwo.reachTwo
    norm_num [Matrix.det_fin_two, reachFrame, OrderTwo.reachTwo, reachMap_single,
      reachableColumn, jordan, Matrix.mul_apply, Fin.sum_univ_two]
  · apply (observable_iff_transpose_controllable _).mpr
    apply controllable_of_reachFrame_det_ne_zero _ OrderTwo.reachTwo
    norm_num [Matrix.det_fin_two, reachFrame, OrderTwo.reachTwo, reachMap_single,
      reachableColumn, jordan, Realization.transpose, Matrix.mul_apply, Fin.sum_univ_two]

theorem jordan_square_zero : jordan.A ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jordan, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem jordan_matrix_ne_zero : jordan.A ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [jordan] at he

theorem jordan_no_diagonal_gauge (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (l : Fin 2 → ℂ) : (gauge g jordan).A ≠ Matrix.diagonal l := by
  intro hdiag
  have hs : (gauge g jordan).A ^ 2 = 0 := by
    change (conjugate g jordan.A) ^ 2 = 0
    rw [← conjugate_pow, jordan_square_zero]
    simp only [conjugate, Matrix.mul_zero, Matrix.zero_mul]
  have hl : l = 0 := by
    funext i
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i) hs
    rw [hdiag, Matrix.diagonal_pow] at hi
    have hm : l i * l i = 0 := by simpa [pow_two] using hi
    rcases mul_eq_zero.mp hm with h | h <;> exact h
  rw [hl] at hdiag
  change (gauge g jordan).A = Matrix.diagonal (fun _ : Fin 2 => (0 : ℂ)) at hdiag
  rw [Matrix.diagonal_zero] at hdiag
  have hundo : (gauge g⁻¹ (gauge g jordan)).A = jordan.A := by
    rw [← gauge_mul, inv_mul_cancel, gauge_one]
  apply jordan_matrix_ne_zero
  rw [← hundo]
  change conjugate g⁻¹ ((gauge g jordan).A) = 0
  rw [hdiag]
  simp only [conjugate, Matrix.mul_zero, Matrix.zero_mul]

theorem jordan_no_diagonal_sameTransfer :
    ¬ ∃ w : KempfNess.Realization 2 1 1,
      jordan.rationalTransfer = w.rationalTransfer ∧ ∃ l, w.A = Matrix.diagonal l := by
  rintro ⟨w, hH, l, hA⟩
  obtain ⟨g, hg, _⟩ := existsUnique_gauge_of_rationalTransfer_eq jordan w jordan_minimal hH
  apply jordan_no_diagonal_gauge g l
  rw [hg]
  exact hA

theorem jordan_transfer : jordan.rationalTransfer 0 0 =
    1 / (RatFunc.X : RatFunc ℂ) ^ 2 := by
  have hi : (rationalPencil jordan.A)⁻¹ =
      !![(RatFunc.X : RatFunc ℂ)⁻¹, ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹;
        0, (RatFunc.X : RatFunc ℂ)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rationalPencil, jordan, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.scalar_apply, RatFunc.X_ne_zero]
    field_simp [RatFunc.X_ne_zero]
    ring
  unfold rationalTransfer
  rw [hi]
  norm_num [jordan, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

theorem minimal_transfer_without_diagonal_profile :
    jordan.Minimal ∧ jordan.rationalTransfer 0 0 = 1 / (RatFunc.X : RatFunc ℂ) ^ 2 ∧
      ¬ ∃ w : KempfNess.Realization 2 1 1,
        jordan.rationalTransfer = w.rationalTransfer ∧ ∃ l, w.A = Matrix.diagonal l :=
  ⟨jordan_minimal, jordan_transfer, jordan_no_diagonal_sameTransfer⟩

theorem balanced_transfer_without_diagonal_profile :
    ∃ w : KempfNess.Realization 2 1 1,
      w.Minimal ∧ w.MomentZero ∧
      w.rationalTransfer 0 0 = 1 / (RatFunc.X : RatFunc ℂ) ^ 2 ∧
      ¬ ∃ l, w.A = Matrix.diagonal l := by
  obtain ⟨w, hw, hH, hmu, _⟩ := rational_transfer_fiber_exists_balanced_minimum jordan jordan_minimal
  refine ⟨w, hw, hmu, ?_, ?_⟩
  · rw [← hH]
    exact jordan_transfer
  · rintro ⟨l, hA⟩
    exact jordan_no_diagonal_sameTransfer ⟨w, hH, l, hA⟩

end KempfNess.ProfileScope
