import KempfNess.ConformalBalance
import KempfNess.BalanceUniqueness
import KempfNess.RationalTransfer

/-!
Reference Proposition 7.2: the actual conformal minimum energy.
Modal residue matrices have an explicit Frobenius norm and a checked rational
partial-fraction expansion. Minimality connects the energy value to a least
value over the entire same-dimension rational-transfer fiber.
-/

namespace KempfNess.Conformal

open Matrix Realization
open scoped ComplexOrder

noncomputable def modalResidue {n m p : ℕ} (v : KempfNess.Realization n m p) (i : Fin n) :
    Matrix (Fin p) (Fin m) ℂ := fun a b => v.C a i * v.B i b

noncomputable def rowSize {n m p : ℕ} (v : KempfNess.Realization n m p) (i : Fin n) : ℝ :=
  ∑ b, Complex.normSq (v.B i b)

noncomputable def columnSize {n m p : ℕ} (v : KempfNess.Realization n m p) (i : Fin n) : ℝ :=
  ∑ a, Complex.normSq (v.C a i)

noncomputable def residueNorm {n m p : ℕ} (v : KempfNess.Realization n m p) (i : Fin n) : ℝ :=
  Real.sqrt ((KempfNess.frobenius (modalResidue v i) (modalResidue v i)).re)

theorem rowSize_nonneg {n m p : ℕ} (v : KempfNess.Realization n m p) (i : Fin n) :
    0 ≤ rowSize v i := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem columnSize_nonneg {n m p : ℕ} (v : KempfNess.Realization n m p) (i : Fin n) :
    0 ≤ columnSize v i := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem residue_frobenius {n m p : ℕ} (v : KempfNess.Realization n m p) (i : Fin n) :
    (KempfNess.frobenius (modalResidue v i) (modalResidue v i)).re =
      columnSize v i * rowSize v i := by
  simp only [KempfNess.frobenius_self_re, modalResidue, Complex.normSq_mul,
    columnSize, rowSize, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem balanced_row_column {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hv : v.MomentZero) (i : Fin n) :
    rowSize v i = columnSize v i := by
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re)
    ((balanced_diagonal_iff v l hA).mp hv)
  simpa [rowSize, columnSize, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.normSq_apply] using he

theorem balanced_residueNorm {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hv : v.MomentZero) (i : Fin n) :
    residueNorm v i = columnSize v i := by
  rw [residueNorm, residue_frobenius, balanced_row_column v l hA hv i,
    ← pow_two, Real.sqrt_sq (columnSize_nonneg v i)]

theorem diagonal_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) :
    v.energy = ∑ i, (Complex.normSq (l i) + rowSize v i + columnSize v i) := by
  have ha : (∑ i, ∑ j, ‖(Matrix.diagonal l) i j‖ ^ 2) =
      ∑ i, Complex.normSq (l i) := by
    simp [Matrix.diagonal, Complex.normSq_eq_norm_sq, apply_ite]
  have hb : (∑ i, ∑ j, ‖v.B i j‖ ^ 2) = ∑ i, rowSize v i := by
    simp only [rowSize, Complex.normSq_eq_norm_sq]
  have hc : (∑ a, ∑ i, ‖v.C a i‖ ^ 2) = ∑ i, columnSize v i := by
    rw [Finset.sum_comm]
    simp only [columnSize, Complex.normSq_eq_norm_sq]
  rw [energy_eq_sum_norm_sq, hA, ha, hb, hc]
  simp only [Finset.sum_add_distrib]

theorem conformal_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hv : v.MomentZero) :
    v.energy = ∑ i, (‖l i‖ ^ 2 + 2 * residueNorm v i) := by
  rw [diagonal_energy v l hA]
  apply Finset.sum_congr rfl
  intro i _
  rw [balanced_residueNorm v l hA hv i, balanced_row_column v l hA hv i,
    Complex.normSq_eq_norm_sq]
  ring

theorem conformal_minimum {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hv : v.Minimal) (hmu : v.MomentZero) :
    IsLeast {e : ℝ | ∃ w : KempfNess.Realization n m p,
      v.rationalTransfer = w.rationalTransfer ∧ w.energy = e}
      (∑ i, (‖l i‖ ^ 2 + 2 * residueNorm v i)) := by
  refine ⟨⟨v, rfl, conformal_energy v l hA hmu⟩, ?_⟩
  rintro e ⟨w, hH, rfl⟩
  rw [← conformal_energy v l hA hmu]
  exact minimal_balanced_fiber_minimum v hv hmu w hH

theorem diagonal_rationalPencil {n : ℕ} (l : Fin n → ℂ) :
    rationalPencil (Matrix.diagonal l) =
      Matrix.diagonal (fun i => (RatFunc.X - RatFunc.C (l i) : RatFunc ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [rationalPencil, Matrix.scalar_apply]
  · simp [rationalPencil, Matrix.scalar_apply, hij]

theorem diagonal_rationalPencil_inverse {n : ℕ} (l : Fin n → ℂ) :
    (rationalPencil (Matrix.diagonal l))⁻¹ =
      Matrix.diagonal (fun i => (RatFunc.X - RatFunc.C (l i))⁻¹) := by
  have hn := isUnit_iff_ne_zero.mp (rationalPencil_det_isUnit (Matrix.diagonal l))
  rw [diagonal_rationalPencil, Matrix.det_diagonal] at hn
  apply Matrix.inv_eq_right_inv
  rw [diagonal_rationalPencil, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    have hi := (Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i)
    simp [Matrix.diagonal, hi]
  · simp [Matrix.diagonal, hij]

theorem diagonal_transfer_residues {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (a : Fin p) (b : Fin m) :
    v.rationalTransfer a b =
      ∑ i, RatFunc.C (modalResidue v i a b) / (RatFunc.X - RatFunc.C (l i)) := by
  rw [rationalTransfer, hA, diagonal_rationalPencil_inverse, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.map_apply, modalResidue, map_mul, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro i _
  ring

end KempfNess.Conformal
