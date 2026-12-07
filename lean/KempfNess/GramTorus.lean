import KempfNess.ProfileGauge
import KempfNess.OrderTwoCanonical
import Mathlib.Tactic

/-!
# Gram congruence, invariant magnitudes, and a phase counterexample

Source: reference notes, printed page 4, section 3.1 and Proposition 3.1.
-/

namespace KempfNess.GramTorus

open Matrix Realization
open scoped ComplexOrder

noncomputable def diagonalCongruence {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.diagonal d)ᴴ * G * Matrix.diagonal d

theorem gram_right_diagonal {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    (S * Matrix.diagonal d)ᴴ * (S * Matrix.diagonal d) = diagonalCongruence (Sᴴ * S) d := by
  simp only [diagonalCongruence, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem diagonalCongruence_entry {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (i j : Fin n) :
    diagonalCongruence G d i j = star (d i) * G i j * d j := by
  rw [diagonalCongruence, Master.diagonal_conjTranspose_function,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem diagonalCongruence_diag_re {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (i : Fin n) :
    (diagonalCongruence G d i i).re = Complex.normSq (d i) * (G i i).re := by
  rw [diagonalCongruence_entry]
  have he : star (d i) * G i i * d i = (Complex.normSq (d i) : ℂ) * G i i := by
    rw [Complex.normSq_eq_conj_mul_self]
    change (starRingEnd ℂ) (d i) * G i i * d i =
      ((starRingEnd ℂ) (d i) * d i) * G i i
    ring
  rw [he]
  simp

noncomputable def normalizedEntry {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : ℂ :=
  G i j / ((Real.sqrt (G i i).re : ℂ) * (Real.sqrt (G j j).re : ℂ))

noncomputable def normalizedSquaredEntry {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : ℝ := Complex.normSq (G i j) / ((G i i).re * (G j j).re)

theorem normalizedSquaredEntry_diagonalCongruence {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0)
    (i j : Fin n) : normalizedSquaredEntry (diagonalCongruence G d) i j =
      normalizedSquaredEntry G i j := by
  have hi := (Complex.normSq_pos.mpr (hd i)).ne'
  have hj := (Complex.normSq_pos.mpr (hd j)).ne'
  unfold normalizedSquaredEntry
  simp only [diagonalCongruence_diag_re]
  rw [diagonalCongruence_entry]
  simp only [
    Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  calc
    _ = ((Complex.normSq (d i) * Complex.normSq (d j)) * Complex.normSq (G i j)) /
        ((Complex.normSq (d i) * Complex.normSq (d j)) * ((G i i).re * (G j j).re)) := by
      congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ (mul_ne_zero hi hj)

theorem normalizedEntry_phase_covariance {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (hd : ∀ i, Complex.normSq (d i) = 1) (i j : Fin n) :
    normalizedEntry (diagonalCongruence G d) i j =
      star (d i) * normalizedEntry G i j * d j := by
  unfold normalizedEntry
  simp only [diagonalCongruence_diag_re, hd, one_mul]
  rw [diagonalCongruence_entry]
  ring

theorem normalizedEntry_normSq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) (hi : 0 ≤ (G i i).re) (hj : 0 ≤ (G j j).re) :
    Complex.normSq (normalizedEntry G i j) = normalizedSquaredEntry G i j := by
  simp only [normalizedEntry, normalizedSquaredEntry, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt hi, Real.mul_self_sqrt hj]

theorem normalizedEntry_normSq_invariant {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) (i j : Fin n)
    (hi : 0 ≤ (G i i).re) (hj : 0 ≤ (G j j).re) :
    Complex.normSq (normalizedEntry (diagonalCongruence G d) i j) =
      Complex.normSq (normalizedEntry G i j) := by
  rw [normalizedEntry_normSq _ i j
    (by rw [diagonalCongruence_diag_re]; exact mul_nonneg (Complex.normSq_nonneg _) hi)
    (by rw [diagonalCongruence_diag_re]; exact mul_nonneg (Complex.normSq_nonneg _) hj),
    normalizedEntry_normSq G i j hi hj, normalizedSquaredEntry_diagonalCongruence G d hd i j]

theorem posDef_diagonal_re_pos {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) (i : Fin n) : 0 < (G i i).re := by
  have hn : (Pi.single i 1 : Fin n → ℂ) ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp at hi
  have h := hG.re_dotProduct_pos hn
  simpa [Matrix.mulVec_single_one, dotProduct, Pi.single_apply] using h

theorem normalizedEntry_norm_invariant {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) (i j : Fin n) :
    ‖normalizedEntry (diagonalCongruence G d) i j‖ = ‖normalizedEntry G i j‖ := by
  simp only [Complex.norm_def]
  exact congrArg Real.sqrt (normalizedEntry_normSq_invariant G d hd i j
    (posDef_diagonal_re_pos G hG i).le (posDef_diagonal_re_pos G hG j).le)

noncomputable def witness : KempfNess.Realization 2 1 1 where
  A := !![1, 3/4; 0, 2]
  B := !![0; 5/4]
  C := !![3/4, 1]

theorem witness_poles_distinct : Function.Injective (![1, 2] : Fin 2 → ℂ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij ⊢

theorem witness_minimal : witness.Minimal := by
  constructor
  · apply controllable_of_reachFrame_det_ne_zero _ OrderTwo.reachTwo
    norm_num [Matrix.det_fin_two, reachFrame, OrderTwo.reachTwo, reachMap_single,
      reachableColumn, witness, Matrix.mul_apply, Fin.sum_univ_two]
  · apply (observable_iff_transpose_controllable _).mpr
    apply controllable_of_reachFrame_det_ne_zero _ OrderTwo.reachTwo
    norm_num [Matrix.det_fin_two, reachFrame, OrderTwo.reachTwo, reachMap_single,
      reachableColumn, witness, Realization.transpose, Matrix.mul_apply, Fin.sum_univ_two]

theorem witness_balanced : witness.MomentZero := by
  change witness.moment = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [moment, witness, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, map_ofNat]

noncomputable def eigenframe : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![1, 3/5; 0, 4/5]
  inv := !![1, -3/4; 0, 5/4]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def phases : Fin 2 → ℂ := ![1, -1]

theorem phases_ne_zero (i : Fin 2) : phases i ≠ 0 := by
  fin_cases i <;> norm_num [phases]

theorem phases_normSq (i : Fin 2) : Complex.normSq (phases i) = 1 := by
  fin_cases i <;> norm_num [phases]

noncomputable def secondFrame : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  eigenframe * Master.scalingUnit phases phases_ne_zero

theorem eigenframe_diagonalizes : conjugate eigenframe (Matrix.diagonal ![1, 2]) = witness.A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjugate, eigenframe, witness, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]

theorem secondFrame_diagonalizes : conjugate secondFrame (Matrix.diagonal ![1, 2]) = witness.A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjugate, secondFrame, eigenframe, Master.scalingUnit, phases,
      witness, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]

theorem eigenframe_gram : (eigenframe : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
    (eigenframe : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 3/5; 3/5, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenframe, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]

theorem secondFrame_gram : (secondFrame : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
    (secondFrame : Matrix (Fin 2) (Fin 2) ℂ) = diagonalCongruence !![1, 3/5; 3/5, 1] phases := by
  change ((eigenframe : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal phases)ᴴ *
    ((eigenframe : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal phases) = _
  rw [gram_right_diagonal, eigenframe_gram]

theorem witness_normalized_entries_differ :
    normalizedEntry ((eigenframe : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
      (eigenframe : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 ≠
    normalizedEntry ((secondFrame : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
      (secondFrame : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 := by
  rw [eigenframe_gram, secondFrame_gram, normalizedEntry_phase_covariance _ phases phases_normSq]
  norm_num [normalizedEntry, phases]

theorem normalized_entry_invariance_fails_on_balanced_minimal_fiber :
    witness.Minimal ∧ witness.MomentZero ∧
      Function.Injective (![1, 2] : Fin 2 → ℂ) ∧
      conjugate eigenframe (Matrix.diagonal ![1, 2]) = witness.A ∧
      conjugate secondFrame (Matrix.diagonal ![1, 2]) = witness.A ∧
      ((eigenframe : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (eigenframe : Matrix (Fin 2) (Fin 2) ℂ)).PosDef ∧
      ((secondFrame : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (secondFrame : Matrix (Fin 2) (Fin 2) ℂ)).PosDef ∧
      normalizedEntry ((eigenframe : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (eigenframe : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 ≠
      normalizedEntry ((secondFrame : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (secondFrame : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 :=
  ⟨witness_minimal, witness_balanced, witness_poles_distinct,
    eigenframe_diagonalizes, secondFrame_diagonalizes,
    gauge_gram_posDef eigenframe, gauge_gram_posDef secondFrame, witness_normalized_entries_differ⟩

end KempfNess.GramTorus
