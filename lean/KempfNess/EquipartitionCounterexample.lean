import KempfNess.Equipartition
import KempfNess.GramTorus

/-!
The printed per-mode formula and its summation fail on a balanced minimal two-state realization with distinct poles and normalized complex eigenvectors.
-/

namespace KempfNess.Equipartition
open Matrix Realization GramNormal
open scoped ComplexOrder

noncomputable def phaseFrame : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![1, (3/5)*Complex.I; 0, (4/5)*Complex.I]
  inv := !![1, -3/4; 0, (-5/4)*Complex.I]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
        Complex.ext_iff, Matrix.vecHead, Matrix.vecTail, map_ofNat]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
        Complex.ext_iff, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem phaseFrame_diagonalizes :
    conjugate phaseFrame (Matrix.diagonal ![1, 2]) = GramTorus.witness.A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjugate, phaseFrame, GramTorus.witness, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem phaseFrame_gram : frameGram phaseFrame =
    (!![1, (3/5)*Complex.I; (-3/5)*Complex.I, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frameGram, phaseFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem phaseFrame_inverse_gram : (frameGram phaseFrame)⁻¹ =
    (!![25/16, (-15/16)*Complex.I; (15/16)*Complex.I, 25/16] : Matrix (Fin 2) (Fin 2) ℂ) := by
  change (((phaseFrame : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) *
    (phaseFrame : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = _
  rw [inverse_gauge_gram]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

noncomputable def modalWitness : Realization 2 1 1 := gauge phaseFrame⁻¹ GramTorus.witness

theorem modalWitness_input : modalWitness.B = (!![-15/16; (-25/16)*Complex.I] : Matrix (Fin 2) (Fin 1) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [modalWitness, Realization.gauge, phaseFrame, GramTorus.witness, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem modalWitness_output : modalWitness.C = (!![3/4, (5/4)*Complex.I] : Matrix (Fin 1) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [modalWitness, Realization.gauge, phaseFrame, GramTorus.witness, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem printed_mode_zero_value : printedOutputContraction modalWitness (frameGram phaseFrame) 0 =
    (225/128 : ℂ) := by
  rw [printedOutputContraction, phaseFrame_inverse_gram, modalWitness_output]
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem input_mode_zero_value : inputContraction modalWitness (frameGram phaseFrame) 0 = 0 := by
  rw [inputContraction, phaseFrame_gram, modalWitness_input]
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem corrected_mode_zero_value : correctedOutputContraction modalWitness (frameGram phaseFrame) 0 = 0 := by
  rw [correctedOutputContraction, phaseFrame_inverse_gram, modalWitness_output]
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem printed_mode_fails :
    printedOutputContraction modalWitness (frameGram phaseFrame) 0 ≠
      inputContraction modalWitness (frameGram phaseFrame) 0 := by
  rw [printed_mode_zero_value, input_mode_zero_value]
  norm_num

theorem balanced_minimal_counterexample :
    GramTorus.witness.Minimal ∧ GramTorus.witness.MomentZero ∧
      Function.Injective (![1, 2] : Fin 2 → ℂ) ∧
      conjugate phaseFrame (Matrix.diagonal ![1, 2]) = GramTorus.witness.A ∧
      (frameGram phaseFrame).PosDef ∧
      (∀ i : Fin 2, frameGram phaseFrame i i = 1) ∧
      printedOutputContraction modalWitness (frameGram phaseFrame) 0 ≠
        inputContraction modalWitness (frameGram phaseFrame) 0 := by
  refine ⟨GramTorus.witness_minimal, GramTorus.witness_balanced,
    GramTorus.witness_poles_distinct, phaseFrame_diagonalizes, gauge_gram_posDef phaseFrame, ?_,
    printed_mode_fails⟩
  intro i
  rw [phaseFrame_gram]
  fin_cases i <;> norm_num


theorem printed_total_value :
    (∑ i, printedOutputContraction modalWitness (frameGram phaseFrame) i) = (325/64 : ℂ) := by
  simp only [printedOutputContraction, phaseFrame_inverse_gram, modalWitness_output]
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem input_total_value :
    (∑ i, inputContraction modalWitness (frameGram phaseFrame) i) = (25/16 : ℂ) := by
  simp only [inputContraction, phaseFrame_gram, modalWitness_input]
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Matrix.vecHead, Matrix.vecTail, map_ofNat]

theorem printed_summation_fails :
    (∑ i, printedOutputContraction modalWitness (frameGram phaseFrame) i) ≠
      ∑ i, inputContraction modalWitness (frameGram phaseFrame) i := by
  rw [printed_total_value, input_total_value]
  norm_num

def PrintedPerModeClaim : Prop :=
  ∀ (n m p : ℕ) (v : Realization n m p) (l : Fin n → ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ),
    v.Minimal → v.MomentZero → Function.Injective l →
    v.A = conjugate g (Matrix.diagonal l) →
    ∀ i, printedOutputContraction (gauge g⁻¹ v) (frameGram g) i =
      inputContraction (gauge g⁻¹ v) (frameGram g) i

theorem printed_claim_false : ¬ PrintedPerModeClaim := by
  intro h
  exact printed_mode_fails (h 2 1 1 GramTorus.witness ![1, 2] phaseFrame
    GramTorus.witness_minimal GramTorus.witness_balanced GramTorus.witness_poles_distinct
    phaseFrame_diagonalizes.symm 0)

end KempfNess.Equipartition
