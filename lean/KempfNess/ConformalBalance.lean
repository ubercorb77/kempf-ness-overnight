import KempfNess.Energy
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The reference Theorem 7.1 conformality criterion in all state and port dimensions.
For SISO, matched nonzero modal magnitudes turn Gram equality into equality
of the arguments of the actual scalar residues.
-/

namespace KempfNess.Conformal

open Matrix Realization
open scoped ComplexOrder

theorem diagonal_normal {n : ℕ} (l : Fin n → ℂ) :
    Matrix.diagonal l * (Matrix.diagonal l)ᴴ =
      (Matrix.diagonal l)ᴴ * Matrix.diagonal l := by
  rw [Matrix.diagonal_conjTranspose]
  exact Matrix.commute_diagonal l (star l)

theorem moment_diagonal {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) :
    v.moment = v.B * v.Bᴴ - v.Cᴴ * v.C := by
  simp only [moment, hA, diagonal_normal, sub_self, zero_add]

theorem balanced_diagonal_iff {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) :
    v.MomentZero ↔ v.B * v.Bᴴ = v.Cᴴ * v.C := by
  rw [MomentZero, moment_diagonal v l hA, sub_eq_zero]

theorem arg_eq_iff_cross_norm {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a.arg = b.arg ↔ (‖b‖ : ℂ) * a = (‖a‖ : ℂ) * b := by
  rw [Complex.arg_eq_arg_iff ha hb]
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  constructor
  · intro h
    have he := congrArg (fun z : ℂ => (‖a‖ : ℂ) * z) h
    field_simp [hn] at he
    linear_combination he
  · intro h
    apply mul_left_cancel₀ hn
    field_simp [hn]
    linear_combination h

theorem matched_pair_iff_phase (bi bj ci cj : ℂ)
    (hi : ‖bi‖ = ‖ci‖) (hj : ‖bj‖ = ‖cj‖) (hbi : bi ≠ 0) (hbj : bj ≠ 0) :
    bi * star bj = star ci * cj ↔ (ci * bi).arg = (cj * bj).arg := by
  have hci : ci ≠ 0 := by
    intro he
    have hn := norm_ne_zero_iff.mpr hbi
    rw [hi, he, norm_zero] at hn
    exact hn rfl
  have hcj : cj ≠ 0 := by
    intro he
    have hn := norm_ne_zero_iff.mpr hbj
    rw [hj, he, norm_zero] at hn
    exact hn rfl
  have ni : (‖ci * bi‖ : ℂ) = star ci * ci := by
    rw [norm_mul, hi, ← pow_two, ← Complex.normSq_eq_norm_sq]
    exact Complex.normSq_eq_conj_mul_self
  have nj : (‖cj * bj‖ : ℂ) = star bj * bj := by
    rw [norm_mul, ← hj, ← pow_two, ← Complex.normSq_eq_norm_sq]
    exact Complex.normSq_eq_conj_mul_self
  have he : (‖cj * bj‖ : ℂ) * (ci * bi) - (‖ci * bi‖ : ℂ) * (cj * bj) =
      ci * bj * (bi * star bj - star ci * cj) := by
    rw [ni, nj]
    ring
  rw [arg_eq_iff_cross_norm (mul_ne_zero hci hbi) (mul_ne_zero hcj hbj)]
  constructor
  · intro h
    rw [← sub_eq_zero, he, h, sub_self, mul_zero]
  · intro h
    have hz : ci * bj * (bi * star bj - star ci * cj) = 0 := by
      rw [← he, h, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hci hbj))

theorem siso_balance_iff_residue_phase {n : ℕ} (v : KempfNess.Realization n 1 1)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (hmag : ∀ i, ‖v.B i 0‖ = ‖v.C 0 i‖)
    (hr : ∀ i, v.C 0 i * v.B i 0 ≠ 0) :
    v.MomentZero ↔ ∀ i j, (v.C 0 i * v.B i 0).arg = (v.C 0 j * v.B j 0).arg := by
  rw [balanced_diagonal_iff v l hA]
  have hB : ∀ i, v.B i 0 ≠ 0 := fun i => (mul_ne_zero_iff.mp (hr i)).2
  constructor
  · intro h i j
    apply (matched_pair_iff_phase _ _ _ _ (hmag i) (hmag j) (hB i) (hB j)).mp
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one] using he
  · intro h
    ext i j
    have he := (matched_pair_iff_phase _ _ _ _ (hmag i) (hmag j) (hB i) (hB j)).mpr (h i j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one] using he

theorem normalized_balance_iff {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (b : Matrix (Fin n) (Fin m) ℂ) (c : Matrix (Fin p) (Fin n) ℂ)
    (hB : v.B = Matrix.diagonal (fun i => (s i : ℂ)) * b)
    (hC : v.C = c * Matrix.diagonal (fun i => (s i : ℂ))) :
    v.MomentZero ↔ b * bᴴ = cᴴ * c := by
  have hstar : (Matrix.diagonal (fun i => (s i : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (s i : ℂ)) := by
    simp [Matrix.diagonal_conjTranspose]
  rw [balanced_diagonal_iff v l hA, hB, hC, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hstar]
  have heB : (Matrix.diagonal (fun i => (s i : ℂ)) * b) *
      (bᴴ * Matrix.diagonal (fun i => (s i : ℂ))) =
      Matrix.diagonal (fun i => (s i : ℂ)) * (b * bᴴ) *
        Matrix.diagonal (fun i => (s i : ℂ)) := by
    simp only [Matrix.mul_assoc]
  have heC : (Matrix.diagonal (fun i => (s i : ℂ)) * cᴴ) *
      (c * Matrix.diagonal (fun i => (s i : ℂ))) =
      Matrix.diagonal (fun i => (s i : ℂ)) * (cᴴ * c) *
        Matrix.diagonal (fun i => (s i : ℂ)) := by
    simp only [Matrix.mul_assoc]
  rw [heB, heC]
  constructor
  · intro h
    ext i j
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hi : (s i : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hs i)
    have hj : (s j : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hs j)
    exact mul_left_cancel₀ hi (mul_right_cancel₀ hj he)
  · intro h
    rw [h]

theorem inputGram_diagonal {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) :
    (B * Bᴴ) i i = ((∑ j, Complex.normSq (B i j) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

theorem outputGram_diagonal {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℂ) (i : Fin n) :
    (Cᴴ * C) i i = ((∑ a, Complex.normSq (C a i) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact Complex.normSq_eq_conj_mul_self.symm

theorem normalized_inputGram_diagonal {n m : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (b : Matrix (Fin n) (Fin m) ℂ)
    (hb : ∀ i, ∑ j, Complex.normSq (b i j) = 1) (i : Fin n) :
    let B := Matrix.diagonal (fun i => (Real.sqrt (s i) : ℂ)) * b
    (B * Bᴴ) i i = (s i : ℂ) := by
  dsimp only
  rw [inputGram_diagonal]
  simp_rw [Matrix.diagonal_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (hs i)]
  rw [← Finset.mul_sum, hb i, mul_one]

theorem normalized_outputGram_diagonal {n p : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (c : Matrix (Fin p) (Fin n) ℂ)
    (hc : ∀ i, ∑ a, Complex.normSq (c a i) = 1) (i : Fin n) :
    let C := c * Matrix.diagonal (fun i => (Real.sqrt (s i) : ℂ))
    (Cᴴ * C) i i = (s i : ℂ) := by
  dsimp only
  rw [outputGram_diagonal]
  simp_rw [Matrix.mul_diagonal, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (hs i)]
  rw [← Finset.sum_mul, hc i, one_mul]

end KempfNess.Conformal
