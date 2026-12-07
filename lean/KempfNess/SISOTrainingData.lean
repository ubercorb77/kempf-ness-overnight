import KempfNess.QuotientFitLoss
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
Exact rational data and finite Krylov identities for a two-state SISO witness.
Every displayed value is checked from the native matrix definitions.
The fitting horizon is four, equal to twice the state dimension.
-/

namespace KempfNess.SISOTraining

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def start : KempfNess.Realization 2 1 1 :=
  ⟨!![1 / 2 + 7 * Complex.I / 36, 0; 0, 1 / 2 - 7 * Complex.I / 36],
    !![1 / 4; 1 / 4], !![1 / 4, 1 / 4]⟩

noncomputable def current : KempfNess.Realization 2 1 1 :=
  ⟨!![1 / 4 + 7 * Complex.I / 36, -1 / 4; -1 / 4, 1 / 4 - 7 * Complex.I / 36],
    !![-1 / 4 + 7 * Complex.I / 36; -1 / 4 - 7 * Complex.I / 36],
    !![-1 / 4 + 7 * Complex.I / 36, -1 / 4 - 7 * Complex.I / 36]⟩

noncomputable def balanced : KempfNess.Realization 2 1 1 :=
  ⟨!![1 / 4 - Complex.I / 18, -1 / 6; -1 / 6, 1 / 4 + Complex.I / 18],
    !![-1 / 6 + Complex.I / 18; -1 / 6 - Complex.I / 18],
    !![-1 / 6 + Complex.I / 18, -1 / 6 - Complex.I / 18]⟩

noncomputable def target (k : ℕ) : ℂ := if k = 1 then -2047 / 16 else start.markov k 0 0

noncomputable def targetMatrix (k : ℕ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of (fun _ _ => target k)

noncomputable def loss : Ambient 2 1 1 → ℝ := markovFitLoss 4 targetMatrix

noncomputable def startGradient : KempfNess.Realization 2 1 1 :=
  ⟨!![16, 16; 16, 16], !![32 - 112 * Complex.I / 9; 32 + 112 * Complex.I / 9],
    !![32 - 112 * Complex.I / 9, 32 + 112 * Complex.I / 9]⟩

noncomputable def currentGradient : KempfNess.Realization 2 1 1 :=
  ⟨!![92831476049 / 14693280768 + 216583062451 * Complex.I / 8707129344,
      18100269881053 / 705277476864;
      18100269881053 / 705277476864,
      92831476049 / 14693280768 - 216583062451 * Complex.I / 8707129344],
    !![-13591936119335 / 1410554953728 - 1944665179681 * Complex.I / 156728328192;
       -13591936119335 / 1410554953728 + 1944665179681 * Complex.I / 156728328192],
    !![-13591936119335 / 1410554953728 - 1944665179681 * Complex.I / 156728328192,
       -13591936119335 / 1410554953728 + 1944665179681 * Complex.I / 156728328192]⟩

noncomputable def balancedGradient : KempfNess.Realization 2 1 1 :=
  ⟨!![92831476049 / 14693280768 + 278446133117 * Complex.I / 58773123072,
      1392380221873 / 176319369216;
      1392380221873 / 176319369216,
      92831476049 / 14693280768 - 278446133117 * Complex.I / 58773123072],
    !![-1931715093161 / 705277476864 - 1947255196985 * Complex.I / 235092492288;
       -1931715093161 / 705277476864 + 1947255196985 * Complex.I / 235092492288],
    !![-1931715093161 / 705277476864 - 1947255196985 * Complex.I / 235092492288,
       -1931715093161 / 705277476864 + 1947255196985 * Complex.I / 235092492288]⟩

theorem start_backward (k : ℕ) : start.C * start.A ^ k = (start.A ^ k * start.B)ᵀ := by
  have hA : start.Aᵀ = start.A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : start.Bᵀ = start.C := by
    ext i j
    fin_cases i
    fin_cases j <;> rfl
  simp only [Matrix.transpose_mul, Matrix.transpose_pow, hA, hB]

theorem start_forward_0 : start.A ^ 0 * start.B = !![(1 / 4); (1 / 4)] := by
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem start_backward_0 : start.C * start.A ^ 0 = !![(1 / 4), (1 / 4)] := by
  rw [start_backward, start_forward_0]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem start_markov_0 : start.markov 0 = !![(1 / 8)] := by
  rw [markov, Matrix.mul_assoc, start_forward_0]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem start_forward_1 : start.A ^ 1 * start.B = !![(1 / 8) + (7 / 144) * Complex.I; (1 / 8) + (-7 / 144) * Complex.I] := by
  change start.A ^ (0 + 1) * start.B = _
  rw [pow_succ', Matrix.mul_assoc, start_forward_0]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem start_backward_1 : start.C * start.A ^ 1 = !![(1 / 8) + (7 / 144) * Complex.I, (1 / 8) + (-7 / 144) * Complex.I] := by
  rw [start_backward, start_forward_1]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem start_markov_1 : start.markov 1 = !![(1 / 16)] := by
  rw [markov, Matrix.mul_assoc, start_forward_1]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem start_forward_2 : start.A ^ 2 * start.B = !![(275 / 5184) + (7 / 144) * Complex.I; (275 / 5184) + (-7 / 144) * Complex.I] := by
  change start.A ^ (1 + 1) * start.B = _
  rw [pow_succ', Matrix.mul_assoc, start_forward_1]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem start_backward_2 : start.C * start.A ^ 2 = !![(275 / 5184) + (7 / 144) * Complex.I, (275 / 5184) + (-7 / 144) * Complex.I] := by
  rw [start_backward, start_forward_2]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem start_markov_2 : start.markov 2 = !![(275 / 10368)] := by
  rw [markov, Matrix.mul_assoc, start_forward_2]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem start_forward_3 : start.A ^ 3 * start.B = !![(59 / 3456) + (6461 / 186624) * Complex.I; (59 / 3456) + (-6461 / 186624) * Complex.I] := by
  change start.A ^ (2 + 1) * start.B = _
  rw [pow_succ', Matrix.mul_assoc, start_forward_2]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem start_backward_3 : start.C * start.A ^ 3 = !![(59 / 3456) + (6461 / 186624) * Complex.I, (59 / 3456) + (-6461 / 186624) * Complex.I] := by
  rw [start_backward, start_forward_3]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem start_markov_3 : start.markov 3 = !![(59 / 6912)] := by
  rw [markov, Matrix.mul_assoc, start_forward_3]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_backward (k : ℕ) : current.C * current.A ^ k = (current.A ^ k * current.B)ᵀ := by
  have hA : current.Aᵀ = current.A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : current.Bᵀ = current.C := by
    ext i j
    fin_cases i
    fin_cases j <;> rfl
  simp only [Matrix.transpose_mul, Matrix.transpose_pow, hA, hB]

theorem current_forward_0 : current.A ^ 0 * current.B = !![(-1 / 4) + (7 / 36) * Complex.I; (-1 / 4) + (-7 / 36) * Complex.I] := by
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_backward_0 : current.C * current.A ^ 0 = !![(-1 / 4) + (7 / 36) * Complex.I, (-1 / 4) + (-7 / 36) * Complex.I] := by
  rw [current_backward, current_forward_0]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem current_markov_0 : current.markov 0 = !![(4 / 81)] := by
  rw [markov, Matrix.mul_assoc, current_forward_0]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_forward_1 : current.A ^ 1 * current.B = !![(-49 / 1296) + (7 / 144) * Complex.I; (-49 / 1296) + (-7 / 144) * Complex.I] := by
  change current.A ^ (0 + 1) * current.B = _
  rw [pow_succ', Matrix.mul_assoc, current_forward_0]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_backward_1 : current.C * current.A ^ 1 = !![(-49 / 1296) + (7 / 144) * Complex.I, (-49 / 1296) + (-7 / 144) * Complex.I] := by
  rw [current_backward, current_forward_1]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem current_markov_1 : current.markov 1 = !![0] := by
  rw [markov, Matrix.mul_assoc, current_forward_1]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_forward_2 : current.A ^ 2 * current.B = !![(-49 / 5184) + (791 / 46656) * Complex.I; (-49 / 5184) + (-791 / 46656) * Complex.I] := by
  change current.A ^ (1 + 1) * current.B = _
  rw [pow_succ', Matrix.mul_assoc, current_forward_1]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_backward_2 : current.C * current.A ^ 2 = !![(-49 / 5184) + (791 / 46656) * Complex.I, (-49 / 5184) + (-791 / 46656) * Complex.I] := by
  rw [current_backward, current_forward_2]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem current_markov_2 : current.markov 2 = !![(-49 / 26244)] := by
  rw [markov, Matrix.mul_assoc, current_forward_2]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_forward_3 : current.A ^ 3 * current.B = !![(-5537 / 1679616) + (413 / 62208) * Complex.I; (-5537 / 1679616) + (-413 / 62208) * Complex.I] := by
  change current.A ^ (2 + 1) * current.B = _
  rw [pow_succ', Matrix.mul_assoc, current_forward_2]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_backward_3 : current.C * current.A ^ 3 = !![(-5537 / 1679616) + (413 / 62208) * Complex.I, (-5537 / 1679616) + (-413 / 62208) * Complex.I] := by
  rw [current_backward, current_forward_3]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem current_markov_3 : current.markov 3 = !![(-49 / 52488)] := by
  rw [markov, Matrix.mul_assoc, current_forward_3]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_backward (k : ℕ) : balanced.C * balanced.A ^ k = (balanced.A ^ k * balanced.B)ᵀ := by
  have hA : balanced.Aᵀ = balanced.A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : balanced.Bᵀ = balanced.C := by
    ext i j
    fin_cases i
    fin_cases j <;> rfl
  simp only [Matrix.transpose_mul, Matrix.transpose_pow, hA, hB]

theorem balanced_forward_0 : balanced.A ^ 0 * balanced.B = !![(-1 / 6) + (1 / 18) * Complex.I; (-1 / 6) + (-1 / 18) * Complex.I] := by
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_backward_0 : balanced.C * balanced.A ^ 0 = !![(-1 / 6) + (1 / 18) * Complex.I, (-1 / 6) + (-1 / 18) * Complex.I] := by
  rw [balanced_backward, balanced_forward_0]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem balanced_markov_0 : balanced.markov 0 = !![(4 / 81)] := by
  rw [markov, Matrix.mul_assoc, balanced_forward_0]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_forward_1 : balanced.A ^ 1 * balanced.B = !![(-7 / 648) + (7 / 216) * Complex.I; (-7 / 648) + (-7 / 216) * Complex.I] := by
  change balanced.A ^ (0 + 1) * balanced.B = _
  rw [pow_succ', Matrix.mul_assoc, balanced_forward_0]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_backward_1 : balanced.C * balanced.A ^ 1 = !![(-7 / 648) + (7 / 216) * Complex.I, (-7 / 648) + (-7 / 216) * Complex.I] := by
  rw [balanced_backward, balanced_forward_1]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem balanced_markov_1 : balanced.markov 1 = !![0] := by
  rw [markov, Matrix.mul_assoc, balanced_forward_1]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_forward_2 : balanced.A ^ 2 * balanced.B = !![(7 / 7776) + (329 / 23328) * Complex.I; (7 / 7776) + (-329 / 23328) * Complex.I] := by
  change balanced.A ^ (1 + 1) * balanced.B = _
  rw [pow_succ', Matrix.mul_assoc, balanced_forward_1]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_backward_2 : balanced.C * balanced.A ^ 2 = !![(7 / 7776) + (329 / 23328) * Complex.I, (7 / 7776) + (-329 / 23328) * Complex.I] := by
  rw [balanced_backward, balanced_forward_2]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem balanced_markov_2 : balanced.markov 2 = !![(-49 / 26244)] := by
  rw [markov, Matrix.mul_assoc, balanced_forward_2]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_forward_3 : balanced.A ^ 3 * balanced.B = !![(721 / 839808) + (1631 / 279936) * Complex.I; (721 / 839808) + (-1631 / 279936) * Complex.I] := by
  change balanced.A ^ (2 + 1) * balanced.B = _
  rw [pow_succ', Matrix.mul_assoc, balanced_forward_2]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_backward_3 : balanced.C * balanced.A ^ 3 = !![(721 / 839808) + (1631 / 279936) * Complex.I, (721 / 839808) + (-1631 / 279936) * Complex.I] := by
  rw [balanced_backward, balanced_forward_3]
  ext i j
  fin_cases i
  fin_cases j <;> rfl

theorem balanced_markov_3 : balanced.markov 3 = !![(-49 / 52488)] := by
  rw [markov, Matrix.mul_assoc, balanced_forward_3]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

end KempfNess.SISOTraining
