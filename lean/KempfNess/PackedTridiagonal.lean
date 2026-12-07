import KempfNess.BandProjection
import Mathlib.Data.Matrix.Basis

/-!
# Exact three-diagonal storage and its matrix-vector operations

A value with parameter `n` has `n + 1` states. This includes the one-state
boundary, where both off-diagonal arrays are empty. The two finite-index case
functions implement the source slices, including their zero endpoints.
-/

namespace KempfNess

structure PackedTridiagonal (n : ℕ) where
  sub : Fin n → ℂ
  main : Fin (n + 1) → ℂ
  sup : Fin n → ℂ

namespace PackedTridiagonal

open Matrix

noncomputable def decode {n : ℕ} (d : PackedTridiagonal n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal d.main +
    (∑ j : Fin n, Matrix.single j.succ j.castSucc (d.sub j)) +
    (∑ j : Fin n, Matrix.single j.castSucc j.succ (d.sup j))

noncomputable def matvec {n : ℕ} (d : PackedTridiagonal n) (x : Fin (n + 1) → ℂ) :
    Fin (n + 1) → ℂ := fun i =>
  d.main i * x i +
    Fin.cases 0 (fun j => d.sub j * x j.castSucc) i +
    Fin.lastCases 0 (fun j => d.sup j * x j.succ) i

noncomputable def adjoint {n : ℕ} (d : PackedTridiagonal n) : PackedTridiagonal n :=
  ⟨fun j => star (d.sup j), fun i => star (d.main i), fun j => star (d.sub j)⟩

noncomputable def matvecH {n : ℕ} (d : PackedTridiagonal n) (x : Fin (n + 1) → ℂ) :
    Fin (n + 1) → ℂ := fun i =>
  star (d.main i) * x i +
    Fin.lastCases 0 (fun j => star (d.sub j) * x j.succ) i +
    Fin.cases 0 (fun j => star (d.sup j) * x j.castSucc) i

theorem sum_update_succ {n : ℕ} (f : Fin n → ℂ) :
    (∑ j : Fin n, Function.update (0 : Fin (n + 1) → ℂ) j.succ (f j)) = Fin.cases 0 f := by
  ext i
  cases i using Fin.cases with
  | zero => simp [Function.update, eq_comm, Fin.succ_ne_zero]
  | succ i => simp [Function.update, Fin.succ_inj]

theorem sum_update_castSucc {n : ℕ} (f : Fin n → ℂ) :
    (∑ j : Fin n, Function.update (0 : Fin (n + 1) → ℂ) j.castSucc (f j)) =
      Fin.lastCases 0 f := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [Function.update, eq_comm, Fin.castSucc_ne_last]
  | cast i => simp [Function.update, Fin.castSucc_inj]

theorem sum_matrix_mulVec {n m q : ℕ} (M : Fin q → Matrix (Fin n) (Fin m) ℂ)
    (x : Fin m → ℂ) : (∑ j, M j) *ᵥ x = ∑ j, M j *ᵥ x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

theorem decode_mulVec {n : ℕ} (d : PackedTridiagonal n) (x : Fin (n + 1) → ℂ) :
    d.decode *ᵥ x = d.matvec x := by
  rw [decode, Matrix.add_mulVec, Matrix.add_mulVec, sum_matrix_mulVec, sum_matrix_mulVec]
  simp_rw [Matrix.single_mulVec]
  rw [sum_update_succ, sum_update_castSucc]
  ext i
  simp only [Pi.add_apply, Matrix.mulVec_diagonal, matvec]

theorem adjoint_decode {n : ℕ} (d : PackedTridiagonal n) :
    d.adjoint.decode = d.decodeᴴ := by
  simp only [decode, adjoint, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.diagonal_conjTranspose, Matrix.conjTranspose_single]
  rw [show star d.main = (fun i => star (d.main i)) from rfl]
  abel

theorem matvecH_eq_adjoint_matvec {n : ℕ} (d : PackedTridiagonal n)
    (x : Fin (n + 1) → ℂ) : d.matvecH x = d.adjoint.matvec x := by
  ext i
  simp only [matvecH, matvec, adjoint]
  abel

theorem decode_conjTranspose_mulVec {n : ℕ} (d : PackedTridiagonal n)
    (x : Fin (n + 1) → ℂ) : d.decodeᴴ *ᵥ x = d.matvecH x := by
  rw [← adjoint_decode, decode_mulVec, matvecH_eq_adjoint_matvec]

end PackedTridiagonal
end KempfNess
