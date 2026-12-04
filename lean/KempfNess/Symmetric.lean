import KempfNess.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The symmetric realization commutator identity

Source: `RESULTS.md:124-125`. We first prove an identity for Hermitian matrices
and arbitrary rectangular complex port matrices, then specialize to real data.
No orbit-existence or minimality theorem is assumed.
-/

namespace KempfNess

open Matrix

namespace Realization

theorem split_moment {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℂ)
    (U V : Matrix (Fin n) (Fin m) ℂ)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    (Realization.mk (X + Complex.I • Y) (U + Complex.I • V)
      (Uᴴ + Complex.I • Vᴴ)).moment =
      (2 * Complex.I) • (Y * X - X * Y + V * Uᴴ - U * Vᴴ) := by
  simp only [moment, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, hX, hY, Complex.star_def, Complex.conj_I]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Realization

def complexify {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℂ := fun i j => (M i j : ℂ)

@[simp] theorem complexify_transpose {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) : (complexify M)ᵀ = complexify Mᵀ := rfl

@[simp] theorem complexify_conjTranspose {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) : (complexify M)ᴴ = complexify Mᵀ := by
  ext i j
  simp [complexify, Matrix.conjTranspose_apply]

@[simp] theorem complexify_mul {n m p : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin m) (Fin p) ℝ) :
    complexify (M * N) = complexify M * complexify N := by
  ext i j
  simp [complexify, Matrix.mul_apply]

@[simp] theorem complexify_add {n m : ℕ}
    (M N : Matrix (Fin n) (Fin m) ℝ) :
    complexify (M + N) = complexify M + complexify N := by
  ext i j
  simp [complexify]

@[simp] theorem complexify_sub {n m : ℕ}
    (M N : Matrix (Fin n) (Fin m) ℝ) :
    complexify (M - N) = complexify M - complexify N := by
  ext i j
  simp [complexify]

@[simp] theorem complexify_zero {n m : ℕ} :
    complexify (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  ext i j
  simp [complexify]

theorem complexify_injective {n m : ℕ} :
    Function.Injective (@complexify n m) := by
  intro M N h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun Z => Z i j) h)

def realSymmetricSystem {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ)
    (U V : Matrix (Fin n) (Fin m) ℝ) : Realization n m m :=
  ⟨complexify X + Complex.I • complexify Y,
    complexify U + Complex.I • complexify V,
    complexify Uᵀ + Complex.I • complexify Vᵀ⟩

theorem realSymmetricSystem_transpose {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ)
    (U V : Matrix (Fin n) (Fin m) ℝ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (realSymmetricSystem X Y U V).transpose = realSymmetricSystem X Y U V := by
  simp [realSymmetricSystem, Realization.transpose, Matrix.transpose_add,
    Matrix.transpose_smul, hX, hY]

theorem realSymmetricSystem_moment {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ)
    (U V : Matrix (Fin n) (Fin m) ℝ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (realSymmetricSystem X Y U V).moment =
      (2 * Complex.I) • complexify (Y * X - X * Y + V * Uᵀ - U * Vᵀ) := by
  have hx : (complexify X)ᴴ = complexify X := by simp [hX]
  have hy : (complexify Y)ᴴ = complexify Y := by simp [hY]
  simpa [realSymmetricSystem] using
    Realization.split_moment (complexify X) (complexify Y)
      (complexify U) (complexify V) hx hy

theorem realSymmetricSystem_momentZero_iff {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ)
    (U V : Matrix (Fin n) (Fin m) ℝ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (realSymmetricSystem X Y U V).MomentZero ↔
      X * Y - Y * X = V * Uᵀ - U * Vᵀ := by
  rw [Realization.MomentZero, realSymmetricSystem_moment X Y U V hX hY]
  have hscalar : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [smul_eq_zero]
  simp only [hscalar, false_or]
  rw [← complexify_zero, complexify_injective.eq_iff]
  constructor <;> intro h <;> ext i j
  all_goals
    have he := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at he ⊢
    linarith

end KempfNess
