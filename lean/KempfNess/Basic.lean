import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Realizations, moment map and infinitesimal gauge action

Conventions: `RESULTS.md:4-6`, `scripts/kn.py:1-20`, and reference notes §1.
`MomentZero` only asserts the displayed matrix equation. It does not encode
minimality or the global minimizing property of a realization.
-/

namespace KempfNess

open Matrix

structure Realization (n m p : ℕ) where
  A : Matrix (Fin n) (Fin n) ℂ
  B : Matrix (Fin n) (Fin m) ℂ
  C : Matrix (Fin p) (Fin n) ℂ

namespace Realization

variable {n m p : ℕ}

noncomputable def moment (v : Realization n m p) : Matrix (Fin n) (Fin n) ℂ :=
  v.A * v.Aᴴ - v.Aᴴ * v.A + v.B * v.Bᴴ - v.Cᴴ * v.C

def MomentZero (v : Realization n m p) : Prop := v.moment = 0

def transpose (v : Realization n m p) : Realization n p m :=
  ⟨v.Aᵀ, v.Cᵀ, v.Bᵀ⟩

def dual (v : Realization n m p) : Realization n p m :=
  ⟨v.Aᴴ, v.Cᴴ, v.Bᴴ⟩

noncomputable def orbitTangent (v : Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) : Realization n m p :=
  ⟨X * v.A - v.A * X, X * v.B, -(v.C * X)⟩

noncomputable def orbitAdjoint (v w : Realization n m p) :
    Matrix (Fin n) (Fin n) ℂ :=
  w.A * v.Aᴴ - v.Aᴴ * w.A + w.B * v.Bᴴ - v.Cᴴ * w.C

@[simp] theorem transpose_transpose (v : Realization n m p) :
    v.transpose.transpose = v := by
  cases v
  simp [transpose, Matrix.transpose_transpose]

@[simp] theorem dual_dual (v : Realization n m p) : v.dual.dual = v := by
  cases v
  simp [dual]

theorem moment_hermitian (v : Realization n m p) : v.momentᴴ = v.moment := by
  simp [moment, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul]

theorem moment_dual (v : Realization n m p) : v.dual.moment = -v.moment := by
  simp only [moment, dual, Matrix.conjTranspose_conjTranspose]
  abel

theorem orbitAdjoint_self (v : Realization n m p) : v.orbitAdjoint v = v.moment :=
  rfl

end Realization
end KempfNess
