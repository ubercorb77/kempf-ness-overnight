import KempfNess.Gram

/-!
# The complex orbit operator and its real structures

Source: reference notes, Theorem 4.2. These identities retain the moment-map
commutator away from the zero level; it is not silently discarded.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def orbitOperator {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  v.orbitAdjoint (v.orbitTangent X)

theorem orbitOperator_formula {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    v.orbitOperator X =
      X * v.A * v.Aᴴ - v.A * X * v.Aᴴ - v.Aᴴ * X * v.A + v.Aᴴ * v.A * X +
      X * (v.B * v.Bᴴ) + (v.Cᴴ * v.C) * X := by
  simp only [orbitOperator, orbitAdjoint, orbitTangent, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem orbitOperator_real_structure {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (v.orbitOperator X)ᴴ - v.orbitOperator Xᴴ = v.moment * Xᴴ - Xᴴ * v.moment := by
  simp only [orbitOperator_formula, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, moment]
  noncomm_ring

theorem orbitOperator_conjTranspose {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hmu : v.MomentZero) (X : Matrix (Fin n) (Fin n) ℂ) :
    (v.orbitOperator X)ᴴ = v.orbitOperator Xᴴ := by
  have h := orbitOperator_real_structure v X
  rw [show v.moment = 0 from hmu, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h
  exact sub_eq_zero.mp h

@[simp] theorem orbitOperator_neg {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) : v.orbitOperator (-X) = -v.orbitOperator X := by
  simp only [orbitOperator_formula, Matrix.neg_mul, Matrix.mul_neg]
  noncomm_ring

theorem orbitOperator_preserves_hermitian {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hmu : v.MomentZero) (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = X) :
    (v.orbitOperator X)ᴴ = v.orbitOperator X := by
  rw [orbitOperator_conjTranspose v hmu, hX]

theorem orbitOperator_preserves_skewHermitian {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hmu : v.MomentZero)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) :
    (v.orbitOperator X)ᴴ = -v.orbitOperator X := by
  rw [orbitOperator_conjTranspose v hmu, hX, orbitOperator_neg]

end KempfNess.Realization
