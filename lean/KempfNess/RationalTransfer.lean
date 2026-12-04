import KempfNess.Gauge
import KempfNess.RationalInfinity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The source transfer formula as a matrix of rational functions

The pencil is invertible because its determinant is the nonzero monic
characteristic polynomial embedded in the rational-function field.
-/

namespace KempfNess

open Matrix
open scoped Polynomial

noncomputable def rationalPencil {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (RatFunc ℂ) :=
  Matrix.scalar (Fin n) (RatFunc.X : RatFunc ℂ) - A.map RatFunc.C

theorem rationalPencil_eq_charmatrix_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    rationalPencil A = A.charmatrix.map (algebraMap ℂ[X] (RatFunc ℂ)) := by
  ext i j : 2
  by_cases h : i = j
  · subst j
    simp [rationalPencil, Matrix.charmatrix, Matrix.scalar_apply]
  · simp [rationalPencil, Matrix.charmatrix, Matrix.scalar_apply, h]

theorem rationalPencil_det_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsUnit (rationalPencil A).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [rationalPencil_eq_charmatrix_map]
  change ((algebraMap ℂ[X] (RatFunc ℂ)).mapMatrix A.charmatrix).det ≠ 0
  rw [← RingHom.map_det]
  change algebraMap ℂ[X] (RatFunc ℂ) A.charpoly ≠ 0
  intro h
  apply A.charpoly_monic.ne_zero
  apply RatFunc.algebraMap_injective ℂ
  simpa only [map_zero] using h

theorem rationalPencil_mul_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    rationalPencil A * (rationalPencil A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (rationalPencil_det_isUnit A)

theorem rationalPencil_inv_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (rationalPencil A)⁻¹ * rationalPencil A = 1 :=
  Matrix.nonsing_inv_mul _ (rationalPencil_det_isUnit A)

namespace Realization

noncomputable def rationalTransfer {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix (Fin p) (Fin m) (RatFunc ℂ) :=
  v.C.map RatFunc.C * (rationalPencil v.A)⁻¹ * v.B.map RatFunc.C

end Realization
end KempfNess
