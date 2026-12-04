import KempfNess.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transpose symmetry and the orbit Gram form

Source: `RESULTS.md:284-287`. The pairing is the complex Frobenius pairing,
conjugate-linear in its first argument. Orthogonality for its real part follows
immediately. No moment-map or minimality assumption is needed here.
-/

namespace KempfNess

open Matrix

noncomputable def frobenius {n m : ℕ}
    (M N : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  ∑ i, ∑ j, star (M i j) * N i j

theorem frobenius_eq_trace {n m : ℕ}
    (M N : Matrix (Fin n) (Fin m) ℂ) :
    frobenius M N = Matrix.trace (Mᴴ * N) := by
  simp only [frobenius, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact Finset.sum_comm

@[simp] theorem frobenius_add_right {n m : ℕ}
    (M N P : Matrix (Fin n) (Fin m) ℂ) :
    frobenius M (N + P) = frobenius M N + frobenius M P := by
  simp [frobenius, mul_add, Finset.sum_add_distrib]

@[simp] theorem frobenius_sub_right {n m : ℕ}
    (M N P : Matrix (Fin n) (Fin m) ℂ) :
    frobenius M (N - P) = frobenius M N - frobenius M P := by
  simp [frobenius, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem frobenius_sub_left {n m : ℕ}
    (M N P : Matrix (Fin n) (Fin m) ℂ) :
    frobenius (M - N) P = frobenius M P - frobenius N P := by
  simp [frobenius, sub_mul, Finset.sum_sub_distrib]

theorem frobenius_mul_right {n m p : ℕ}
    (M : Matrix (Fin n) (Fin m) ℂ) (N : Matrix (Fin m) (Fin p) ℂ)
    (P : Matrix (Fin n) (Fin p) ℂ) :
    frobenius (M * N) P = frobenius M (P * Nᴴ) := by
  simp only [frobenius_eq_trace, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem frobenius_mul_left {n m p : ℕ}
    (M : Matrix (Fin n) (Fin m) ℂ) (N : Matrix (Fin m) (Fin p) ℂ)
    (P : Matrix (Fin n) (Fin p) ℂ) :
    frobenius (M * N) P = frobenius N (Mᴴ * P) := by
  simp only [frobenius_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[simp] theorem frobenius_transpose {n m : ℕ}
    (M N : Matrix (Fin n) (Fin m) ℂ) : frobenius Mᵀ Nᵀ = frobenius M N := by
  exact Finset.sum_comm

@[simp] theorem frobenius_neg_left {n m : ℕ}
    (M N : Matrix (Fin n) (Fin m) ℂ) : frobenius (-M) N = -frobenius M N := by
  simp [frobenius, Finset.sum_neg_distrib]

@[simp] theorem frobenius_neg_right {n m : ℕ}
    (M N : Matrix (Fin n) (Fin m) ℂ) : frobenius M (-N) = -frobenius M N := by
  simp [frobenius, Finset.sum_neg_distrib]

namespace Realization

noncomputable def frobenius {n m p : ℕ} (v w : Realization n m p) : ℂ :=
  KempfNess.frobenius v.A w.A + KempfNess.frobenius v.B w.B +
    KempfNess.frobenius v.C w.C

@[simp] theorem frobenius_transpose {n m p : ℕ} (v w : Realization n m p) :
    v.transpose.frobenius w.transpose = v.frobenius w := by
  simp only [frobenius, transpose, KempfNess.frobenius_transpose]
  ring

theorem orbitTangent_transpose {n m p : ℕ} (v : Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (v.orbitTangent X).transpose = v.transpose.orbitTangent (-Xᵀ) := by
  unfold orbitTangent transpose
  congr 1 <;> simp [Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
  noncomm_ring

noncomputable def gram {n m p : ℕ} (v : Realization n m p)
    (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (v.orbitTangent X).frobenius (v.orbitTangent Y)

theorem orbitAdjoint_pairing {n m p : ℕ} (v w : Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (v.orbitTangent X).frobenius w = KempfNess.frobenius X (v.orbitAdjoint w) := by
  unfold frobenius orbitTangent orbitAdjoint
  rw [KempfNess.frobenius_sub_left, KempfNess.frobenius_neg_left,
    frobenius_mul_right X v.A w.A, frobenius_mul_left v.A X w.A,
    frobenius_mul_right X v.B w.B, frobenius_mul_left v.C X w.C]
  simp only [KempfNess.frobenius_sub_right, KempfNess.frobenius_add_right]
  ring

theorem gram_eq_adjoint_pairing {n m p : ℕ} (v : Realization n m p)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    v.gram X Y = KempfNess.frobenius X (v.orbitAdjoint (v.orbitTangent Y)) :=
  orbitAdjoint_pairing v (v.orbitTangent Y) X

theorem gram_eq {n m p : ℕ} (v : Realization n m p)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    v.gram X Y =
      KempfNess.frobenius (X * v.A - v.A * X) (Y * v.A - v.A * Y) +
      KempfNess.frobenius (X * v.B) (Y * v.B) +
      KempfNess.frobenius (v.C * X) (v.C * Y) := by
  simp [gram, frobenius, orbitTangent]

theorem gram_transpose {n m p : ℕ} (v : Realization n m p)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    v.transpose.gram (-Xᵀ) (-Yᵀ) = v.gram X Y := by
  rw [gram, ← orbitTangent_transpose, ← orbitTangent_transpose, frobenius_transpose]
  rfl

@[simp] theorem gram_neg_left {n m p : ℕ} (v : Realization n m p)
    (X Y : Matrix (Fin n) (Fin n) ℂ) : v.gram (-X) Y = -v.gram X Y := by
  have h : (-X) * v.A - v.A * (-X) = -(X * v.A - v.A * X) := by noncomm_ring
  simp only [gram_eq]
  rw [h]
  simp only [Matrix.neg_mul, Matrix.mul_neg, KempfNess.frobenius_neg_left]
  ring

@[simp] theorem gram_neg_right {n m p : ℕ} (v : Realization n m p)
    (X Y : Matrix (Fin n) (Fin n) ℂ) : v.gram X (-Y) = -v.gram X Y := by
  have h : (-Y) * v.A - v.A * (-Y) = -(Y * v.A - v.A * Y) := by noncomm_ring
  simp only [gram_eq]
  rw [h]
  simp only [Matrix.neg_mul, Matrix.mul_neg, KempfNess.frobenius_neg_right]
  ring

theorem gram_skew_symmetric_zero {n m : ℕ} (v : Realization n m m)
    (hv : v.transpose = v) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) (hY : Yᵀ = Y) : v.gram X Y = 0 := by
  have h := gram_transpose v X Y
  rw [hv, hX, hY, neg_neg, gram_neg_right] at h
  linear_combination -(1 / 2 : ℂ) * h

theorem gram_symmetric_skew_zero {n m : ℕ} (v : Realization n m m)
    (hv : v.transpose = v) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = X) (hY : Yᵀ = -Y) : v.gram X Y = 0 := by
  have h := gram_transpose v X Y
  rw [hv, hX, hY, neg_neg, gram_neg_left] at h
  linear_combination -(1 / 2 : ℂ) * h

end Realization
end KempfNess
