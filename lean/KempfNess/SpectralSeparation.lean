import KempfNess.NormalSemisimple
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! Polynomial recovery of a projector from a normal separated autonomous matrix. -/

namespace KempfNess.Realization

open Matrix
open scoped Polynomial

theorem projection_complement_annihilates {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) ℂ) (hP : P * P = P) :
    ((1 - P) * A * (1 - P)) * P = 0 ∧ P * ((1 - P) * A * (1 - P)) = 0 := by
  have hp : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
  have ph : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  constructor
  · rw [Matrix.mul_assoc, hp, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ph, Matrix.zero_mul, Matrix.zero_mul]

theorem projection_separated_power {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P) (hAP : A * P = 0) (hPA : P * A = 0) (t : ℂ) (k : ℕ) :
    (A + t • P) ^ (k + 1) = A ^ (k + 1) + t ^ (k + 1) • P := by
  induction k with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ k ih =>
    have hz : A ^ (k + 1) * P = 0 := by rw [pow_succ, Matrix.mul_assoc, hAP, Matrix.mul_zero]
    rw [pow_succ (A + t • P) (k + 1), ih, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, hz, smul_zero,
      Matrix.smul_mul, hPA, smul_zero, Matrix.smul_mul, Matrix.mul_smul,
      hP, smul_smul, add_zero, zero_add, ← pow_succ, ← pow_succ]

theorem aeval_projection_separation {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P) (hAP : A * P = 0) (hPA : P * A = 0) (t : ℂ) (q : ℂ[X]) :
    Polynomial.aeval (A + t • P) q = Polynomial.aeval A q + (q.eval t - q.eval 0) • P := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, hq, hr, map_add, Polynomial.eval_add, Polynomial.eval_add]
    simp only [sub_smul, add_smul]
    abel
  | monomial k a =>
    cases k with
    | zero => simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C,
        Polynomial.eval_C, sub_self, zero_smul, add_zero]
    | succ k =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        projection_separated_power A P hP hAP hPA t k]
      simp only [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero k), mul_zero,
        sub_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        smul_add, smul_smul]

theorem projection_separation_normal {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * Aᴴ = Aᴴ * A) (hP : P.IsHermitian)
    (hAP : A * P = 0) (hPA : P * A = 0) (t : ℂ) :
    (A + t • P) * (A + t • P)ᴴ = (A + t • P)ᴴ * (A + t • P) := by
  have hp : P * Aᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul, hP.eq, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hAP
  have ph : Aᴴ * P = 0 := by
    simpa only [Matrix.conjTranspose_mul, hP.eq, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hPA
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hP.eq,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    hAP, hPA, hp, ph, smul_zero, add_zero, zero_add, smul_smul, hA]
  rw [mul_comm t (star t)]

theorem exists_projection_separating_polynomial {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (q : ℂ[X]) (t : ℂ), q.eval 0 = 0 ∧ Polynomial.aeval A q = 0 ∧ q.eval t ≠ 0 := by
  let q : ℂ[X] := Polynomial.X * A.charpoly
  have hn : q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (Matrix.charpoly_monic A).ne_zero
  have ht : ∃ t : ℂ, q.eval t ≠ 0 := by
    by_contra! h
    apply hn
    apply Polynomial.funext
    intro z
    simpa only [Polynomial.eval_zero] using h z
  obtain ⟨t, ht⟩ := ht
  refine ⟨q, t, ?_, ?_, ht⟩
  · simp only [q, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  · dsimp only [q]
    rw [map_mul, Matrix.aeval_self_charpoly, Matrix.mul_zero]

noncomputable def separatedAutonomous {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 - P) * A * (1 - P) + t • P

theorem balanced_separatedAutonomous_normal {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) (t : ℂ) :
    let D := separatedAutonomous v.A (subspaceProjection v.euclideanReachable) t
    D * Dᴴ = Dᴴ * D := by
  obtain ⟨hAP, hPA⟩ := projection_complement_annihilates v.A
    (subspaceProjection v.euclideanReachable) (subspaceProjection_idempotent _)
  exact projection_separation_normal v.reachableAutonomous _
    (reachableAutonomous_normal v hv) (subspaceProjection_hermitian _) hAP hPA t

end KempfNess.Realization
