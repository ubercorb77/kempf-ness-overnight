import KempfNess.ReachableDecomposition
import Mathlib.LinearAlgebra.Semisimple

/-! Normal matrices and the autonomous complement are semisimple with squarefree native minimal polynomial. -/

namespace KempfNess.Realization

open Matrix

theorem normal_invariant_projection {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * Aᴴ = Aᴴ * A) (K : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hK : ∀ x ∈ K, Matrix.toEuclideanLin A x ∈ K) :
    subspaceProjection K * A = A * subspaceProjection K := by
  let v : KempfNess.Realization n 0 0 := ⟨A, 0, 0⟩
  have hv : v.MomentZero := by
    simp only [MomentZero, moment, v, Matrix.conjTranspose_zero, Matrix.mul_zero,
      add_zero, hA, sub_self]
  exact (balanced_orthogonal_input_projection_reduces v hv _
    (subspaceProjection_hermitian _) (subspaceProjection_idempotent _)
    (subspaceProjection_invariant K A hK) (by simp [v])).1

theorem normal_orthogonal_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * Aᴴ = Aᴴ * A) (K : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hK : ∀ x ∈ K, Matrix.toEuclideanLin A x ∈ K)
    (x : EuclideanSpace ℂ (Fin n)) (hx : x ∈ Kᗮ) :
    Matrix.toEuclideanLin A x ∈ Kᗮ := by
  apply K.starProjection_apply_eq_zero_iff.mp
  have hz := K.starProjection_apply_eq_zero_iff.mpr hx
  have h := congrArg Matrix.toEuclideanLin (normal_invariant_projection A hA K hK)
  simp only [toEuclideanLin_matrix_mul, subspaceProjection_toEuclideanLin] at h
  have he := LinearMap.congr_fun h x
  change K.starProjection (Matrix.toEuclideanLin A x) =
    Matrix.toEuclideanLin A (K.starProjection x) at he
  rw [hz, map_zero] at he
  exact he

theorem normal_toEuclideanLin_isSemisimple {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * Aᴴ = Aᴴ * A) : Module.End.IsSemisimple (Matrix.toEuclideanLin A) := by
  apply Module.End.isSemisimple_iff.mpr
  intro K hK
  refine ⟨Kᗮ, ?_, K.isCompl_orthogonal_of_hasOrthogonalProjection⟩
  change ∀ x ∈ K, Matrix.toEuclideanLin A x ∈ K at hK
  change ∀ x ∈ Kᗮ, Matrix.toEuclideanLin A x ∈ Kᗮ
  exact normal_orthogonal_invariant A hA K hK

theorem normal_minpoly_squarefree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * Aᴴ = Aᴴ * A) : Squarefree (minpoly ℂ (Matrix.toEuclideanLin A)) :=
  (normal_toEuclideanLin_isSemisimple A hA).minpoly_squarefree

theorem reachableAutonomous_isSemisimple {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    Module.End.IsSemisimple (Matrix.toEuclideanLin v.reachableAutonomous) :=
  normal_toEuclideanLin_isSemisimple _ (reachableAutonomous_normal v hv)

theorem reachableAutonomous_minpoly_squarefree {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    Squarefree (minpoly ℂ (Matrix.toEuclideanLin v.reachableAutonomous)) :=
  (reachableAutonomous_isSemisimple v hv).minpoly_squarefree

end KempfNess.Realization
