import KempfNess.MatrixConjugacy
import KempfNess.HermitianSpectrum
import Mathlib.Topology.Algebra.Polynomial

/-! Semisimple matrix conjugacy orbits are closed in the ordinary matrix topology. -/

namespace KempfNess.Realization

open Matrix
open scoped Polynomial

theorem aeval_conjugate {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A : Matrix (Fin n) (Fin n) ℂ) (q : ℂ[X]) :
    Polynomial.aeval (conjugate g A) q = conjugate g (Polynomial.aeval A q) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, map_add, hq, hr]
    simp only [conjugate, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← conjugate_pow]
    simp [conjugate, Algebra.algebraMap_eq_smul_one]

theorem toEuclideanLin_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (q : ℂ[X]) :
    Matrix.toEuclideanLin (Polynomial.aeval A q) = Polynomial.aeval (Matrix.toEuclideanLin A) q := by
  change (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℂ (Fin n))) (Polynomial.aeval A q) =
    Polynomial.aeval ((Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℂ (Fin n))) A) q
  exact (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℂ (Fin n))) A q).symm

theorem charpoly_constant_on_conjugacy_closure {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hB : B ∈ closure (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g A))) :
    B.charpoly = A.charpoly := by
  apply Polynomial.funext
  intro z
  have hc : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => X.charpoly.eval z) := by
    simp_rw [Matrix.eval_charpoly]
    exact (continuous_const.sub continuous_id).matrix_det
  have ho : Set.EqOn (fun X : Matrix (Fin n) (Fin n) ℂ => X.charpoly.eval z)
      (fun _ => A.charpoly.eval z)
      (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g A)) := by
    rintro X ⟨g, rfl⟩
    change (conjugate g A).charpoly.eval z = A.charpoly.eval z
    rw [conjugate, KempfNess.charpoly_conjugate_of_mul_eq_one _ _ _ (Units.mul_inv g)]
  exact ho.closure hc continuous_const hB

theorem aeval_zero_on_conjugacy_closure {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (q : ℂ[X]) (hq : Polynomial.aeval A q = 0)
    (hB : B ∈ closure (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g A))) :
    Polynomial.aeval B q = 0 := by
  have ho : Set.EqOn (fun X : Matrix (Fin n) (Fin n) ℂ => Polynomial.aeval X q)
      (fun _ => 0)
      (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g A)) := by
    rintro X ⟨g, rfl⟩
    change Polynomial.aeval (conjugate g A) q = 0
    rw [aeval_conjugate, hq]
    simp only [conjugate, Matrix.mul_zero, Matrix.zero_mul]
  exact ho.closure q.continuous_aeval continuous_const hB

theorem semisimple_on_conjugacy_closure {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : Module.End.IsSemisimple (Matrix.toEuclideanLin A))
    (hB : B ∈ closure (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g A))) :
    Module.End.IsSemisimple (Matrix.toEuclideanLin B) := by
  let q := minpoly ℂ (Matrix.toEuclideanLin A)
  have hq : Polynomial.aeval A q = 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_aeval, map_zero]
    exact minpoly.aeval ℂ (Matrix.toEuclideanLin A)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.minpoly_squarefree
  rw [← toEuclideanLin_aeval, aeval_zero_on_conjugacy_closure A B q hq hB, map_zero]

theorem semisimple_matrix_conjugacy_orbit_closed {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : Module.End.IsSemisimple (Matrix.toEuclideanLin A)) :
    IsClosed (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g A)) := by
  apply isClosed_of_closure_subset
  intro B hB
  exact semisimple_matrix_conjugate_of_charpoly_eq A B hA
    (semisimple_on_conjugacy_closure A B hA hB)
    (charpoly_constant_on_conjugacy_closure A B hB).symm

theorem normal_matrix_conjugacy_orbit_closed {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A * Aᴴ = Aᴴ * A) :
    IsClosed (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g A)) :=
  semisimple_matrix_conjugacy_orbit_closed A (normal_toEuclideanLin_isSemisimple A hA)

end KempfNess.Realization
