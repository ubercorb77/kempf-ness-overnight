import KempfNess.SemisimpleConjugacy
import KempfNess.NormalSemisimple
import KempfNess.Kalman

/-! Native Euclidean endomorphism conjugacy transported to actual finite matrices. -/

namespace KempfNess.Realization

open Matrix

theorem toEuclideanLin_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.toEuclideanLin A).charpoly = A.charpoly := by
  rw [← LinearMap.charpoly_toMatrix (Matrix.toEuclideanLin A) (PiLp.basisFun 2 ℂ (Fin n))]
  rw [Matrix.toEuclideanLin_eq_toLin, LinearMap.toMatrix_toLin]

theorem semisimple_matrix_conjugate_of_charpoly_eq {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : Module.End.IsSemisimple (Matrix.toEuclideanLin A))
    (hB : Module.End.IsSemisimple (Matrix.toEuclideanLin B)) (h : A.charpoly = B.charpoly) :
    ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ, conjugate u A = B := by
  have hc : (Matrix.toEuclideanLin A).charpoly = (Matrix.toEuclideanLin B).charpoly := by
    rw [toEuclideanLin_charpoly, toEuclideanLin_charpoly, h]
  obtain ⟨e, he⟩ := KempfNess.semisimple_equiv_of_charpoly_eq _ _ hA hB hc
  let l := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let f := l.symm ≪≫ₗ e ≪≫ₗ l
  let u := stateEquivUnit f
  have hu : (u : Matrix (Fin n) (Fin n) ℂ) * A = B * (u : Matrix (Fin n) (Fin n) ℂ) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, u, stateEquivUnit_mulVec]
    exact congrArg WithLp.ofLp (he (WithLp.toLp 2 (Pi.single j 1)))
  refine ⟨u, ?_⟩
  change (u : Matrix (Fin n) (Fin n) ℂ) * A * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) = B
  rw [hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem normal_matrix_conjugate_of_charpoly_eq {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A * Aᴴ = Aᴴ * A)
    (hB : B * Bᴴ = Bᴴ * B) (h : A.charpoly = B.charpoly) :
    ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ, conjugate u A = B :=
  semisimple_matrix_conjugate_of_charpoly_eq A B
    (normal_toEuclideanLin_isSemisimple A hA) (normal_toEuclideanLin_isSemisimple B hB) h

end KempfNess.Realization
