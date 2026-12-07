import KempfNess.BalancedReachable

/-! The native orthonormal reachable frame and its exact orthogonal projection. -/

namespace KempfNess.Realization

open Matrix

noncomputable def subspaceFrame {n : ℕ} (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    Matrix (Fin n) (Fin (Module.finrank ℂ K)) ℂ :=
  fun i j => (stdOrthonormalBasis ℂ K j : EuclideanSpace ℂ (Fin n)) i

theorem subspaceFrame_leftInverse {n : ℕ} (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (subspaceFrame K)ᴴ * subspaceFrame K = 1 := by
  classical
  ext i j
  rw [← inner_matrix_col_col]
  change inner ℂ (stdOrthonormalBasis ℂ K i) (stdOrthonormalBasis ℂ K j) = _
  rw [orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ K).orthonormal, Matrix.one_apply]

theorem subspaceFrame_mulVec {n : ℕ} (K : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (x : Fin (Module.finrank ℂ K) → ℂ) :
    WithLp.toLp 2 (subspaceFrame K *ᵥ x) =
      ((stdOrthonormalBasis ℂ K).repr.symm (WithLp.toLp 2 x) : EuclideanSpace ℂ (Fin n)) := by
  ext i
  have h := congrArg (((EuclideanSpace.projₗ i).comp K.subtype) : K → ℂ)
    ((stdOrthonormalBasis ℂ K).sum_repr_symm (WithLp.toLp 2 x))
  simp only [map_sum, map_smul] at h
  simpa [subspaceFrame, Matrix.mulVec, dotProduct, mul_comm] using h

theorem subspaceFrame_conjTranspose_mulVec {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (x : Fin n → ℂ) :
    WithLp.toLp 2 ((subspaceFrame K)ᴴ *ᵥ x) =
      (stdOrthonormalBasis ℂ K).repr (K.orthogonalProjection (WithLp.toLp 2 x)) := by
  ext i
  rw [(stdOrthonormalBasis ℂ K).repr_apply_apply,
    Submodule.inner_orthogonalProjection_eq_of_mem_left]
  change _ = inner ℂ (WithLp.toLp 2 (fun j => subspaceFrame K j i)) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, WithLp.ofLp_toLp,
    Pi.star_apply, PiLp.toLp_apply, mul_comm]

theorem subspaceFrame_projection {n : ℕ} (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceFrame K * (subspaceFrame K)ᴴ = subspaceProjection K := by
  apply Matrix.toEuclideanLin.injective
  rw [subspaceProjection_toEuclideanLin]
  apply LinearMap.ext
  intro x
  change WithLp.toLp 2 ((subspaceFrame K * (subspaceFrame K)ᴴ) *ᵥ WithLp.ofLp x) = _
  rw [← Matrix.mulVec_mulVec, subspaceFrame_mulVec, subspaceFrame_conjTranspose_mulVec,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem subspaceFrame_mulVec_mem {n : ℕ} (K : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (x : Fin (Module.finrank ℂ K) → ℂ) : WithLp.toLp 2 (subspaceFrame K *ᵥ x) ∈ K := by
  rw [subspaceFrame_mulVec]
  exact Submodule.coe_mem _

theorem subspaceProjection_mul_subspaceFrame {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceProjection K * subspaceFrame K = subspaceFrame K := by
  rw [← subspaceFrame_projection, Matrix.mul_assoc, subspaceFrame_leftInverse, Matrix.mul_one]

theorem subspaceFrame_conjTranspose_mul_projection {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (subspaceFrame K)ᴴ * subspaceProjection K = (subspaceFrame K)ᴴ := by
  rw [← subspaceFrame_projection, ← Matrix.mul_assoc, subspaceFrame_leftInverse, Matrix.one_mul]

end KempfNess.Realization
