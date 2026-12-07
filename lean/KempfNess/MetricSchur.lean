import KempfNess.MetricParity
import KempfNess.CayleyCoordinates

/-! A concrete frame for every complex transpose-skew generator gives the exact Schur correction for the native quotient metric. -/

namespace KempfNess

open Matrix

theorem frameComplement_gram {α β ι : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (V : Matrix α ι ℂ) :
    ((1 - frameProjector T hT) * V)ᴴ * ((1 - frameProjector T hT) * V) =
      Vᴴ * V - (Vᴴ * T) * (Tᴴ * T)⁻¹ * (Vᴴ * T)ᴴ := by
  have hH : (1 - frameProjector T hT)ᴴ = 1 - frameProjector T hT := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, frameProjector_hermitian]
  have hI : (1 - frameProjector T hT) * (1 - frameProjector T hT) =
      1 - frameProjector T hT := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, frameProjector_idempotent]
    abel
  calc
    _ = Vᴴ * ((1 - frameProjector T hT) * (1 - frameProjector T hT)) * V := by
      rw [Matrix.conjTranspose_mul, hH]
      simp only [Matrix.mul_assoc]
    _ = Vᴴ * V - Vᴴ * frameProjector T hT * V := by
      rw [hI, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = _ := by
      rw [frameProjector_eq_inverse]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]

namespace Realization

open scoped Topology Manifold Matrix.Norms.Elementwise ComplexOrder

noncomputable def skewTangentVectorLinearMap {n m p : ℕ}
    (v : KempfNess.Realization n m p) :
    (Cayley.Coordinate n → ℂ) →ₗ[ℂ] (RealizationIndex n m p → ℂ) where
  toFun k := (v.orbitTangent (Cayley.parameterMatrix k)).vector
  map_add' k h := by
    change (v.orbitTangent (Cayley.parameterLinear n (k + h))).vector = _
    rw [map_add, orbitTangent_add, vector_add]
    rfl
  map_smul' a k := by
    change (v.orbitTangent (Cayley.parameterLinear n (a • k))).vector = _
    rw [map_smul, orbitTangent_smul, vector_smul]
    rfl

noncomputable def skewOrbitMatrix {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix (RealizationIndex n m p) (Cayley.Coordinate n) ℂ :=
  LinearMap.toMatrix' v.skewTangentVectorLinearMap

theorem skewOrbitMatrix_mulVec {n m p : ℕ} (v : KempfNess.Realization n m p)
    (k : Cayley.Coordinate n → ℂ) :
    v.skewOrbitMatrix *ᵥ k = (v.orbitTangent (Cayley.parameterMatrix k)).vector :=
  LinearMap.toMatrix'_mulVec v.skewTangentVectorLinearMap k

theorem skewOrbitMatrix_injective {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hc : v.Controllable) : Function.Injective (fun k => v.skewOrbitMatrix *ᵥ k) := by
  intro k h he
  change v.skewOrbitMatrix *ᵥ k = v.skewOrbitMatrix *ᵥ h at he
  rw [skewOrbitMatrix_mulVec, skewOrbitMatrix_mulVec] at he
  exact Cayley.parameterMatrix_injective n
    (orbitTangent_injective v hc (vector_injective he))

theorem skewOrbitMatrix_gram_posDef {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hc : v.Controllable) : (v.skewOrbitMatrixᴴ * v.skewOrbitMatrix).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (skewOrbitMatrix_injective v hc)

theorem skewOrbitMatrix_horizontal_kernel {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hc : v.Controllable) :
    v.skewOrbitMatrixᴴ *ᵥ (v.horizontalProjection hc w).vector = 0 := by
  apply (orthogonal_range_iff_adjoint_zero _ _).mp
  intro k
  rw [skewOrbitMatrix_mulVec, vector_pairing]
  exact horizontalProjection_orthogonal v hc w _

theorem horizontalProjection_vector_skew {n m : ℕ}
    (v w : KempfNess.Realization n m m) (hc : v.Controllable)
    (hv : v.transpose = v) (hw : w.transpose = w) :
    (v.horizontalProjection hc w).vector =
      frameComplement v.skewOrbitMatrix (skewOrbitMatrix_injective v hc) w.vector := by
  obtain ⟨k, hk⟩ := Cayley.parameterMatrix_surjective_skew
    ((v.orbitOperatorEquiv hc).symm (v.orbitAdjoint w))
    (horizontal_generator_skew v w hc hv hw)
  have he : w.vector = (v.horizontalProjection hc w).vector + v.skewOrbitMatrix *ᵥ k := by
    rw [skewOrbitMatrix_mulVec, hk]
    simpa only [vector_add, verticalProjection] using
      (congrArg vector (horizontalProjection_decomposition v hc w)).symm
  rw [he, frameComplement_shift, frameComplement_fixes_adjoint_kernel _ _ _
    (skewOrbitMatrix_horizontal_kernel v w hc)]

def liftMatrix {n m p : ℕ} {ι : Type*} (w : ι → KempfNess.Realization n m p) :
    Matrix (RealizationIndex n m p) ι ℂ := fun a i => (w i).vector a

theorem liftMatrix_gram_entry {n m p : ℕ} {ι : Type*}
    (w : ι → KempfNess.Realization n m p) (i j : ι) :
    ((liftMatrix w)ᴴ * liftMatrix w) i j = (w i).frobenius (w j) := by
  change (∑ a, star ((w i).vector a) * (w j).vector a) = _
  exact vector_pairing (w i) (w j)

theorem horizontalLiftMatrix_skew {n m : ℕ} {ι : Type*}
    (v : KempfNess.Realization n m m) (hc : v.Controllable)
    (hv : v.transpose = v) (w : ι → KempfNess.Realization n m m)
    (hw : ∀ i, (w i).transpose = w i) :
    liftMatrix (fun i => v.horizontalProjection hc (w i)) =
      (1 - frameProjector v.skewOrbitMatrix (skewOrbitMatrix_injective v hc)) * liftMatrix w := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext a i
  have h := congrFun (horizontalProjection_vector_skew v (w i) hc hv (hw i)) a
  simpa only [liftMatrix, frameComplement, Matrix.sub_mul, Matrix.one_mul,
    Matrix.sub_apply, Pi.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

theorem horizontalLiftMatrix_gram_skew {n m : ℕ} {ι : Type*}
    (v : KempfNess.Realization n m m) (hc : v.Controllable)
    (hv : v.transpose = v) (w : ι → KempfNess.Realization n m m)
    (hw : ∀ i, (w i).transpose = w i) :
    (liftMatrix (fun i => v.horizontalProjection hc (w i)))ᴴ *
      liftMatrix (fun i => v.horizontalProjection hc (w i)) =
    (liftMatrix w)ᴴ * liftMatrix w -
      ((liftMatrix w)ᴴ * v.skewOrbitMatrix) * (v.skewOrbitMatrixᴴ * v.skewOrbitMatrix)⁻¹ *
      ((liftMatrix w)ᴴ * v.skewOrbitMatrix)ᴴ := by
  rw [horizontalLiftMatrix_skew v hc hv w hw]
  exact frameComplement_gram _ (skewOrbitMatrix_injective v hc) _

theorem quotientMetricForm_skew_schur {n m : ℕ} {ι : Type*}
    (v : BalancedLocus n m m) (w : ι → KempfNess.Realization n m m)
    (hv : (minimalRealization (balancedToMinimal v)).transpose =
      minimalRealization (balancedToMinimal v))
    (hw : ∀ i, (w i).transpose = w i) (i j : ι) :
    quotientMetricForm (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) (w i).coordinates)
      (quotientDerivative (balancedToMinimal v) (w j).coordinates) =
    (((liftMatrix w)ᴴ * liftMatrix w -
      ((liftMatrix w)ᴴ * (minimalRealization (balancedToMinimal v)).skewOrbitMatrix) *
        ((minimalRealization (balancedToMinimal v)).skewOrbitMatrixᴴ *
          (minimalRealization (balancedToMinimal v)).skewOrbitMatrix)⁻¹ *
        ((liftMatrix w)ᴴ * (minimalRealization (balancedToMinimal v)).skewOrbitMatrix)ᴴ) i j).re := by
  rw [quotientMetricForm_eq_balanced]
  have h := congrArg (fun M => (M i j).re)
    (horizontalLiftMatrix_gram_skew (minimalRealization (balancedToMinimal v))
      (balancedToMinimal v).property.1 hv w hw)
  dsimp only at h
  rw [liftMatrix_gram_entry] at h
  exact (quotientRealPairing_apply (balancedToMinimal v)
    (quotientDerivative (balancedToMinimal v) (w i).coordinates)
    (quotientDerivative (balancedToMinimal v) (w j).coordinates)).trans (by
      rw [quotientHorizontalLift_eq_projection, quotientHorizontalLift_eq_projection]
      exact h)

end Realization
end KempfNess
