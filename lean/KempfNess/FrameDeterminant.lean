import KempfNess.MetricFormula
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The complete orbit/lift Gram determinant factors through the actual horizontal projector and quotient metric. -/

namespace KempfNess.FrameDeterminant

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise ComplexOrder

theorem frame_gram_det {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (V : Matrix α ι ℂ) :
    ((Matrix.fromCols T V)ᴴ * Matrix.fromCols T V).det =
      (Tᴴ * T).det *
        (((1 - frameProjector T hT) * V)ᴴ * ((1 - frameProjector T hT) * V)).det := by
  letI : Invertible (Tᴴ * T) := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self T hT).isUnit)
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul_fromCols, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    frameComplement_gram]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem horizontal_lift_matrix {n m p : ℕ} {ι : Type*}
    (v : KempfNess.Realization n m p) (hc : v.Controllable)
    (w : ι → KempfNess.Realization n m p) :
    liftMatrix (fun i => v.horizontalProjection hc (w i)) =
      (1 - frameProjector v.orbitMatrix (orbitMatrix_mulVec_injective v hc)) * liftMatrix w := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext a i
  have h := congrFun (horizontalProjection_vector v hc (w i)) a
  simpa only [liftMatrix, frameComplement, Matrix.sub_mul, Matrix.one_mul,
    Matrix.sub_apply, Pi.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

theorem realization_frame_gram_det {n m p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : KempfNess.Realization n m p) (hc : v.Controllable)
    (w : ι → KempfNess.Realization n m p) :
    ((Matrix.fromCols v.orbitMatrix (liftMatrix w))ᴴ *
      Matrix.fromCols v.orbitMatrix (liftMatrix w)).det =
      (v.orbitMatrixᴴ * v.orbitMatrix).det *
        ((liftMatrix (fun i => v.horizontalProjection hc (w i)))ᴴ *
          liftMatrix (fun i => v.horizontalProjection hc (w i))).det := by
  rw [horizontal_lift_matrix]
  exact frame_gram_det _ (orbitMatrix_mulVec_injective v hc) _

theorem quotient_metric_entry {n m p : ℕ} {ι : Type*}
    (v : BalancedLocus n m p) (w : ι → KempfNess.Realization n m p) (i j : ι) :
    quotientMetricForm (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) (w i).coordinates)
      (quotientDerivative (balancedToMinimal v) (w j).coordinates) =
      (((liftMatrix (fun k => (minimalRealization (balancedToMinimal v)).horizontalProjection
        (balancedToMinimal v).property.1 (w k)))ᴴ *
        liftMatrix (fun k => (minimalRealization (balancedToMinimal v)).horizontalProjection
          (balancedToMinimal v).property.1 (w k))) i j).re := by
  rw [quotientMetricForm_eq_balanced, liftMatrix_gram_entry]
  exact (quotientRealPairing_apply (balancedToMinimal v)
    (quotientDerivative (balancedToMinimal v) (w i).coordinates)
    (quotientDerivative (balancedToMinimal v) (w j).coordinates)).trans (by
      rw [quotientHorizontalLift_eq_projection, quotientHorizontalLift_eq_projection])

end KempfNess.FrameDeterminant
