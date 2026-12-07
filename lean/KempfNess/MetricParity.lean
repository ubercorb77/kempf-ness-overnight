import KempfNess.HorizontalProjection
import KempfNess.TransposeGradients
import KempfNess.QuotientMetricForm

/-! Transpose parity of the native adjoint, inverse orbit operator and horizontal projector in all equal-port dimensions. -/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem orbitAdjoint_transpose {n m p : ℕ}
    (v w : KempfNess.Realization n m p) :
    v.transpose.orbitAdjoint w.transpose = -(v.orbitAdjoint w)ᵀ := by
  simp only [orbitAdjoint, Realization.transpose, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_conjTranspose,
    Matrix.conjTranspose_transpose]
  abel

theorem orbitAdjoint_transpose_fixed {n m : ℕ}
    (v w : KempfNess.Realization n m m) (hv : v.transpose = v)
    (hw : w.transpose = w) : (v.orbitAdjoint w)ᵀ = -v.orbitAdjoint w := by
  have h := orbitAdjoint_transpose v w
  rw [hv, hw] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

theorem orbitOperator_transpose {n m p : ℕ}
    (v : KempfNess.Realization n m p) (X : Matrix (Fin n) (Fin n) ℂ) :
    v.transpose.orbitOperator (-Xᵀ) = -(v.orbitOperator X)ᵀ := by
  unfold orbitOperator
  rw [← orbitTangent_transpose, orbitAdjoint_transpose]

theorem orbitOperator_inverse_transpose_fixed {n m : ℕ}
    (v : KempfNess.Realization n m m) (hc : v.Controllable)
    (hv : v.transpose = v) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : Yᵀ = -Y) :
    ((v.orbitOperatorEquiv hc).symm Y)ᵀ = -(v.orbitOperatorEquiv hc).symm Y := by
  let X := (v.orbitOperatorEquiv hc).symm Y
  have hLX : v.orbitOperator X = Y := (v.orbitOperatorEquiv hc).apply_symm_apply Y
  have h := orbitOperator_transpose v X
  rw [hv, hLX, hY, neg_neg] at h
  have he : -Xᵀ = X := orbitOperator_injective v hc (h.trans hLX.symm)
  exact neg_eq_iff_eq_neg.mp he

theorem horizontal_generator_skew {n m : ℕ}
    (v w : KempfNess.Realization n m m) (hc : v.Controllable)
    (hv : v.transpose = v) (hw : w.transpose = w) :
    ((v.orbitOperatorEquiv hc).symm (v.orbitAdjoint w))ᵀ =
      -(v.orbitOperatorEquiv hc).symm (v.orbitAdjoint w) :=
  orbitOperator_inverse_transpose_fixed v hc hv _ (orbitAdjoint_transpose_fixed v w hv hw)

theorem orbitTangent_skew_even {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.transpose = v)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = -X) :
    (v.orbitTangent X).transpose = v.orbitTangent X := by
  rw [orbitTangent_transpose, hv, hX, neg_neg]

theorem orbitTangent_symmetric_odd {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.transpose = v)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = X) :
    (v.orbitTangent X).transpose = (v.orbitTangent X).smul (-1) := by
  rw [orbitTangent_transpose, hv, hX, ← orbitTangent_smul, neg_one_smul]

theorem transpose_even_odd_orthogonal {n m : ℕ}
    (w z : KempfNess.Realization n m m) (hw : w.transpose = w)
    (hz : z.transpose = z.smul (-1)) : z.frobenius w = 0 := by
  have h := frobenius_transpose z w
  rw [hw, hz, frobenius_smul_left] at h
  simp only [star_neg, star_one, neg_one_mul] at h
  linear_combination -(1 / 2 : ℂ) * h

theorem symmetric_orbit_even_orthogonal {n m : ℕ}
    (v w : KempfNess.Realization n m m) (hv : v.transpose = v)
    (hw : w.transpose = w) (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = X) :
    (v.orbitTangent X).frobenius w = 0 :=
  transpose_even_odd_orthogonal w _ hw (orbitTangent_symmetric_odd v hv X hX)

theorem verticalProjection_transpose_fixed {n m : ℕ}
    (v w : KempfNess.Realization n m m) (hc : v.Controllable)
    (hv : v.transpose = v) (hw : w.transpose = w) :
    (v.verticalProjection hc w).transpose = v.verticalProjection hc w :=
  orbitTangent_skew_even v hv _ (horizontal_generator_skew v w hc hv hw)

theorem horizontalProjection_transpose_fixed {n m : ℕ}
    (v w : KempfNess.Realization n m m) (hc : v.Controllable)
    (hv : v.transpose = v) (hw : w.transpose = w) :
    (v.horizontalProjection hc w).transpose = v.horizontalProjection hc w := by
  rw [horizontalProjection_eq_add]
  change w.transpose.add ((v.verticalProjection hc w).transpose.smul (-1)) = _
  rw [hw, verticalProjection_transpose_fixed v w hc hv hw]

theorem horizontalProjection_only_skew {n m : ℕ}
    (v w : KempfNess.Realization n m m) (hc : v.Controllable)
    (hv : v.transpose = v) (hw : w.transpose = w) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, Xᵀ = -X ∧
      v.horizontalProjection hc w = w.add ((v.orbitTangent X).smul (-1)) ∧
      v.orbitAdjoint (w.add ((v.orbitTangent X).smul (-1))) = 0 := by
  refine ⟨(v.orbitOperatorEquiv hc).symm (v.orbitAdjoint w),
    horizontal_generator_skew v w hc hv hw, horizontalProjection_eq_add v hc w, ?_⟩
  change v.orbitAdjoint (w.add ((v.verticalProjection hc w).smul (-1))) = 0
  rw [← horizontalProjection_eq_add]
  exact horizontalProjection_adjoint_zero v hc w


end KempfNess.Realization
