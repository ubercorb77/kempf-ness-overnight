import KempfNess.MetricParity

/-! The native quotient horizontal lift and actual quotient metric inherit the transpose-parity reduction. -/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem quotientHorizontalLift_transpose_fixed {n m : ℕ}
    (v : MinimalLocus n m m) (w : KempfNess.Realization n m m)
    (hv : (minimalRealization v).transpose = minimalRealization v)
    (hw : w.transpose = w) :
    (quotientHorizontalLift v (quotientDerivative v w.coordinates)).transpose =
      quotientHorizontalLift v (quotientDerivative v w.coordinates) := by
  rw [quotientHorizontalLift_eq_projection]
  exact horizontalProjection_transpose_fixed (minimalRealization v) w v.property.1 hv hw

theorem quotientMetricForm_only_skew {n m : ℕ} (v : BalancedLocus n m m)
    (w z : KempfNess.Realization n m m)
    (hv : (minimalRealization (balancedToMinimal v)).transpose =
      minimalRealization (balancedToMinimal v))
    (hw : w.transpose = w) (hz : z.transpose = z) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, Xᵀ = -X ∧ Yᵀ = -Y ∧
      quotientMetricForm (balancedProjection v)
        (quotientDerivative (balancedToMinimal v) w.coordinates)
        (quotientDerivative (balancedToMinimal v) z.coordinates) =
      ((w.add (((minimalRealization (balancedToMinimal v)).orbitTangent X).smul (-1))).frobenius
        (z.add (((minimalRealization (balancedToMinimal v)).orbitTangent Y).smul (-1)))).re := by
  obtain ⟨X, hX, heX, _⟩ := horizontalProjection_only_skew
    (minimalRealization (balancedToMinimal v)) w (balancedToMinimal v).property.1 hv hw
  obtain ⟨Y, hY, heY, _⟩ := horizontalProjection_only_skew
    (minimalRealization (balancedToMinimal v)) z (balancedToMinimal v).property.1 hv hz
  refine ⟨X, Y, hX, hY, ?_⟩
  rw [quotientMetricForm_eq_balanced]
  exact (quotientRealPairing_apply (balancedToMinimal v)
    (quotientDerivative (balancedToMinimal v) w.coordinates)
    (quotientDerivative (balancedToMinimal v) z.coordinates)).trans (by
      rw [quotientHorizontalLift_eq_projection, quotientHorizontalLift_eq_projection, heX, heY])

end KempfNess.Realization
