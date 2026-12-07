import KempfNess.FrameDeterminant

/-! The complex Hermitian pairing is reconstructed from the existing intrinsic real quotient metric. -/

namespace KempfNess.FrameDeterminant

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

/-- Reconstruct the complex Hermitian pairing from the actual real quotient metric. -/
noncomputable def quotientHermitianPairing {n m p : ℕ} (q : TransferQuotient n m p)
    (ξ η : TransferModel n m p) : ℂ :=
  (quotientMetricForm q ξ η : ℂ) + Complex.I * (quotientMetricForm q (Complex.I • ξ) η : ℂ)

theorem quotientHermitianPairing_eq_balanced {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ η : TransferModel n m p) :
    quotientHermitianPairing (balancedProjection v) ξ η =
      (quotientHorizontalLift (balancedToMinimal v) ξ).frobenius
        (quotientHorizontalLift (balancedToMinimal v) η) := by
  rw [quotientHermitianPairing, quotientMetricForm_eq_balanced]
  change (quotientRealPairing (balancedToMinimal v) ξ η : ℂ) +
    Complex.I * (quotientRealPairing (balancedToMinimal v) (Complex.I • ξ) η : ℂ) = _
  simp only [quotientRealPairing_apply, quotientHorizontalLift_smul, Realization.frobenius_smul_left]
  apply Complex.ext <;> simp [Complex.star_def, Complex.mul_re, Complex.mul_im]

theorem quotient_hermitian_entry {n m p : ℕ} {ι : Type*}
    (v : BalancedLocus n m p) (w : ι → KempfNess.Realization n m p) (i j : ι) :
    quotientHermitianPairing (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) (w i).coordinates)
      (quotientDerivative (balancedToMinimal v) (w j).coordinates) =
      ((liftMatrix (fun k => (minimalRealization (balancedToMinimal v)).horizontalProjection
        (balancedToMinimal v).property.1 (w k)))ᴴ *
        liftMatrix (fun k => (minimalRealization (balancedToMinimal v)).horizontalProjection
          (balancedToMinimal v).property.1 (w k))) i j := by
  rw [quotientHermitianPairing_eq_balanced, quotientHorizontalLift_eq_projection,
    quotientHorizontalLift_eq_projection, liftMatrix_gram_entry]

end KempfNess.FrameDeterminant

