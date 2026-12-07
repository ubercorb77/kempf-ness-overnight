import KempfNess.SymmetricFrameGram

/-! The correctly weighted determinant of the native complex restriction. -/

namespace KempfNess.SymmetricFrame

open Matrix Realization

theorem operatorMatrix_determinant {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) :
    (operatorMatrix v hv).det = (2 : ℂ)^n * ((‖(squareMatrix v).det‖^2 : ℝ) : ℂ) := by
  have he := congrArg Matrix.det (operatorMatrix_gram v hv)
  rw [Matrix.det_mul, domainMetric_det, Matrix.det_smul, Matrix.det_mul,
    Matrix.det_conjTranspose] at he
  simp only [Index, Fintype.card_sum, Fintype.card_fin] at he
  rw [pow_add, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at he
  apply mul_left_cancel₀ (show (2 : ℂ)^Fintype.card (Cayley.Coordinate n) ≠ 0
    from pow_ne_zero _ (by norm_num))
  rw [he]
  ring

theorem restrictedOperator_determinant {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) :
    LinearMap.det (restrictedOperator v hv) =
      (2 : ℂ)^n * ((‖(squareMatrix v).det‖^2 : ℝ) : ℂ) := by
  rw [← operatorMatrix_det, operatorMatrix_determinant]

theorem spectral_restricted_determinant {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (l psi : Fin n → ℂ) :
    LinearMap.det (restrictedOperator (symmetricSpectralFamily g l psi)
      (symmetricSpectralFamily_transpose g hg l psi)) =
      (((2 : ℝ)^n * (∏ i, ‖psi i ^ 2‖) * ‖(Matrix.vandermonde l).det‖^2 : ℝ) : ℂ) := by
  rw [restrictedOperator_determinant, squareMatrix_spectral_det_norm g hg]
  have hp : (∏ i, ‖psi i‖)^2 = ∏ i, ‖psi i^2‖ := by
    simp only [norm_pow]
    rw [Finset.prod_pow]
  rw [mul_pow, hp]
  push_cast
  ring

end KempfNess.SymmetricFrame
