import KempfNess.MetricSchur
import KempfNess.MetricSpectralGram
import KempfNess.MetricSpectralCalculus
import KempfNess.SkewExponential

/-! The explicit Hermitian Schur formula equals the horizontal lift Gram and its real part equals the actual quotient metric, including the exponential gauge. -/

namespace KempfNess.Realization

open Matrix GramNormal
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem spectralLiftMatrix_gram {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) :
    (liftMatrix (spectralCoordinateLift g psi))ᴴ * liftMatrix (spectralCoordinateLift g psi) =
      spectralLiftGram psi (frameGram g) := by
  ext i j
  rw [liftMatrix_gram_entry, spectralCoordinateLift_gram g psi hpsi]

theorem horizontalSpectralLiftMatrix_gram {n : ℕ}
    (v : KempfNess.Realization n 1 1) (hc : v.Controllable)
    (hv : v.transpose = v) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (psi : Fin n → ℂ) (hpsi : ∀ i, psi i ≠ 0) :
    let W := (liftMatrix (spectralCoordinateLift g psi))ᴴ * v.skewOrbitMatrix
    (liftMatrix (fun i => v.horizontalProjection hc (spectralCoordinateLift g psi i)))ᴴ *
      liftMatrix (fun i => v.horizontalProjection hc (spectralCoordinateLift g psi i)) =
    spectralLiftGram psi (frameGram g) - W * (v.skewOrbitMatrixᴴ * v.skewOrbitMatrix)⁻¹ * Wᴴ := by
  have h := horizontalLiftMatrix_gram_skew v hc hv (spectralCoordinateLift g psi)
    (spectralCoordinateLift_transpose g hg psi)
  rw [spectralLiftMatrix_gram g psi hpsi] at h
  exact h

theorem quotientMetricForm_spectral_formula {n : ℕ} (v : BalancedLocus n 1 1)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l psi : Fin n → ℂ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (hs : minimalRealization (balancedToMinimal v) = symmetricSpectralFamily g l psi)
    (hpsi : ∀ i, psi i ≠ 0) (i j : Fin n ⊕ Fin n) :
    let T := (minimalRealization (balancedToMinimal v)).skewOrbitMatrix
    let W := (liftMatrix (spectralCoordinateLift g psi))ᴴ * T
    quotientMetricForm (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) (spectralCoordinateLift g psi i).coordinates)
      (quotientDerivative (balancedToMinimal v) (spectralCoordinateLift g psi j).coordinates) =
    ((spectralLiftGram psi (frameGram g) - W * (Tᴴ * T)⁻¹ * Wᴴ) i j).re := by
  have hv : (minimalRealization (balancedToMinimal v)).transpose =
      minimalRealization (balancedToMinimal v) := by
    rw [hs]
    exact symmetricSpectralFamily_transpose g hg l psi
  have h := quotientMetricForm_skew_schur v (spectralCoordinateLift g psi) hv
    (spectralCoordinateLift_transpose g hg psi) i j
  rw [spectralLiftMatrix_gram g psi hpsi] at h
  exact h

open scoped Matrix.Norms.Operator in
theorem quotientMetricForm_spectral_exponential {n : ℕ} (v : BalancedLocus n 1 1)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) (l psi : Fin n → ℂ)
    (hs : minimalRealization (balancedToMinimal v) =
      symmetricSpectralFamily (SkewExponential.halfGauge (SkewExponential.generator K)) l psi)
    (hpsi : ∀ i, psi i ≠ 0) (i j : Fin n ⊕ Fin n) :
    let g := SkewExponential.halfGauge (SkewExponential.generator K)
    let T := (minimalRealization (balancedToMinimal v)).skewOrbitMatrix
    let W := (liftMatrix (spectralCoordinateLift g psi))ᴴ * T
    quotientMetricForm (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) (spectralCoordinateLift g psi i).coordinates)
      (quotientDerivative (balancedToMinimal v) (spectralCoordinateLift g psi j).coordinates) =
    ((spectralLiftGram psi (NormedSpace.exp ℂ (SkewExponential.generator K)) -
      W * (Tᴴ * T)⁻¹ * Wᴴ) i j).re := by
  let g := SkewExponential.halfGauge (SkewExponential.generator K)
  have hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    calc
      _ = (g : Matrix (Fin n) (Fin n) ℂ)ᵀ *
          ((g : Matrix (Fin n) (Fin n) ℂ) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [Units.mul_inv, Matrix.mul_one]
      _ = ((g : Matrix (Fin n) (Fin n) ℂ)ᵀ * (g : Matrix (Fin n) (Fin n) ℂ)) *
          (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by
        rw [SkewExponential.halfGauge_orthogonal _ (SkewExponential.generator_transpose K hK),
          Matrix.one_mul]
  have he : frameGram g = NormedSpace.exp ℂ (SkewExponential.generator K) :=
    SkewExponential.halfGauge_gram _ (SkewExponential.generator_hermitian K hK)
  have h := quotientMetricForm_spectral_formula v g l psi hg hs hpsi i j
  rw [he] at h
  exact h

end KempfNess.Realization
