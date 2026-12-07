import KempfNess.MetricTwo

/-! The scalar correction formula equals the actual quotient metric in two-state symmetric systems. -/

namespace KempfNess.MetricTwo

open Matrix Realization GramNormal
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem quotientMetricForm_rank_one {m : ℕ} (v : BalancedLocus 2 m m)
    (w z : KempfNess.Realization 2 m m)
    (hv : (minimalRealization (balancedToMinimal v)).transpose =
      minimalRealization (balancedToMinimal v))
    (hw : w.transpose = w) (hz : z.transpose = z) :
    let P := (minimalRealization (balancedToMinimal v)).orbitTangent generator
    quotientMetricForm (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) w.coordinates)
      (quotientDerivative (balancedToMinimal v) z.coordinates) =
    (w.frobenius z - w.frobenius P * P.frobenius z / P.frobenius P).re := by
  rw [quotientMetricForm_eq_balanced]
  exact (quotientRealPairing_apply (balancedToMinimal v)
    (quotientDerivative (balancedToMinimal v) w.coordinates)
    (quotientDerivative (balancedToMinimal v) z.coordinates)).trans (by
      rw [quotientHorizontalLift_eq_projection, quotientHorizontalLift_eq_projection]
      exact congrArg Complex.re (horizontal_pairing_formula
        (minimalRealization (balancedToMinimal v)) w z (balancedToMinimal v).property.1 hv hw hz))

theorem quotientMetricForm_spectral_rank_one (v : BalancedLocus 2 1 1)
    (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (l psi : Fin 2 → ℂ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ))
    (hs : minimalRealization (balancedToMinimal v) = symmetricSpectralFamily g l psi)
    (hpsi : ∀ i, psi i ≠ 0) (i j : Fin 2 ⊕ Fin 2) :
    let P := (minimalRealization (balancedToMinimal v)).orbitTangent generator
    let W := fun k => (spectralCoordinateLift g psi k).frobenius P
    quotientMetricForm (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) (spectralCoordinateLift g psi i).coordinates)
      (quotientDerivative (balancedToMinimal v) (spectralCoordinateLift g psi j).coordinates) =
    (spectralLiftGram psi (frameGram g) i j - W i * star (W j) / (P.energy : ℂ)).re := by
  have hv : (minimalRealization (balancedToMinimal v)).transpose =
      minimalRealization (balancedToMinimal v) := by
    rw [hs]
    exact symmetricSpectralFamily_transpose g hg l psi
  have h := quotientMetricForm_rank_one v (spectralCoordinateLift g psi i)
    (spectralCoordinateLift g psi j) hv (spectralCoordinateLift_transpose g hg psi i)
    (spectralCoordinateLift_transpose g hg psi j)
  dsimp only at h ⊢
  rw [spectralCoordinateLift_gram g psi hpsi,
    ← Realization.frobenius_star_comm (spectralCoordinateLift g psi j)
      ((minimalRealization (balancedToMinimal v)).orbitTangent generator), pairing_self_real] at h
  exact h

end KempfNess.MetricTwo
