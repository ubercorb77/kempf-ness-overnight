import KempfNess.MetricTwoExponential
import KempfNess.MetricTwoRank
import KempfNess.MetricTwoQuotient

/-! Elementary hyperbolic matrices give the source realization, lifts, Gram and actual quotient metric with an exact rank-one correction. -/

namespace KempfNess.MetricTwo

open Matrix Realization GramNormal NormedSpace
open scoped Topology Manifold Matrix.Norms.Operator

theorem hyperbolicMatrix_transpose (a : ℝ) :
    (hyperbolicMatrix a)ᵀ = hyperbolicMatrix (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hyperbolicMatrix, Real.cosh_neg, Real.sinh_neg]

theorem hyperbolicMatrix_inverse (a : ℝ) :
    (hyperbolicMatrix a)⁻¹ = hyperbolicMatrix (-a) := by
  have he : (Complex.I * ((-a : ℝ) : ℂ)) • generator =
      -((Complex.I * (a : ℂ)) • generator) := by simp
  rw [← exp_real_generator a, ← Matrix.exp_neg, ← he, exp_real_generator]

theorem halfGauge_inverse_hyperbolic (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K) :
    (↑(SkewExponential.halfGauge (SkewExponential.generator K))⁻¹ :
      Matrix (Fin 2) (Fin 2) ℂ) = hyperbolicMatrix (-(K 0 1 / 2)) := by
  rw [Matrix.coe_units_inv, halfGauge_hyperbolic K hK, hyperbolicMatrix_inverse]

theorem halfGauge_transpose_inverse (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K) :
    (SkewExponential.halfGauge (SkewExponential.generator K) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ =
      (↑(SkewExponential.halfGauge (SkewExponential.generator K))⁻¹ :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [halfGauge_hyperbolic K hK, hyperbolicMatrix_transpose, halfGauge_inverse_hyperbolic K hK]

noncomputable def elementaryFamily (a : ℝ) (l psi : Fin 2 → ℂ) :
    KempfNess.Realization 2 1 1 :=
  ⟨hyperbolicMatrix (a / 2) * Matrix.diagonal l * hyperbolicMatrix (-(a / 2)),
    hyperbolicMatrix (a / 2) * Matrix.of (fun i (_ : Fin 1) => psi i),
    Matrix.of (fun (_ : Fin 1) i => psi i) * hyperbolicMatrix (-(a / 2))⟩

theorem spectralFamily_elementary (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (l psi : Fin 2 → ℂ) :
    symmetricSpectralFamily (SkewExponential.halfGauge (SkewExponential.generator K)) l psi =
      elementaryFamily (K 0 1) l psi := by
  simp only [symmetricSpectralFamily, Realization.gauge, Realization.conjugate,
    halfGauge_hyperbolic K hK, halfGauge_inverse_hyperbolic K hK, elementaryFamily]
  rfl

noncomputable def elementaryLift (a : ℝ) (psi : Fin 2 → ℂ) :
    Fin 2 ⊕ Fin 2 → KempfNess.Realization 2 1 1
  | Sum.inl i => elementaryFamily a (Pi.single i 1) 0
  | Sum.inr i => elementaryFamily a 0 (Pi.single i ((2 * psi i)⁻¹))

theorem spectralLift_elementary (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (psi : Fin 2 → ℂ) (i : Fin 2 ⊕ Fin 2) :
    spectralCoordinateLift (SkewExponential.halfGauge (SkewExponential.generator K)) psi i =
      elementaryLift (K 0 1) psi i := by
  cases i <;> exact spectralFamily_elementary K hK _ _

noncomputable def elementaryLiftGram (a : ℝ) (psi : Fin 2 → ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (hyperbolicMatrix a ⊙ hyperbolicMatrix a) 0 0
    (fun i j => (2 * hyperbolicMatrix a i j) / (4 * star (psi i) * psi j))

theorem spectralLiftGram_elementary (a : ℝ) (psi : Fin 2 → ℂ) :
    spectralLiftGram psi (hyperbolicMatrix a) = elementaryLiftGram a psi := by
  rw [spectralLiftGram, hyperbolicMatrix_inverse, ← hyperbolicMatrix_transpose,
    Matrix.transpose_transpose]
  ext i j
  cases i <;> cases j <;> simp [elementaryLiftGram, Matrix.transpose_apply] <;> ring

noncomputable def elementaryMetric (a : ℝ) (l psi : Fin 2 → ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  let P := (elementaryFamily a l psi).orbitTangent generator
  let W := fun i => (elementaryLift a psi i).frobenius P
  fun i j => elementaryLiftGram a psi i j - W i * star (W j) / (P.energy : ℂ)

theorem quotientMetricForm_elementary (v : BalancedLocus 2 1 1)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K) (l psi : Fin 2 → ℂ)
    (hs : minimalRealization (balancedToMinimal v) = elementaryFamily (K 0 1) l psi)
    (hpsi : ∀ i, psi i ≠ 0) (i j : Fin 2 ⊕ Fin 2) :
    quotientMetricForm (balancedProjection v)
      (quotientDerivative (balancedToMinimal v) (elementaryLift (K 0 1) psi i).coordinates)
      (quotientDerivative (balancedToMinimal v) (elementaryLift (K 0 1) psi j).coordinates) =
      (elementaryMetric (K 0 1) l psi i j).re := by
  have h := quotientMetricForm_spectral_rank_one v
    (SkewExponential.halfGauge (SkewExponential.generator K)) l psi
    (halfGauge_transpose_inverse K hK) (hs.trans (spectralFamily_elementary K hK l psi).symm)
    hpsi i j
  dsimp only at h
  simp only [spectralLift_elementary K hK, halfGauge_gram_hyperbolic K hK,
    spectralLiftGram_elementary, hs] at h
  exact h

theorem elementary_correction_rank_one (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (l psi : Fin 2 → ℂ) (hl : Function.Injective l) (hpsi : ∀ i, psi i ≠ 0) :
    (elementaryLiftGram (K 0 1) psi - elementaryMetric (K 0 1) l psi).rank = 1 := by
  have h := spectral_correction_rank_one
    (SkewExponential.halfGauge (SkewExponential.generator K))
    (halfGauge_transpose_inverse K hK) l psi hl hpsi
  have he : correction (symmetricSpectralFamily
      (SkewExponential.halfGauge (SkewExponential.generator K)) l psi)
      (symmetricSpectralFamily_minimal _ l psi hl hpsi).1
      (spectralCoordinateLift (SkewExponential.halfGauge (SkewExponential.generator K)) psi) =
      elementaryLiftGram (K 0 1) psi - elementaryMetric (K 0 1) l psi := by
    rw [correction_outer _ _ (symmetricSpectralFamily_transpose _ (halfGauge_transpose_inverse K hK) l psi)
      _ (spectralCoordinateLift_transpose _ (halfGauge_transpose_inverse K hK) psi)]
    ext i j
    simp only [Matrix.vecMulVec_apply, spectralLift_elementary K hK, spectralFamily_elementary K hK,
      Matrix.sub_apply, elementaryMetric, pairing_self_real]
    rw [← Realization.frobenius_star_comm (elementaryLift (K 0 1) psi j)
      ((elementaryFamily (K 0 1) l psi).orbitTangent generator)]
    ring
  rw [he] at h
  exact h

end KempfNess.MetricTwo
