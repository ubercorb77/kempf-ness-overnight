import KempfNess.SISOTrainingStep
import KempfNess.AmbientLossGradient

/-!
The next unrestricted SISO gradient is not the quotient natural gradient.
The actual quotient points agree. Their actual Markov differentials rule out
every real rescaling, using the constructed quotient metric and gradient.
-/

namespace KempfNess.SISOTraining

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def currentPoint : MinimalLocus 2 1 1 :=
  ⟨current.coordinates, current_minimal⟩

noncomputable def balancedPoint : BalancedLocus 2 1 1 :=
  ⟨balanced.coordinates, balanced_minimal, balanced_balanced⟩

noncomputable def startPoint : BalancedLocus 2 1 1 :=
  ⟨start.coordinates, start_minimal, start_balanced⟩

theorem quotient_point_eq :
    balancedProjection balancedPoint = transferQuotientMk currentPoint := by
  apply (transferQuotientMk_eq_iff _ _).mpr
  change balanced.rationalTransfer = current.rationalTransfer
  rw [balanced_eq_gauge, rationalTransfer_gauge]

noncomputable def quotientLoss : TransferQuotient 2 1 1 → ℝ :=
  quotientMarkovFitLoss 4 targetMatrix

theorem balanced_gradient_projects :
    quotientDerivative (balancedToMinimal balancedPoint) balancedGradient.coordinates =
      quotientGradient quotientLoss (transferQuotientMk currentPoint) := by
  rw [← quotient_point_eq]
  exact ambientGradient_projects_to_quotientGradient loss quotientLoss
    balancedPoint (quotientMarkovFitLoss_pullback 4 targetMatrix)
    ((quotientMarkovFitLoss_contMDiff 2 1 1 4 targetMatrix).mdifferentiableAt (by simp))
    balancedGradient balanced_gradient

theorem current_quotient_not_collinear (a : ℝ) :
    quotientDerivative currentPoint currentGradient.coordinates ≠
      a • quotientGradient quotientLoss (transferQuotientMk currentPoint) := by
  rw [← balanced_gradient_projects]
  intro he
  have hm (k : ℕ) : current.markovVariation currentGradient k =
      a • balanced.markovVariation balancedGradient k := by
    have hx := congrArg
      (fun ξ : TransferModel 2 1 1 =>
        ((quotientMarkovDerivative (transferQuotientMk currentPoint) k).restrictScalars ℝ) ξ) he
    dsimp only at hx
    rw [map_smul] at hx
    change quotientMarkovDerivative (transferQuotientMk currentPoint) k
      (quotientDerivative currentPoint currentGradient.coordinates) =
        a • quotientMarkovDerivative (transferQuotientMk currentPoint) k
          (quotientDerivative (balancedToMinimal balancedPoint) balancedGradient.coordinates) at hx
    rw [quotientMarkovDerivative_apply_quotientDerivative, ← quotient_point_eq] at hx
    change current.markovVariation currentGradient k =
      a • quotientMarkovDerivative (transferQuotientMk (balancedToMinimal balancedPoint)) k
        (quotientDerivative (balancedToMinimal balancedPoint) balancedGradient.coordinates) at hx
    rw [quotientMarkovDerivative_apply_quotientDerivative] at hx
    exact hx
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) (hm 0)
  have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) (hm 1)
  change (current.markovVariation currentGradient 0 0 0).re =
    (a • balanced.markovVariation balancedGradient 0 0 0).re at h0
  change (current.markovVariation currentGradient 1 0 0).re =
    (a • balanced.markovVariation balancedGradient 1 0 0).re at h1
  rw [current_variation_zero, balanced_variation_zero] at h0
  rw [current_variation_one, balanced_variation_one] at h1
  norm_num [Complex.real_smul, Complex.mul_re, Complex.mul_im] at h0 h1
  linarith

end KempfNess.SISOTraining
