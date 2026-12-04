import KempfNess.LossGradients

/-!
# The gradient projects to the quotient metric gradient

At every balanced minimal realization, the actual quotient differential
sends the Frobenius gradient of the pulled-back loss to its quotient-metric
gradient. The ambient gradient is also the horizontal lift of that vector.
The induced balanced-manifold gradient is identified with both.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem quotientGradient_projection {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : BalancedLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v)) :
    quotientDerivative (balancedToMinimal v) (minimalLossGradient E (balancedToMinimal v)).coordinates =
      quotientGradient E (balancedProjection v) := by
  apply quotientGradient_unique
  intro ξ
  rw [quotientRiemannianMetric_balanced, quotientHorizontalLift_eq_of_lift _ _ _ rfl
    (minimalLossGradient_horizontal E (balancedToMinimal v) hE),
    minimalLossGradient_chainRule E (balancedToMinimal v) hE,
    (quotientHorizontalLift_spec (balancedToMinimal v) ξ).1]
  rfl

theorem quotientGradient_horizontalLift {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : BalancedLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v)) :
    quotientHorizontalLift (balancedToMinimal v) (quotientGradient E (balancedProjection v)) =
      minimalLossGradient E (balancedToMinimal v) :=
  quotientHorizontalLift_eq_of_lift _ _ _ (quotientGradient_projection E v hE)
    (minimalLossGradient_horizontal E (balancedToMinimal v) hE)

noncomputable def balancedLossGradient {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : BalancedLocus n m p) : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v :=
  metricDualVector (E := BalancedModel n m p) (balancedMetricForm v) (balancedMetricForm_pos v)
    (mfderiv (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ)) (E ∘ balancedProjection) v)

theorem balancedLossGradient_spec {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedRiemannianMetric n m p).inner v (balancedLossGradient E v) ξ =
      mfderiv (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ)) (E ∘ balancedProjection) v ξ :=
  metricDualVector_spec (E := BalancedModel n m p) (balancedMetricForm v) (balancedMetricForm_pos v) _ ξ

theorem balancedLossGradient_eq_horizontalLift {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : BalancedLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v)) :
    balancedLossGradient E v = balancedQuotientHorizontalLift v (quotientGradient E (balancedProjection v)) := by
  symm
  apply metricDualVector_unique (E := BalancedModel n m p) (balancedMetricForm v) (balancedMetricForm_pos v)
  intro ξ
  refine (balancedMetricForm_apply v (balancedQuotientHorizontalLift v
    (quotientGradient E (balancedProjection v))) ξ).trans ?_
  rw [balancedQuotientHorizontalLift_native,
    quotientGradient_horizontalLift E v hE, minimalLossGradient_chainRule E (balancedToMinimal v) hE,
    ← balancedProjectionDerivative_apply v ξ,
    mfderiv_comp v hE ((balancedProjection_contMDiff n m p).mdifferentiableAt (by simp))]
  rfl

theorem balancedLossGradient_native {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : BalancedLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v)) :
    balancedTangentVector v (balancedLossGradient E v) = minimalLossGradient E (balancedToMinimal v) := by
  rw [balancedLossGradient_eq_horizontalLift E v hE, balancedQuotientHorizontalLift_native,
    quotientGradient_horizontalLift E v hE]

theorem balancedLossGradient_projects {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : BalancedLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v)) :
    balancedProjectionDerivative v (balancedLossGradient E v) = quotientGradient E (balancedProjection v) := by
  rw [balancedLossGradient_eq_horizontalLift E v hE]
  exact (balancedQuotientHorizontalLift_spec v _).1

end KempfNess.Realization
