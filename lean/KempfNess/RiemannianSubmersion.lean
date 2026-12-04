import KempfNess.QuotientRiemannianMetric
import KempfNess.BalancedRiemannianMetric

/-!
# The balanced projection is a Riemannian submersion

Both metrics are bundled smooth Riemannian metrics on the original
manifolds. The projection is smooth and surjective, its actual differential
is onto, and it preserves the metric on the orthogonal complement of its
kernel. These are the Riemannian-submersion properties. Horizontal lifts
also prove uniqueness of the downstairs metric.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem balanced_horizontal_iff_metric_orthogonal_kernel {n m p : ℕ}
    (v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0 ↔
      ∀ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
        balancedProjectionDerivative v η = 0 → (balancedRiemannianMetric n m p).inner v η ξ = 0 := by
  simpa only [balancedRiemannianMetric_induced] using
    balanced_horizontal_iff_orthogonal_projection_kernel v ξ

theorem balancedProjection_metric_isometry {n m p : ℕ}
    (v : BalancedLocus n m p) (ξ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v)
    (hξ : ∀ ζ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
      balancedProjectionDerivative v ζ = 0 → (balancedRiemannianMetric n m p).inner v ζ ξ = 0)
    (hη : ∀ ζ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
      balancedProjectionDerivative v ζ = 0 → (balancedRiemannianMetric n m p).inner v ζ η = 0) :
    (quotientRiemannianMetric n m p).inner (balancedProjection v)
      (balancedProjectionDerivative v ξ) (balancedProjectionDerivative v η) =
        (balancedRiemannianMetric n m p).inner v ξ η := by
  rw [balancedRiemannianMetric_induced]
  exact quotientRiemannianMetric_horizontal_isometry v ξ η
    ((balanced_horizontal_iff_metric_orthogonal_kernel v ξ).mpr hξ)
    ((balanced_horizontal_iff_metric_orthogonal_kernel v η).mpr hη)

theorem balancedProjection_riemannianSubmersion (n m p : ℕ) :
    Function.Surjective (@balancedProjection n m p) ∧
      ContMDiff (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, TransferModel n m p)) ⊤
        (@balancedProjection n m p) ∧
      ∀ v : BalancedLocus n m p,
        Function.Surjective (mfderiv (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, TransferModel n m p))
          balancedProjection v) ∧
        ∀ ξ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
          (∀ ζ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
            balancedProjectionDerivative v ζ = 0 → (balancedRiemannianMetric n m p).inner v ζ ξ = 0) →
          (∀ ζ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
            balancedProjectionDerivative v ζ = 0 → (balancedRiemannianMetric n m p).inner v ζ η = 0) →
          (quotientRiemannianMetric n m p).inner (balancedProjection v)
            (balancedProjectionDerivative v ξ) (balancedProjectionDerivative v η) =
              (balancedRiemannianMetric n m p).inner v ξ η :=
  ⟨balancedProjection_surjective n m p, balancedProjection_contMDiff n m p,
    fun v => ⟨balancedProjectionDerivative_surjective v, balancedProjection_metric_isometry v⟩⟩

theorem quotientMetricForm_unique {n m p : ℕ}
    (g : (q : TransferQuotient n m p) → TangentSpace (𝓘(ℝ, TransferModel n m p)) q →L[ℝ]
      TangentSpace (𝓘(ℝ, TransferModel n m p)) q →L[ℝ] ℝ)
    (hg : ∀ (v : BalancedLocus n m p) (ξ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v),
      (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0 →
      (balancedRealization v).orbitAdjoint (balancedTangentVector v η) = 0 →
      g (balancedProjection v) (balancedProjectionDerivative v ξ) (balancedProjectionDerivative v η) =
        (balancedRiemannianMetric n m p).inner v ξ η) :
    g = quotientMetricForm := by
  funext q
  apply ContinuousLinearMap.ext
  intro ξ
  apply ContinuousLinearMap.ext
  intro η
  let v := quotientBalancedRepresentative q
  let X := balancedQuotientHorizontalLift v ξ
  let Y := balancedQuotientHorizontalLift v η
  have hX := balancedQuotientHorizontalLift_spec v ξ
  have hY := balancedQuotientHorizontalLift_spec v η
  have ha := hg v X Y hX.2 hY.2
  have hb := quotientRiemannianMetric_horizontal_isometry v X Y hX.2 hY.2
  rw [balancedRiemannianMetric_induced] at ha
  have h := ha.trans hb.symm
  change g (balancedProjection v)
    (balancedProjectionDerivative v (balancedQuotientHorizontalLift v ξ))
    (balancedProjectionDerivative v (balancedQuotientHorizontalLift v η)) =
      quotientMetricForm (balancedProjection v)
        (balancedProjectionDerivative v (balancedQuotientHorizontalLift v ξ))
        (balancedProjectionDerivative v (balancedQuotientHorizontalLift v η)) at h
  rw [hX.1, hY.1, quotientBalancedRepresentative_spec q] at h
  exact h

theorem quotientRiemannianMetric_unique {n m p : ℕ}
    (g : Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, TransferModel n m p)) ⊤ (TransferModel n m p)
      (TangentSpace (𝓘(ℝ, TransferModel n m p)) (M := TransferQuotient n m p)))
    (hg : ∀ (v : BalancedLocus n m p) (ξ η : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v),
      (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0 →
      (balancedRealization v).orbitAdjoint (balancedTangentVector v η) = 0 →
      g.inner (balancedProjection v) (balancedProjectionDerivative v ξ) (balancedProjectionDerivative v η) =
        (balancedRiemannianMetric n m p).inner v ξ η) :
    g = quotientRiemannianMetric n m p := by
  have he := quotientMetricForm_unique g.inner hg
  cases g
  dsimp only [quotientRiemannianMetric] at he ⊢
  cases he
  rfl

end KempfNess.Realization
