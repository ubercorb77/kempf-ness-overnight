import KempfNess.QuotientRealGeometry
import KempfNess.BalancedGeometry
import KempfNess.BalancedGauge

/-!
# The actual projection from the balanced manifold

The balanced subset maps to the same minimal gauge quotient. Its projection
is surjective and real smooth. Its manifold derivative is proved to be the
real restriction of the complex quotient derivative composed with the actual
balanced inclusion derivative.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

def balancedToMinimal {n m p : ℕ} (v : BalancedLocus n m p) : MinimalLocus n m p :=
  ⟨v.val, v.property.1⟩

theorem minimalRealization_balancedToMinimal {n m p : ℕ} (v : BalancedLocus n m p) :
    minimalRealization (balancedToMinimal v) = balancedRealization v := rfl

def balancedProjection {n m p : ℕ} (v : BalancedLocus n m p) : TransferQuotient n m p :=
  transferQuotientMk (balancedToMinimal v)

theorem balancedProjection_eq_iff {n m p : ℕ} (v w : BalancedLocus n m p) :
    balancedProjection v = balancedProjection w ↔
      (balancedRealization v).rationalTransfer = (balancedRealization w).rationalTransfer :=
  transferQuotientMk_eq_iff _ _

theorem balancedProjection_surjective (n m p : ℕ) :
    Function.Surjective (@balancedProjection n m p) := by
  intro q
  obtain ⟨v, rfl⟩ := transferQuotientMk_surjective n m p q
  obtain ⟨g, hgm, hmu, _⟩ := minimal_exists_balanced_minimum (minimalRealization v) v.property
  let w : BalancedLocus n m p := ⟨(gauge g (minimalRealization v)).coordinates, hgm, hmu⟩
  refine ⟨w, (transferQuotientMk_eq_iff _ _).mpr ?_⟩
  exact rationalTransfer_gauge (minimalRealization v) g

theorem balancedToMinimal_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, Ambient n m p)) ⊤
      (@balancedToMinimal n m p) :=
  (contMDiff_intoOpen_iff (𝓘(ℝ, BalancedModel n m p)) (minimalOpenSet n m p)
    balancedToMinimal).mpr (balanced_inclusion_contMDiff n m p)

theorem balancedProjection_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, TransferModel n m p)) ⊤
      (@balancedProjection n m p) :=
  (transferQuotientMk_real_contMDiff n m p).comp (balancedToMinimal_contMDiff n m p)

theorem balancedToMinimal_mfderiv {n m p : ℕ} (v : BalancedLocus n m p) :
    mfderiv (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, Ambient n m p)) balancedToMinimal v =
      balancedInclusionDerivative v := by
  have hd := mfderiv_comp v
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Ambient n m p)) (n := ⊤)
      (U := minimalOpenSet n m p)).mdifferentiableAt (by simp))
    ((balancedToMinimal_contMDiff n m p).mdifferentiableAt (by simp))
  rw [openInclusion_mfderiv] at hd
  apply ContinuousLinearMap.ext
  intro ξ
  exact (congrArg (fun L : BalancedModel n m p →L[ℝ] Ambient n m p => L ξ) hd).symm

noncomputable def balancedProjectionDerivative {n m p : ℕ} (v : BalancedLocus n m p) :
    BalancedModel n m p →L[ℝ] TransferModel n m p :=
  mfderiv (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, TransferModel n m p)) balancedProjection v

theorem balancedProjectionDerivative_eq {n m p : ℕ} (v : BalancedLocus n m p) :
    balancedProjectionDerivative v =
      ((quotientDerivative (balancedToMinimal v)).restrictScalars ℝ).comp
        (balancedInclusionDerivative v) := by
  have hd := mfderiv_comp v
    ((transferQuotientMk_real_contMDiff n m p).mdifferentiableAt (by simp))
    ((balancedToMinimal_contMDiff n m p).mdifferentiableAt (by simp))
  rw [transferQuotientMk_real_mfderiv, balancedToMinimal_mfderiv] at hd
  exact hd

theorem balancedProjectionDerivative_apply {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    balancedProjectionDerivative v ξ =
      quotientDerivative (balancedToMinimal v) (balancedTangentVector v ξ).coordinates := by
  rw [balancedProjectionDerivative_eq]
  rfl

end KempfNess.Realization
