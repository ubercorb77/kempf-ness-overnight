import KempfNess.SmoothLocalSections
import KempfNess.HorizontalSmoothness

/-!
# Smooth local balanced sections of the original quotient

The real submersion theorem supplies a local balanced section through every
balanced representative. Its derivative is a right inverse to the actual
balanced projection derivative. Horizontal projection of that derivative
gives the already constructed unique horizontal lift.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem exists_balanced_local_section {n m p : ℕ} (v : BalancedLocus n m p) :
    ∃ (U : TopologicalSpace.Opens (TransferQuotient n m p))
      (s : TransferQuotient n m p → BalancedLocus n m p),
      balancedProjection v ∈ U ∧ s (balancedProjection v) = v ∧
        ContMDiffOn (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p)) ⊤ s U ∧
          ∀ q ∈ U, balancedProjection (s q) = q :=
  exists_smooth_open_local_section ((balancedProjection_contMDiff n m p) v)
    (balancedProjectionDerivative_surjective v)

noncomputable def balancedSectionDomain {n m p : ℕ} (v : BalancedLocus n m p) :
    TopologicalSpace.Opens (TransferQuotient n m p) :=
  Classical.choose (exists_balanced_local_section v)

noncomputable def balancedSectionFunction {n m p : ℕ} (v : BalancedLocus n m p) :
    TransferQuotient n m p → BalancedLocus n m p :=
  Classical.choose (Classical.choose_spec (exists_balanced_local_section v))

theorem balancedSection_spec {n m p : ℕ} (v : BalancedLocus n m p) :
    balancedProjection v ∈ balancedSectionDomain v ∧
      balancedSectionFunction v (balancedProjection v) = v ∧
        ContMDiffOn (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p)) ⊤
          (balancedSectionFunction v) (balancedSectionDomain v) ∧
            ∀ q ∈ balancedSectionDomain v, balancedProjection (balancedSectionFunction v q) = q :=
  Classical.choose_spec (Classical.choose_spec (exists_balanced_local_section v))

noncomputable def balancedSection {n m p : ℕ} (v : BalancedLocus n m p)
    (q : balancedSectionDomain v) : BalancedLocus n m p := balancedSectionFunction v q.val

theorem balancedSection_contMDiff {n m p : ℕ} (v : BalancedLocus n m p) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p)) ⊤
      (balancedSection v) := by
  intro q
  have h := ((balancedSection_spec v).2.2.1).contMDiffAt
    ((balancedSectionDomain v).isOpen.mem_nhds q.property)
  exact h.comp q (contMDiff_subtype_val (I := 𝓘(ℝ, TransferModel n m p))
    (n := ⊤) (U := balancedSectionDomain v) q)

theorem balancedSection_rightInverse {n m p : ℕ} (v : BalancedLocus n m p)
    (q : balancedSectionDomain v) : balancedProjection (balancedSection v q) = q.val :=
  (balancedSection_spec v).2.2.2 q.val q.property

theorem balancedSection_base {n m p : ℕ} (v : BalancedLocus n m p) :
    balancedSection v ⟨balancedProjection v, (balancedSection_spec v).1⟩ = v :=
  (balancedSection_spec v).2.1

theorem balancedSection_derivative_rightInverse {n m p : ℕ} (v : BalancedLocus n m p)
    (q : balancedSectionDomain v) :
    (balancedProjectionDerivative (balancedSection v q)).comp
      (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p)) (balancedSection v) q) =
        ContinuousLinearMap.id ℝ (TransferModel n m p) := by
  have hd := mfderiv_comp q
    ((balancedProjection_contMDiff n m p).mdifferentiableAt (by simp))
    ((balancedSection_contMDiff v).mdifferentiableAt (by simp))
  have he : balancedProjection ∘ balancedSection v =
      (Subtype.val : balancedSectionDomain v → TransferQuotient n m p) :=
    funext (balancedSection_rightInverse v)
  rw [he, openInclusion_mfderiv] at hd
  exact hd.symm

theorem balancedSection_horizontalLift {n m p : ℕ} (v : BalancedLocus n m p)
    (q : balancedSectionDomain v) (ζ : TransferModel n m p) :
    quotientHorizontalLift (balancedToMinimal (balancedSection v q)) ζ =
      (balancedRealization (balancedSection v q)).horizontalProjection (balancedSection v q).property.1.1
        (balancedTangentVector (balancedSection v q)
          (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p))
            (balancedSection v) q ζ)) := by
  let w := balancedSection v q
  let η := mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p)) (balancedSection v) q ζ
  have hd : quotientDerivative (balancedToMinimal w) (balancedTangentVector w η).coordinates = ζ :=
    (balancedProjectionDerivative_apply w η).symm.trans
      (congrArg (fun L : TransferModel n m p →L[ℝ] TransferModel n m p => L ζ)
        (balancedSection_derivative_rightInverse v q))
  calc
    quotientHorizontalLift (balancedToMinimal w) ζ =
        quotientHorizontalLift (balancedToMinimal w)
          (quotientDerivative (balancedToMinimal w) (balancedTangentVector w η).coordinates) :=
      congrArg (quotientHorizontalLift (balancedToMinimal w)) hd.symm
    _ = _ := quotientHorizontalLift_eq_projection (balancedToMinimal w) (balancedTangentVector w η)

theorem balancedProjection_isOpenMap (n m p : ℕ) : IsOpenMap (@balancedProjection n m p) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨s, hsa, hsmooth, hright⟩ := exists_contMDiffAt_local_section
    ((balancedProjection_contMDiff n m p) v) (balancedProjectionDerivative_surjective v)
  have hmem : ∀ᶠ q in 𝓝 (balancedProjection v), s q ∈ U := by
    apply hsmooth.continuousAt.eventually
    rw [hsa]
    exact hU.mem_nhds hv
  filter_upwards [hmem, hright] with q hq he
  exact ⟨s q, hq, he⟩

theorem balancedProjection_isOpenQuotientMap (n m p : ℕ) :
    IsOpenQuotientMap (@balancedProjection n m p) :=
  ⟨balancedProjection_surjective n m p, (balancedProjection_contMDiff n m p).continuous,
    balancedProjection_isOpenMap n m p⟩

end KempfNess.Realization
