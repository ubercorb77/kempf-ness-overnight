import KempfNess.AmbientLossGradient
import KempfNess.EulerMoment

/-!
# A smooth local quotient step at a fixed representative

Adding a horizontal lift and projecting through the existing open chart gives
a smooth local map with the retraction identities at zero. At a balanced
representative it identifies a sufficiently small unrestricted Euler step.
This is a fixed-base construction; a globally smooth family over the quotient
tangent bundle and equivalence of whole unbalanced training trajectories are
separate assertions.
-/

namespace KempfNess.LocalQuotientStep

open Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def projectionExtension {n m p : ℕ} (v : MinimalLocus n m p)
    (x : Ambient n m p) : TransferQuotient n m p :=
  transferQuotientMk ((chartAt (Ambient n m p) v).symm x)

theorem projectionExtension_base {n m p : ℕ} (v : MinimalLocus n m p) :
    projectionExtension v v.val = transferQuotientMk v := by
  unfold projectionExtension
  rw [← minimal_chartAt_apply v v, (chartAt (Ambient n m p) v).left_inv
    (mem_chart_source (Ambient n m p) v)]

theorem projectionExtension_contMDiffAt {n m p : ℕ} (v : MinimalLocus n m p) :
    ContMDiffAt (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, TransferModel n m p)) ⊤
      (projectionExtension v) v.val := by
  have h := (contMDiffAt_iff_source_of_mem_source
    (I := 𝓘(ℝ, Ambient n m p)) (I' := 𝓘(ℝ, TransferModel n m p))
    (f := transferQuotientMk) (mem_chart_source (Ambient n m p) v)).mp
      ((transferQuotientMk_real_contMDiff n m p) v)
  simpa only [mfld_simps, minimal_chartAt_apply, contMDiffWithinAt_univ,
    Function.comp_def, projectionExtension] using h

theorem projectionExtension_agrees {n m p : ℕ} (v : MinimalLocus n m p) :
    (fun w : MinimalLocus n m p => projectionExtension v w.val) =ᶠ[𝓝 v]
      transferQuotientMk := by
  have he := (minimal_chartAt_symm_eventuallyEq v).comp_tendsto
    (continuous_subtype_val.continuousAt (x := v))
  filter_upwards [he] with w hw
  change (((chartAt (Ambient n m p) v).symm w.val).val) = w.val at hw
  exact congrArg transferQuotientMk (Subtype.ext hw)

theorem projectionExtension_mfderiv {n m p : ℕ} (v : MinimalLocus n m p) :
    mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, TransferModel n m p))
      (projectionExtension v) v.val = (quotientDerivative v).restrictScalars ℝ := by
  have hd := mfderiv_comp v
    ((projectionExtension_contMDiffAt v).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Ambient n m p)) (n := ⊤)
      (U := minimalOpenSet n m p)).mdifferentiableAt (by simp))
  have hi : mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, Ambient n m p))
      (Subtype.val : MinimalLocus n m p → Ambient n m p) v =
      ContinuousLinearMap.id ℝ (Ambient n m p) :=
    openInclusion_mfderiv (𝕜 := ℝ) (E := Ambient n m p) (M := Ambient n m p)
      (minimalOpenSet n m p) v
  rw [hi] at hd
  have he := (projectionExtension_agrees v).mfderiv_eq
    (I := 𝓘(ℝ, Ambient n m p)) (I' := 𝓘(ℝ, TransferModel n m p))
  rw [transferQuotientMk_real_mfderiv] at he
  apply ContinuousLinearMap.ext
  intro x
  have hdx := congrArg (fun L : Ambient n m p →L[ℝ] TransferModel n m p => L x) hd
  have hex := congrArg (fun L : Ambient n m p →L[ℝ] TransferModel n m p => L x) he
  exact hdx.symm.trans hex

noncomputable def affineLift {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TransferModel n m p) : Ambient n m p :=
  v.val + quotientHorizontalLiftCLM v ξ

theorem affineLift_zero {n m p : ℕ} (v : MinimalLocus n m p) : affineLift v 0 = v.val := by
  simp [affineLift]

theorem affineLift_contDiff {n m p : ℕ} (v : MinimalLocus n m p) :
    ContDiff ℝ ⊤ (affineLift v) :=
  contDiff_const.add ((quotientHorizontalLiftCLM v).restrictScalars ℝ).contDiff

theorem affineLift_fderiv {n m p : ℕ} (v : MinimalLocus n m p) :
    fderiv ℝ (affineLift v) 0 = (quotientHorizontalLiftCLM v).restrictScalars ℝ := by
  exact (((quotientHorizontalLiftCLM v).restrictScalars ℝ).hasFDerivAt.const_add v.val).fderiv

noncomputable def retraction {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TransferModel n m p) : TransferQuotient n m p := projectionExtension v (affineLift v ξ)

theorem retraction_zero {n m p : ℕ} (v : MinimalLocus n m p) :
    retraction v 0 = transferQuotientMk v := by
  rw [retraction, affineLift_zero, projectionExtension_base]

theorem retraction_contMDiffAt {n m p : ℕ} (v : MinimalLocus n m p) :
    ContMDiffAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n m p)) ⊤
      (retraction v) 0 := by
  have h := projectionExtension_contMDiffAt v
  rw [← affineLift_zero v] at h
  exact h.comp 0 (affineLift_contDiff v).contMDiff.contMDiffAt

theorem retraction_mfderiv_zero {n m p : ℕ} (v : MinimalLocus n m p) :
    mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n m p))
      (retraction v) 0 = ContinuousLinearMap.id ℝ (TransferModel n m p) := by
  have h := (projectionExtension_contMDiffAt v).mdifferentiableAt (by simp)
  rw [← affineLift_zero v] at h
  have hd := mfderiv_comp 0 h
    ((affineLift_contDiff v).contMDiff.mdifferentiableAt (by simp))
  change mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n m p))
    (retraction v) 0 = _ at hd
  rw [affineLift_zero, projectionExtension_mfderiv, mfderiv_eq_fderiv, affineLift_fderiv] at hd
  rw [hd]
  apply ContinuousLinearMap.ext
  intro ξ
  exact (quotientHorizontalLift_spec v ξ).1

def domain {n m p : ℕ} (v : MinimalLocus n m p) : Set (TransferModel n m p) :=
  affineLift v ⁻¹' (chartAt (Ambient n m p) v).target

theorem domain_open {n m p : ℕ} (v : MinimalLocus n m p) : IsOpen (domain v) :=
  (chartAt (Ambient n m p) v).open_target.preimage (affineLift_contDiff v).continuous

theorem projectionExtension_contMDiffOn {n m p : ℕ} (v : MinimalLocus n m p) :
    ContMDiffOn (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, TransferModel n m p)) ⊤
      (projectionExtension v) (chartAt (Ambient n m p) v).target :=
  (transferQuotientMk_real_contMDiff n m p).comp_contMDiffOn
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Ambient n m p)) (x := v))

theorem retraction_contMDiffOn {n m p : ℕ} (v : MinimalLocus n m p) :
    ContMDiffOn (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n m p)) ⊤
      (retraction v) (domain v) :=
  (projectionExtension_contMDiffOn v).comp
    (affineLift_contDiff v).contMDiff.contMDiffOn (fun _ h => h)

theorem zero_mem_domain {n m p : ℕ} (v : MinimalLocus n m p) : 0 ∈ domain v := by
  change affineLift v 0 ∈ (chartAt (Ambient n m p) v).target
  rw [affineLift_zero, ← minimal_chartAt_apply v v]
  exact (chartAt (Ambient n m p) v).map_source (mem_chart_source (Ambient n m p) v)

theorem retraction_agrees {n m p : ℕ} (v w : MinimalLocus n m p)
    (ξ : TransferModel n m p) (hξ : ξ ∈ domain v) (hw : w.val = affineLift v ξ) :
    retraction v ξ = transferQuotientMk w := by
  apply congrArg transferQuotientMk
  apply Subtype.ext
  rw [hw]
  exact (chartAt (Ambient n m p) v).right_inv hξ

theorem affineLift_minimal {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TransferModel n m p) (hξ : ξ ∈ domain v) :
    ((coordinateEquiv n m p).symm (affineLift v ξ)).Minimal := by
  have he : ((chartAt (Ambient n m p) v).symm (affineLift v ξ)).val = affineLift v ξ :=
    (chartAt (Ambient n m p) v).right_inv hξ
  rw [← he]
  exact ((chartAt (Ambient n m p) v).symm (affineLift v ξ)).property

theorem gradient_affineLift {n m p : ℕ}
    (L : Ambient n m p → ℝ) (E : TransferQuotient n m p → ℝ) (v : BalancedLocus n m p)
    (hpull : ∀ w : MinimalLocus n m p, E (transferQuotientMk w) = L w.val)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v))
    (G : KempfNess.Realization n m p) (hG : IsFrobeniusGradient L (balancedRealization v) G)
    (η : ℝ) :
    affineLift (balancedToMinimal v) ((-η) • quotientGradient E (balancedProjection v)) =
      (eulerStep (balancedRealization v) G η).coordinates := by
  have hg := ambientGradient_eq_minimalLossGradient L E (balancedToMinimal v) hpull hE G hG
  have hl : quotientHorizontalLiftCLM (balancedToMinimal v)
      (quotientGradient E (balancedProjection v)) = G.coordinates := by
    rw [quotientHorizontalLiftCLM_apply, quotientGradient_horizontalLift E v hE, ← hg]
  rw [eulerStep_coordinates]
  change v.val + ((quotientHorizontalLiftCLM (balancedToMinimal v)).restrictScalars ℝ)
    ((-η) • quotientGradient E (balancedProjection v)) = v.val - η • G.coordinates
  rw [map_smul]
  change v.val + (-η) • quotientHorizontalLiftCLM (balancedToMinimal v)
    (quotientGradient E (balancedProjection v)) = _
  rw [hl, neg_smul, ← sub_eq_add_neg]

theorem gradient_step_retraction {n m p : ℕ}
    (L : Ambient n m p → ℝ) (E : TransferQuotient n m p → ℝ) (v : BalancedLocus n m p)
    (hpull : ∀ w : MinimalLocus n m p, E (transferQuotientMk w) = L w.val)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v))
    (G : KempfNess.Realization n m p) (hG : IsFrobeniusGradient L (balancedRealization v) G)
    (η : ℝ) (hη : (-η) • quotientGradient E (balancedProjection v) ∈ domain (balancedToMinimal v)) :
    ∃ w : MinimalLocus n m p,
      w.val = (eulerStep (balancedRealization v) G η).coordinates ∧
      retraction (balancedToMinimal v) ((-η) • quotientGradient E (balancedProjection v)) =
        transferQuotientMk w := by
  let w : MinimalLocus n m p :=
    ⟨affineLift (balancedToMinimal v) ((-η) • quotientGradient E (balancedProjection v)),
      affineLift_minimal (balancedToMinimal v) _ hη⟩
  exact ⟨w, gradient_affineLift L E v hpull hE G hG η,
    retraction_agrees (balancedToMinimal v) w _ hη rfl⟩

theorem eventually_gradient_domain {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TransferModel n m p) : ∀ᶠ η : ℝ in 𝓝 0, (-η) • ξ ∈ domain v := by
  have hc : ContinuousAt (fun η : ℝ => (-η) • ξ) 0 := by fun_prop
  have ht : Filter.Tendsto (fun η : ℝ => (-η) • ξ) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero, zero_smul] using hc.tendsto
  exact ht ((domain_open v).mem_nhds (zero_mem_domain v))

end KempfNess.LocalQuotientStep
