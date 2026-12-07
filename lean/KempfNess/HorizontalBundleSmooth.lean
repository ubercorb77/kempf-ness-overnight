import KempfNess.HorizontalBundleTopology

/-! The actual horizontal kernels form a smooth real vector bundle. -/

namespace KempfNess.Realization

open Bundle Topology
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem horizontalBundleTrivialization_linear {n m p : ℕ} (v₀ : BalancedLocus n m p) :
    (horizontalBundleTrivialization v₀).IsLinear ℝ where
  linear v _ := (horizontalBundleCoordinate v₀ v).toLinearMap.isLinear

attribute [instance] horizontalBundleTrivialization_linear

theorem horizontalBundle_coordChange {n m p : ℕ} (v₀ v₁ v : BalancedLocus n m p)
    (hv : v ∈ horizontalBundleFrameDomain v₀ ∩ horizontalBundleFrameDomain v₁) :
    ((horizontalBundleTrivialization v₀).coordChangeL ℝ (horizontalBundleTrivialization v₁) v :
      TransferModel n m p →L[ℝ] TransferModel n m p) =
        (horizontalBundleReferenceCoordinate v₁).comp (horizontalBundleFrameInverse v₀ v) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (horizontalBundleTrivialization v₀).coordChangeL_apply'
    (horizontalBundleTrivialization v₁) hv x

theorem horizontalBundle_coordChange_contMDiffOn {n m p : ℕ} (v₀ v₁ : BalancedLocus n m p) :
    ContMDiffOn (𝓘(ℝ, BalancedModel n m p))
      (𝓘(ℝ, TransferModel n m p →L[ℝ] TransferModel n m p)) ⊤
      (fun v => ((horizontalBundleTrivialization v₀).coordChangeL ℝ
        (horizontalBundleTrivialization v₁) v :
          TransferModel n m p →L[ℝ] TransferModel n m p))
      (horizontalBundleFrameDomain v₀ ∩ horizontalBundleFrameDomain v₁) := by
  have h : ContMDiffOn (𝓘(ℝ, BalancedModel n m p))
      (𝓘(ℝ, TransferModel n m p →L[ℝ] TransferModel n m p)) ⊤
      (fun v => (horizontalBundleReferenceCoordinate v₁).comp (horizontalBundleFrameInverse v₀ v))
      (horizontalBundleFrameDomain v₀ ∩ horizontalBundleFrameDomain v₁) := by
    intro v hv
    exact (contMDiffAt_const.clm_comp
      (horizontalBundleFrameInverse_contMDiffAt v₀ v hv.1)).contMDiffWithinAt
  exact h.congr (fun v hv => horizontalBundle_coordChange v₀ v₁ v hv)

theorem horizontalVectorBundle (n m p : ℕ) :
    VectorBundle ℝ (TransferModel n m p) (@HorizontalFiber n m p) where
  trivialization_linear' := by
    rintro _ ⟨v, rfl⟩
    exact horizontalBundleTrivialization_linear v
  continuousOn_coordChange' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact (horizontalBundle_coordChange_contMDiffOn v w).continuousOn

attribute [instance] horizontalVectorBundle

theorem horizontalContMDiffVectorBundle (n m p : ℕ) :
    ContMDiffVectorBundle ⊤ (TransferModel n m p) (@HorizontalFiber n m p)
      (𝓘(ℝ, BalancedModel n m p)) where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact horizontalBundle_coordChange_contMDiffOn v w

attribute [instance] horizontalContMDiffVectorBundle

theorem horizontalBundleCoordinates_contMDiff (n m p : ℕ) :
    ContMDiff ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      (𝓘(ℝ, Ambient n m p)) ⊤ (fun z : HorizontalTotalSpace n m p => z.2.val) := by
  intro z
  have hchart := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id (I := (𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      (x := z) (n := ⊤))).2
  have hp := Bundle.contMDiffAt_proj (IB := 𝓘(ℝ, BalancedModel n m p)) (n := ⊤)
    (F := TransferModel n m p) (@HorizontalFiber n m p) (p := z)
  have h := ((horizontalBundleFrameInverse_contMDiffAt z.proj z.proj
    (horizontalBundleFrameDomain_self z.proj)).comp z hp).clm_apply hchart
  apply h.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.preimage_mem_nhds
    ((horizontalBundleFrameDomain_open z.proj).mem_nhds
      (horizontalBundleFrameDomain_self z.proj))] with w hw
  exact (congrArg Subtype.val
    (horizontalBundleInverse_coordinate z.proj w.proj hw w.2)).symm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

theorem horizontalBundle_contMDiffAt_iff {n m p : ℕ}
    {f : M → HorizontalTotalSpace n m p} {x : M} :
    ContMDiffAt I ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p))) ⊤ f x ↔
      ContMDiffAt I (𝓘(ℝ, BalancedModel n m p)) ⊤ (fun y => (f y).proj) x ∧
      ContMDiffAt I (𝓘(ℝ, Ambient n m p)) ⊤ (fun y => (f y).2.val) x := by
  constructor
  · intro hf
    exact ⟨(Bundle.contMDiffAt_totalSpace.mp hf).1,
      (horizontalBundleCoordinates_contMDiff n m p).contMDiffAt.comp x hf⟩
  · rintro ⟨hp, hc⟩
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hp, ?_⟩
    exact (horizontalBundleReferenceCoordinate (f x).proj).contDiff.contMDiff.contMDiffAt.comp x hc

end KempfNess.Realization
