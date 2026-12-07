import KempfNess.HorizontalBundleSmooth

/-! The horizontal bundle embeds smoothly into the actual balanced tangent bundle. -/

namespace KempfNess.Realization

open Bundle Topology
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem balancedTangent_trivialization_apply {n m p : ℕ}
    (v₀ v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (trivializationAt (BalancedModel n m p)
      (TangentSpace (𝓘(ℝ, BalancedModel n m p)) (M := BalancedLocus n m p)) v₀
        (TotalSpace.mk v ξ)).2 =
      fderiv ℝ (fun x => (balancedAmbientChart v₀ x).2) v.val
        (balancedInclusionDerivative v ξ) := by
  let g : Ambient n m p → BalancedModel n m p := fun x => (balancedAmbientChart v₀ x).2
  have hg : HasFDerivAt g (fderiv ℝ g v.val) ((balancedChart v).symm 0).val := by
    rw [balancedChart_symm_zero]
    exact ((balancedAmbientChart_spec v₀).2.2.2.2.1.snd.differentiable (by simp) v.val).hasFDerivAt
  have hd := hg.comp 0 (balancedChart_inv_hasFDerivAt v)
  have he := congrArg (fun L : BalancedModel n m p →L[ℝ] BalancedModel n m p => L ξ) hd.fderiv
  simpa only [TangentBundle.trivializationAt_apply, mfld_simps, balanced_chartAt,
    balancedChart_self, fderivWithin_univ, ContinuousLinearMap.comp_apply,
    Function.comp_def, balancedChart_apply, g] using he

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

theorem balancedTangent_contMDiffAt_iff {n m p : ℕ}
    {f : M → TangentBundle (𝓘(ℝ, BalancedModel n m p)) (BalancedLocus n m p)} {x : M} :
    ContMDiffAt I (𝓘(ℝ, BalancedModel n m p)).tangent ⊤ f x ↔
      ContMDiffAt I (𝓘(ℝ, BalancedModel n m p)) ⊤ (fun y => (f y).proj) x ∧
      ContMDiffAt I (𝓘(ℝ, Ambient n m p)) ⊤
        (fun y => balancedInclusionDerivative (f y).proj (f y).2) x := by
  constructor
  · intro hf
    exact ⟨(Bundle.contMDiffAt_totalSpace.mp hf).1,
      (balancedTangentCoordinates_contMDiff n m p).contMDiffAt.comp x hf⟩
  · rintro ⟨hp, hc⟩
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hp, ?_⟩
    have hb := (balanced_inclusion_contMDiff n m p).contMDiffAt.comp x hp
    have hfd := ((balancedAmbientChart_spec (f x).proj).2.2.2.2.1.snd.fderiv_right
      (m := ⊤) (by simp)).contMDiff.contMDiffAt.comp x hb
    apply (hfd.clm_apply hc).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y =>
      balancedTangent_trivialization_apply (f x).proj (f y).proj (f y).2

theorem horizontalFiber_momentKernel {n m p : ℕ} (v : BalancedLocus n m p)
    (x : HorizontalFiber v) : x.val ∈ LinearMap.ker (balancedRealization v).momentDerivative := by
  apply (momentDerivative_zero_iff (balancedRealization v)
    ((coordinateEquiv n m p).symm x.val)).mpr
  have hx : (balancedRealization v).orbitAdjoint ((coordinateEquiv n m p).symm x.val) = 0 :=
    x.property
  simp only [momentVariation, hx, Matrix.conjTranspose_zero, zero_add]

noncomputable def horizontalMomentKernelMap {n m p : ℕ} (v : BalancedLocus n m p) :
    HorizontalFiber v →L[ℝ] LinearMap.ker (balancedRealization v).momentDerivative where
  toFun x := ⟨x.val, horizontalFiber_momentKernel v x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtype_val.subtype_mk _

noncomputable def horizontalToBalancedCLM {n m p : ℕ} (v : BalancedLocus n m p) :
    HorizontalFiber v →L[ℝ] TangentSpace (𝓘(ℝ, BalancedModel n m p)) v :=
  (balancedTangentEquiv v).symm.toContinuousLinearMap.comp (horizontalMomentKernelMap v)

theorem horizontalToBalancedCLM_coordinates {n m p : ℕ} (v : BalancedLocus n m p)
    (x : HorizontalFiber v) :
    balancedInclusionDerivative v (horizontalToBalancedCLM v x) = x.val :=
  congrArg Subtype.val ((balancedTangentEquiv v).apply_symm_apply (horizontalMomentKernelMap v x))

theorem horizontalToBalancedCLM_injective {n m p : ℕ} (v : BalancedLocus n m p) :
    Function.Injective (horizontalToBalancedCLM v) := by
  intro x y h
  apply Subtype.ext
  simpa only [horizontalToBalancedCLM_coordinates] using congrArg (balancedInclusionDerivative v) h

noncomputable def horizontalToBalanced {n m p : ℕ} (z : HorizontalTotalSpace n m p) :
    TangentBundle (𝓘(ℝ, BalancedModel n m p)) (BalancedLocus n m p) :=
  ⟨z.proj, horizontalToBalancedCLM z.proj z.2⟩

theorem horizontalToBalanced_contMDiff (n m p : ℕ) :
    ContMDiff ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      (𝓘(ℝ, BalancedModel n m p)).tangent ⊤ (@horizontalToBalanced n m p) := by
  intro z
  apply (balancedTangent_contMDiffAt_iff _).mpr
  refine ⟨Bundle.contMDiffAt_proj _, ?_⟩
  simpa only [horizontalToBalanced, horizontalToBalancedCLM_coordinates] using
    (horizontalBundleCoordinates_contMDiff n m p).contMDiffAt (x := z)

theorem horizontalToBalanced_range (n m p : ℕ) :
    Set.range (@horizontalToBalanced n m p) =
      {z | (balancedRealization z.proj).orbitAdjoint (balancedTangentVector z.proj z.2) = 0} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    change (balancedRealization w.proj).orbitAdjoint
      ((coordinateEquiv n m p).symm
        (balancedInclusionDerivative w.proj (horizontalToBalancedCLM w.proj w.2))) = 0
    rw [horizontalToBalancedCLM_coordinates]
    exact w.2.property
  · intro hz
    let x : HorizontalFiber z.proj := ⟨balancedInclusionDerivative z.proj z.2, hz⟩
    refine ⟨⟨z.proj, x⟩, ?_⟩
    have hx : horizontalToBalancedCLM z.proj x = z.2 := by
      apply balancedInclusionDerivative_injective z.proj
      exact horizontalToBalancedCLM_coordinates z.proj x
    change TotalSpace.mk z.proj (horizontalToBalancedCLM z.proj x) = z
    rw [hx]

theorem horizontalToBalanced_isEmbedding (n m p : ℕ) :
    IsEmbedding (@horizontalToBalanced n m p) := by
  let g : TangentBundle (𝓘(ℝ, BalancedModel n m p)) (BalancedLocus n m p) →
      BalancedLocus n m p × Ambient n m p :=
    fun z => (z.proj, balancedInclusionDerivative z.proj z.2)
  have hg : Continuous g :=
    (Bundle.contMDiff_proj (IB := 𝓘(ℝ, BalancedModel n m p)) (n := ⊤)
      (TangentSpace (𝓘(ℝ, BalancedModel n m p)) (M := BalancedLocus n m p))).continuous.prodMk
        (balancedTangentCoordinates_contMDiff n m p).continuous
  have he : g ∘ horizontalToBalanced = @horizontalBundleAmbient n m p := by
    funext z
    apply Prod.ext
    · rfl
    · exact horizontalToBalancedCLM_coordinates z.proj z.2
  apply IsEmbedding.of_comp (horizontalToBalanced_contMDiff n m p).continuous hg
  rw [he]
  exact horizontalBundleAmbient_isEmbedding n m p

end KempfNess.Realization
