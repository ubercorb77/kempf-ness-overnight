import KempfNess.BalancedQuotientTangents
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Local smooth sections of a surjective manifold differential

A continuous linear right inverse reduces the submersion problem to the
inverse function theorem. Applying this in the original manifold charts
gives an actual local section through the prescribed point. All derivatives
and neighborhood identities are proved, rather than assumed as section data.
-/

namespace KempfNess

open scoped Topology Manifold

theorem exists_contDiffAt_local_rightInverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {a : E} {A : E →L[ℝ] F}
    (hf : ContDiffAt ℝ ⊤ f a) (hd : HasFDerivAt f A a) (hs : Function.Surjective A) :
    ∃ g : F → E, g (f a) = a ∧ ContDiffAt ℝ ⊤ g (f a) ∧
      ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  obtain ⟨R, hR⟩ := A.exists_right_inverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let i : F → E := fun y => a + R (y - f a)
  have hi : ContDiff ℝ ⊤ i := by dsimp [i]; fun_prop
  have hia : i (f a) = a := by simp [i]
  have hid : HasFDerivAt i R (f a) := by
    simpa only [ContinuousLinearMap.comp_id] using
      ((R.hasFDerivAt.comp (f a) ((hasFDerivAt_id (f a)).sub_const (f a))).const_add a)
  let u : F → F := f ∘ i
  have hu : ContDiffAt ℝ ⊤ u (f a) := by
    have hf' : ContDiffAt ℝ ⊤ f (i (f a)) := by rwa [hia]
    exact hf'.comp (f a) hi.contDiffAt
  have hud : HasFDerivAt u (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) (f a) := by
    have hd' : HasFDerivAt f A (i (f a)) := by rwa [hia]
    simpa only [hR] using hd'.comp (f a) hid
  have hua : u (f a) = f a := congrArg f hia
  let e := hu.toPartialHomeomorph u hud (by simp)
  have he : ContDiffAt ℝ ⊤ e.symm (f a) := by
    simpa only [hua] using hu.to_localInverse hud (by simp)
  have hea : e.symm (f a) = f a := by
    simpa only [hua] using hu.localInverse_apply_image hud (by simp)
  refine ⟨i ∘ e.symm, ?_, hi.contDiffAt.comp (f a) he, ?_⟩
  · change i (e.symm (f a)) = a
    rw [hea, hia]
  · have h := e.eventually_right_inverse' (hu.mem_toPartialHomeomorph_source hud (by simp))
    change ∀ᶠ y in 𝓝 (u (f a)), u (e.symm y) = y at h
    rw [hua] at h
    exact h

theorem exists_contMDiffAt_local_section {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ⊤ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold (𝓘(ℝ, F)) ⊤ N]
    {f : M → N} {a : M} (hf : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) ⊤ f a)
    (hs : Function.Surjective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a)) :
    ∃ s : N → M, s (f a) = a ∧ ContMDiffAt (𝓘(ℝ, F)) (𝓘(ℝ, E)) ⊤ s (f a) ∧
      ∀ᶠ y in 𝓝 (f a), f (s y) = y := by
  let c := chartAt E a
  let d := chartAt F (f a)
  let u : E → F := fun x => d (f (c.symm x))
  have hu : ContDiffAt ℝ ⊤ u (c a) := by
    have h := (contMDiffAt_iff.mp hf).2
    simpa only [mfld_simps, contDiffWithinAt_univ] using h
  have hd : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a = fderiv ℝ u (c a) := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    rfl
  have hus : Function.Surjective (fderiv ℝ u (c a)) := hd ▸ hs
  obtain ⟨g, hga, hg, hgu⟩ := exists_contDiffAt_local_rightInverse hu
    (hu.differentiableAt (by simp)).hasFDerivAt hus
  have hua : u (c a) = d (f a) := congrArg (fun x => d (f x)) (c.left_inv (mem_chart_source E a))
  rw [hua] at hga hg hgu
  let s : N → M := fun y => c.symm (g (d y))
  have hsa : s (f a) = a := by
    change c.symm (g (d (f a))) = a
    rw [hga]
    exact c.left_inv (mem_chart_source E a)
  have hds : ContMDiffAt (𝓘(ℝ, F)) (𝓘(ℝ, F)) ⊤ d (f a) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, F)) (n := ⊤)).contMDiffAt
      (d.open_source.mem_nhds (mem_chart_source F (f a)))
  have hci : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ⊤ c.symm (g (d (f a))) := by
    rw [hga]
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ⊤)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source (mem_chart_source E a)))
  have hss : ContMDiffAt (𝓘(ℝ, F)) (𝓘(ℝ, E)) ⊤ s (f a) :=
    hci.comp (f a) (hg.contMDiffAt.comp (f a) hds)
  refine ⟨s, hsa, hss, ?_⟩
  have hfs : ContinuousAt (fun y => f (s y)) (f a) := by
    have hf' : ContinuousAt f (s (f a)) := by rw [hsa]; exact hf.continuousAt
    exact hf'.comp hss.continuousAt
  have hfsa : f (s (f a)) = f a := congrArg f hsa
  have hm : ∀ᶠ y in 𝓝 (f a), f (s y) ∈ d.source := by
    apply hfs.eventually
    change d.source ∈ 𝓝 (f (s (f a)))
    rw [hfsa]
    exact d.open_source.mem_nhds (mem_chart_source F (f a))
  filter_upwards [hds.continuousAt.eventually hgu, hm,
    d.open_source.mem_nhds (mem_chart_source F (f a))] with y hy hfy hdy
  calc
    f (s y) = d.symm (d (f (s y))) := (d.left_inv hfy).symm
    _ = d.symm (d y) := congrArg d.symm hy
    _ = y := d.left_inv hdy

theorem exists_smooth_open_local_section {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ⊤ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold (𝓘(ℝ, F)) ⊤ N]
    {f : M → N} {a : M} (hf : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) ⊤ f a)
    (hs : Function.Surjective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a)) :
    ∃ (U : TopologicalSpace.Opens N) (s : N → M),
      f a ∈ U ∧ s (f a) = a ∧ ContMDiffOn (𝓘(ℝ, F)) (𝓘(ℝ, E)) ⊤ s U ∧
        ∀ y ∈ U, f (s y) = y := by
  obtain ⟨s, hsa, hsmooth, hright⟩ := exists_contMDiffAt_local_section hf hs
  obtain ⟨V, hV, hv⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hsmooth
  obtain ⟨U, hU, ho, ha⟩ := mem_nhds_iff.mp (Filter.inter_mem hV hright)
  exact ⟨⟨U, ho⟩, s, ha, hsa, hv.mono (fun y hy => (hU hy).1),
    fun y hy => (hU hy).2⟩

end KempfNess
