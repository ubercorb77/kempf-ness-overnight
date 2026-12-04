import KempfNess.QuotientObservables
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentiation on inherited open manifolds

The inherited open-subset charts have the same forward coordinate maps.
Their inclusions have identity manifold derivative. Smoothness into an open
subset is equivalent to smoothness of the inclusion into the ambient manifold.
-/

namespace KempfNess

open scoped Topology Manifold

theorem open_chartAt_apply {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [ChartedSpace E M] (U : TopologicalSpace.Opens M) (x y : U) :
    chartAt E x y = chartAt E x.val y.val := rfl

theorem contMDiff_intoOpen_iff {𝕜 E F H M N : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 F H)
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace H N]
    (U : TopologicalSpace.Opens M) {r : WithTop ℕ∞} (f : N → U) :
    ContMDiff I (𝓘(𝕜, E)) r f ↔
      ContMDiff I (𝓘(𝕜, E)) r (fun x => (f x).val) := by
  constructor
  · intro hf
    exact contMDiff_subtype_val.comp hf
  · intro hf x
    apply contMDiffAt_iff_target.mpr
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt, ?_⟩
    have h := (contMDiffAt_iff_target.mp (hf x)).2
    simpa only [mfld_simps, Function.comp_def, open_chartAt_apply] using h

theorem openInclusion_mfderiv {𝕜 E M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M]
    (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv (𝓘(𝕜, E)) (𝓘(𝕜, E)) (Subtype.val : U → M) x =
      ContinuousLinearMap.id 𝕜 E := by
  have hd := (contMDiff_subtype_val (I := 𝓘(𝕜, E)) (n := ⊤) (U := U)).mdifferentiableAt
    (x := x) (by simp)
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, open_chartAt_apply, fderivWithin_univ]
  have hi := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) U (x := x)
  have he : (fun y => chartAt E x.val (((chartAt E x).symm y).val)) =ᶠ[
      𝓝 (chartAt E x.val x.val)] id := by
    filter_upwards [hi, (chartAt E x.val).open_target.mem_nhds
      ((chartAt E x.val).map_source (mem_chart_source E x.val))] with y hy ht
    simp only [Function.comp_apply] at hy
    rw [← hy]
    exact (chartAt E x.val).right_inv ht
  exact he.fderiv_eq.trans fderiv_id

namespace Realization

open scoped Matrix.Norms.Elementwise

theorem minimal_chartAt_apply {n m p : ℕ} (v w : MinimalLocus n m p) :
    chartAt (Ambient n m p) v w = w.val := rfl

theorem minimal_chartAt_symm_eventuallyEq {n m p : ℕ} (v : MinimalLocus n m p) :
    (fun x => ((chartAt (Ambient n m p) v).symm x).val) =ᶠ[𝓝 v.val] id := by
  simpa only [mfld_simps] using
    (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
      (H := Ambient n m p) (minimalOpenSet n m p) (x := v)).symm

theorem minimalLocus_inclusion_mfderiv {n m p : ℕ} (v : MinimalLocus n m p) :
    mfderiv (𝓘(ℂ, Ambient n m p)) (𝓘(ℂ, Ambient n m p))
      (Subtype.val : MinimalLocus n m p → Ambient n m p) v =
      ContinuousLinearMap.id ℂ (Ambient n m p) :=
  openInclusion_mfderiv (minimalOpenSet n m p) v

theorem contMDiff_minimal_iff {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    (I : ModelWithCorners ℂ E H) [TopologicalSpace M] [ChartedSpace H M]
    {n m p : ℕ} {r : WithTop ℕ∞} (f : M → MinimalLocus n m p) :
    ContMDiff I (𝓘(ℂ, Ambient n m p)) r f ↔
      ContMDiff I (𝓘(ℂ, Ambient n m p)) r (fun x => (f x).val) :=
  contMDiff_intoOpen_iff I (minimalOpenSet n m p) f

end Realization
end KempfNess
