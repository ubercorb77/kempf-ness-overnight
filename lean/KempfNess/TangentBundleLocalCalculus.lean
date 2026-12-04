import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Local smooth tangent maps and finite-dimensional operator fields

These lemmas retain the manifold tangent-bundle topology. The tangent-map
argument uses a neighborhood on which the map is analytic, and comparison
with the derivative within that open neighborhood.
-/

namespace KempfNess

open scoped Topology Manifold

theorem contMDiffAt_tangentMap_of_analytic {𝕜 E F H H' M N : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ⊤ N]
    {f : M → N} (z : TangentBundle I M) (hf : ContMDiffAt I J ⊤ f z.proj) :
    ContMDiffAt I.tangent J.tangent ⊤ (tangentMap I J f) z := by
  obtain ⟨s, hs, hfs⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hf
  obtain ⟨u, hus, hu, hzu⟩ := mem_nhds_iff.mp hs
  have hp : (fun w : TangentBundle I M => w.proj) ⁻¹' u ∈ 𝓝 z :=
    (Bundle.contMDiff_proj (IB := I) (n := ⊤)
      (TangentSpace I (M := M))).continuous.continuousAt.preimage_mem_nhds
      (hu.mem_nhds hzu)
  have h := ((hfs.mono hus).contMDiffOn_tangentMapWithin (m := ⊤) (by simp)
    hu.uniqueMDiffOn).contMDiffAt hp
  apply h.congr_of_eventuallyEq
  filter_upwards [hp] with w hw
  simp only [tangentMap, tangentMapWithin, mfderivWithin_of_mem_nhds (hu.mem_nhds hw)]

theorem contMDiffAt_clm_of_apply {𝕜 E F G H M : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 F]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    [TopologicalSpace M] [ChartedSpace H M]
    {r : WithTop ℕ∞} {f : M → F →L[𝕜] G} {x : M}
    (h : ∀ y, ContMDiffAt I (𝓘(𝕜, G)) r (fun z => f z y) x) :
    ContMDiffAt I (𝓘(𝕜, F →L[𝕜] G)) r f x := by
  let d := Module.finrank 𝕜 F
  have hd : d = Module.finrank 𝕜 (Fin d → 𝕜) := (Module.finrank_fin_fun 𝕜).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[𝕜] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.mpr (fun i => h _))

end KempfNess
