import KempfNess.TangentBundleLocalCalculus
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# A tangent-bundle criterion for a smooth bilinear form

In finite dimension, testing the form on local smooth vector fields proves
smoothness of the corresponding section of the bundle of bilinear maps.
The proof uses the actual tangent trivializations and their inverse frames.
-/

namespace KempfNess

open Bundle ContinuousLinearMap
open scoped Topology Manifold

/- Explicitly select mathlib's existing nested Hom-bundle topology. For
concrete function-space models, unconstrained nested instance search need
not find this instance even though both Hom-bundle constructions exist. -/
noncomputable def tangentBilinearBundle_topologicalSpace {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ⊤ M] :
    TopologicalSpace (TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace (𝓘(ℝ, E)) x →L[ℝ] TangentSpace (𝓘(ℝ, E)) x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace (𝓘(ℝ, E)) (M := M)) (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace (𝓘(ℝ, E)) x →L[ℝ] ℝ)

attribute [instance] tangentBilinearBundle_topologicalSpace

theorem contMDiffAt_tangent_frame {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ⊤ M]
    (x₀ : M) (ξ : E) :
    ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ⊤
      (fun x => TotalSpace.mk' E x
        ((trivializationAt E (TangentSpace (𝓘(ℝ, E)) (M := M)) x₀).symm x ξ)) x₀ := by
  let e := trivializationAt E (TangentSpace (𝓘(ℝ, E)) (M := M)) x₀
  have he : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
  apply (contMDiffAt_section_of_mem_baseSet (IB := 𝓘(ℝ, E)) (e := e) he).mpr
  apply (contMDiffAt_const (c := ξ)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  change (e ⟨x, e.symm x ξ⟩).2 = ξ
  exact congrArg Prod.snd (e.apply_mk_symm hx ξ)

theorem contMDiffAt_bilinearField_of_vectorFields {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ⊤ M]
    (g : (x : M) → TangentSpace (𝓘(ℝ, E)) x →L[ℝ] TangentSpace (𝓘(ℝ, E)) x →L[ℝ] ℝ)
    (x₀ : M)
    (h : ∀ (v w : (x : M) → TangentSpace (𝓘(ℝ, E)) x),
      ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ⊤ (fun x => TotalSpace.mk' E x (v x)) x₀ →
      ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ⊤ (fun x => TotalSpace.mk' E x (w x)) x₀ →
      ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ)) ⊤ (fun x => g x (v x) (w x)) x₀) :
    ContMDiffAt (𝓘(ℝ, E)) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))) ⊤
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) x₀ := by
  rw [Bundle.contMDiffAt_section]
  simp only [hom_trivializationAt_apply]
  apply contMDiffAt_clm_of_apply (𝓘(ℝ, E))
  intro ξ
  apply contMDiffAt_clm_of_apply (𝓘(ℝ, E))
  intro η
  let e := trivializationAt E (TangentSpace (𝓘(ℝ, E)) (M := M)) x₀
  have he : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
  have hs := h (fun x => e.symm x ξ) (fun x => e.symm x η)
    (contMDiffAt_tangent_frame x₀ ξ) (contMDiffAt_tangent_frame x₀ η)
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  rw [inCoordinates_apply_eq₂ hx hx (by trivial)]
  simp [e]

end KempfNess
