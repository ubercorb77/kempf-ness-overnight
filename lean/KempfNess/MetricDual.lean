import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Metric duality without replacing a tangent-space norm

A positive real bilinear form on a finite-dimensional space identifies it
with its algebraic dual. Applying this inverse to an actual differential
constructs a gradient. The existing topology and all norm instances are
left intact; positivity proves invertibility rather than assuming it.
-/

namespace KempfNess

def bilinearUnderlying {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (g : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] Module.Dual ℝ E where
  toFun x := (g x).toLinearMap
  map_add' x y := by ext z; simp
  map_smul' a x := by ext z; simp

theorem positiveForm_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < g x x) : Function.Injective (bilinearUnderlying g) := by
  intro x y h
  by_contra hxy
  have hz : g (x - y) (x - y) = 0 := by
    have he := congrArg (fun f : Module.Dual ℝ E => f (x - y)) h
    change g x (x - y) = g y (x - y) at he
    rw [map_sub g, ContinuousLinearMap.sub_apply, he, sub_self]
  exact (ne_of_gt (hpos (x - y) (sub_ne_zero.mpr hxy))) hz

noncomputable def positiveFormDualEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [FiniteDimensional ℝ E] (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < g x x) : E ≃ₗ[ℝ] Module.Dual ℝ E :=
  LinearMap.linearEquivOfInjective (bilinearUnderlying g) (positiveForm_injective g hpos)
    (Subspace.dual_finrank_eq).symm

noncomputable def metricDualVector {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [FiniteDimensional ℝ E] (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < g x x) (ℓ : E →L[ℝ] ℝ) : E :=
  (positiveFormDualEquiv g hpos).symm ℓ.toLinearMap

theorem metricDualVector_spec {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [FiniteDimensional ℝ E] (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < g x x) (ℓ : E →L[ℝ] ℝ) (x : E) :
    g (metricDualVector g hpos ℓ) x = ℓ x :=
  congrArg (fun f : Module.Dual ℝ E => f x)
    ((positiveFormDualEquiv g hpos).apply_symm_apply ℓ.toLinearMap)

theorem metricDualVector_unique {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [FiniteDimensional ℝ E] (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < g x x) (ℓ : E →L[ℝ] ℝ) (y : E)
    (hy : ∀ x, g y x = ℓ x) : y = metricDualVector g hpos ℓ := by
  apply positiveForm_injective g hpos
  ext x
  exact (hy x).trans (metricDualVector_spec g hpos ℓ x).symm

end KempfNess
