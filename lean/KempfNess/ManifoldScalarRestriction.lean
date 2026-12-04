import KempfNess.OpenManifoldCalculus
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# The real differential of a complex smooth manifold map

For manifolds without boundary with the same preferred charts, restriction
from complex to real scalars preserves smoothness. The actual manifold
derivative restricts scalars as well; no new tangent identification is chosen.
-/

namespace KempfNess

open scoped Topology Manifold

theorem contMDiffAt_complex_to_real {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {r : WithTop ℕ∞} {f : M → N} {x : M}
    (hf : ContMDiffAt (𝓘(ℂ, E)) (𝓘(ℂ, F)) r f x) :
    ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) r f x := by
  apply contMDiffAt_iff.mpr
  refine ⟨hf.continuousAt, ?_⟩
  have h := (contMDiffAt_iff.mp hf).2
  simp only [mfld_simps] at h ⊢
  exact h.restrict_scalars ℝ

theorem contMDiff_complex_to_real {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {r : WithTop ℕ∞} {f : M → N}
    (hf : ContMDiff (𝓘(ℂ, E)) (𝓘(ℂ, F)) r f) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) r f :=
  fun x => contMDiffAt_complex_to_real (hf x)

theorem mfderiv_complex_to_real {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M}
    (hf : ContMDiffAt (𝓘(ℂ, E)) (𝓘(ℂ, F)) ⊤ f x) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f x =
      ContinuousLinearMap.restrictScalars (M₁ := E) (M₂ := F) ℝ
        (mfderiv (𝓘(ℂ, E)) (𝓘(ℂ, F)) f x) := by
  have hd := hf.mdifferentiableAt (by simp)
  have hr := (contMDiffAt_complex_to_real hf).mdifferentiableAt (by simp)
  rw [hd.mfderiv, hr.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  have hc := (contMDiffAt_iff.mp hf).2
  simp only [mfld_simps] at hc
  exact ((contDiffWithinAt_univ.mp hc).differentiableAt (by simp)).fderiv_restrictScalars ℝ

end KempfNess
