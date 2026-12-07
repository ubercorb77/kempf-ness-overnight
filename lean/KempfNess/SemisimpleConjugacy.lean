import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Semisimple complex endomorphisms with equal characteristic polynomial are conjugate. -/

namespace KempfNess

open Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem charpoly_sub_scalar_of_eq (f : Module.End ℂ V) (g : Module.End ℂ W)
    (h : f.charpoly = g.charpoly) (μ : ℂ) :
    (f - algebraMap ℂ (Module.End ℂ V) μ).charpoly =
      (g - algebraMap ℂ (Module.End ℂ W) μ).charpoly := by
  apply Polynomial.funext
  intro z
  have hf : algebraMap ℂ (Module.End ℂ V) z - (f - algebraMap ℂ (Module.End ℂ V) μ) =
      algebraMap ℂ (Module.End ℂ V) (z + μ) - f := by rw [map_add]; abel
  have hg : algebraMap ℂ (Module.End ℂ W) z - (g - algebraMap ℂ (Module.End ℂ W) μ) =
      algebraMap ℂ (Module.End ℂ W) (z + μ) - g := by rw [map_add]; abel
  rw [LinearMap.eval_charpoly, hf, ← LinearMap.eval_charpoly, h,
    LinearMap.eval_charpoly, ← hg, ← LinearMap.eval_charpoly]

theorem semisimple_eigenspace_finrank (f : Module.End ℂ V)
    (hf : f.IsSemisimple) (μ : ℂ) :
    Module.finrank ℂ (f.eigenspace μ) =
      (f - algebraMap ℂ (Module.End ℂ V) μ).charpoly.natTrailingDegree := by
  have hs : (f - algebraMap ℂ (Module.End ℂ V) μ).IsSemisimple :=
    Module.End.isSemisimple_sub_algebraMap_iff.mpr hf
  have he := hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0
  rw [Module.End.eigenspace_zero] at he
  rw [Module.End.eigenspace_def, ← Algebra.algebraMap_eq_smul_one, ← he]
  exact LinearMap.finrank_maxGenEigenspace _

theorem semisimple_eigenspace_finrank_eq_of_charpoly_eq
    (f : Module.End ℂ V) (g : Module.End ℂ W)
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) (h : f.charpoly = g.charpoly) (μ : ℂ) :
    Module.finrank ℂ (f.eigenspace μ) = Module.finrank ℂ (g.eigenspace μ) := by
  rw [semisimple_eigenspace_finrank f hf μ, semisimple_eigenspace_finrank g hg μ,
    charpoly_sub_scalar_of_eq f g h μ]

theorem semisimple_eigenspaces_span (f : Module.End ℂ V) (hf : f.IsSemisimple) :
    ⨆ μ, f.eigenspace μ = ⊤ := by
  simpa only [hf.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using
    f.iSup_maxGenEigenspace_eq_top

theorem semisimple_eigenspaces_internal (f : Module.End ℂ V) (hf : f.IsSemisimple) :
    DirectSum.IsInternal f.eigenspace := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.eigenspaces_iSupIndep (semisimple_eigenspaces_span f hf)

theorem semisimple_equiv_of_charpoly_eq (f : Module.End ℂ V) (g : Module.End ℂ W)
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) (h : f.charpoly = g.charpoly) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ x, e (f x) = g (e x) := by
  classical
  let u : ∀ μ : ℂ, f.eigenspace μ ≃ₗ[ℂ] g.eigenspace μ := fun μ =>
    Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (semisimple_eigenspace_finrank_eq_of_charpoly_eq f g hf hg h μ))
  let F := LinearEquiv.ofBijective (DirectSum.coeLinearMap f.eigenspace)
    (semisimple_eigenspaces_internal f hf)
  let G := LinearEquiv.ofBijective (DirectSum.coeLinearMap g.eigenspace)
    (semisimple_eigenspaces_internal g hg)
  let e : V ≃ₗ[ℂ] W := F.symm ≪≫ₗ DFinsupp.mapRange.linearEquiv u ≪≫ₗ G
  have he : ∀ (μ : ℂ) (x : V) (hx : x ∈ f.eigenspace μ),
      e x = (u μ ⟨x, hx⟩ : W) := by
    intro μ x hx
    have hxF : F.symm x = DirectSum.of (fun μ => f.eigenspace μ) μ ⟨x, hx⟩ := by
      apply F.injective
      simp only [LinearEquiv.apply_symm_apply, F, LinearEquiv.ofBijective_apply,
        DirectSum.coeLinearMap_of]
    simp only [e, LinearEquiv.trans_apply, hxF]
    change G ((DFinsupp.mapRange.linearEquiv u) (DFinsupp.single μ ⟨x, hx⟩)) = _
    rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
    change DirectSum.coeLinearMap g.eigenspace (DFinsupp.single μ (u μ ⟨x, hx⟩)) = _
    exact DirectSum.coeLinearMap_of (A := g.eigenspace) μ (u μ ⟨x, hx⟩)
  refine ⟨e, ?_⟩
  intro x
  have hx : x ∈ ⨆ μ, f.eigenspace μ := by rw [semisimple_eigenspaces_span f hf]; trivial
  refine Submodule.iSup_induction f.eigenspace (motive := fun y => e (f y) = g (e y)) hx ?_ ?_ ?_
  · intro μ y hy
    have hfy := Module.End.mem_eigenspace_iff.mp hy
    have hgy := Module.End.mem_eigenspace_iff.mp (u μ ⟨y, hy⟩).property
    rw [hfy, map_smul, he μ y hy, hgy]
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]

end KempfNess
