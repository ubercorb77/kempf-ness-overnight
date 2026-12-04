import KempfNess.BalancedAtlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The balanced manifold and its smooth ambient inclusion

The chart transitions are restrictions of compositions of the actual ambient
defining charts and their inverses. This proves the manifold structure on the
balanced minimal subset with its inherited topology. Its ambient inclusion
is smooth, and the tangent model has the previously computed real dimension.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem balancedChart_inv_contDiff {n m p : ℕ} (v : BalancedLocus n m p) :
    ContDiffOn ℝ ⊤ (fun y => ((balancedChart v).symm y).val) (balancedChart v).target := by
  have h := (balancedAmbientChart_spec v).2.2.2.2.2.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
    (show Set.MapsTo (fun y : BalancedModel n m p => (0, y))
      (balancedChart v).target (balancedAmbientChart v).target from fun _ hy => hy)
  exact h.congr (fun y hy => balancedChart_symm_coe v y hy)

theorem balancedChart_transition_contDiff {n m p : ℕ} (v w : BalancedLocus n m p) :
    ContDiffOn ℝ ⊤ ((balancedChart v).symm.trans (balancedChart w))
      ((balancedChart v).symm.trans (balancedChart w)).source := by
  have h := ((balancedAmbientChart_spec w).2.2.2.2.1.comp_contDiffOn
    (balancedChart_inv_contDiff v)).snd
  exact h.mono (fun _ hy => hy.1)

theorem balanced_isManifold (n m p : ℕ) :
    IsManifold (𝓘(ℝ, BalancedModel n m p)) ⊤ (BalancedLocus n m p) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using
    balancedChart_transition_contDiff v w

attribute [instance] balanced_isManifold

theorem balanced_inclusion_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, Ambient n m p)) ⊤
      (Subtype.val : BalancedLocus n m p → Ambient n m p) := by
  apply contMDiff_iff.mpr
  refine ⟨continuous_subtype_val, ?_⟩
  intro v y
  simpa only [mfld_simps, balanced_chartAt] using balancedChart_inv_contDiff v

theorem balanced_tangentSpace_finrank {n m p : ℕ} (v : BalancedLocus n m p) :
    Module.finrank ℝ (TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) =
      n * n + 2 * n * (m + p) := balancedModel_finrank n m p

end KempfNess.Realization
