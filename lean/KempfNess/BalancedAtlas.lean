import KempfNess.BalancedChartModel
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# An atlas on the actual balanced minimal locus

The underlying topology is the subspace topology inherited from the ambient
matrix product. Charts restrict the previously constructed defining charts
to their zero first-coordinate slice. Their inverse is used only on its
proved target; elsewhere it is assigned the chart's basepoint.
-/

namespace KempfNess.Realization

open scoped Topology Matrix.Norms.Elementwise

abbrev BalancedLocus (n m p : ℕ) :=
  {x : Ambient n m p // ((coordinateEquiv n m p).symm x).Minimal ∧
    ((coordinateEquiv n m p).symm x).MomentZero}

noncomputable def balancedAmbientChart {n m p : ℕ} (v : BalancedLocus n m p) :
    PartialHomeomorph (Ambient n m p) (HermitianMatrix n × BalancedModel n m p) :=
  Classical.choose (exists_smooth_balanced_model_chart
    ((coordinateEquiv n m p).symm v.val) v.property.1 v.property.2)

theorem balancedAmbientChart_spec {n m p : ℕ} (v : BalancedLocus n m p) :
    v.val ∈ (balancedAmbientChart v).source ∧ balancedAmbientChart v v.val = (0, 0) ∧
      (∀ x ∈ (balancedAmbientChart v).source, ((coordinateEquiv n m p).symm x).Minimal) ∧
      (∀ x, (balancedAmbientChart v x).1 = 0 ↔ ((coordinateEquiv n m p).symm x).MomentZero) ∧
      ContDiff ℝ ⊤ (balancedAmbientChart v) ∧
      ContDiffOn ℝ ⊤ (balancedAmbientChart v).symm (balancedAmbientChart v).target :=
  Classical.choose_spec (exists_smooth_balanced_model_chart
    ((coordinateEquiv n m p).symm v.val) v.property.1 v.property.2)

theorem balancedAmbientChart_pair {n m p : ℕ}
    (v u : BalancedLocus n m p) :
    balancedAmbientChart v u.val = (0, (balancedAmbientChart v u.val).2) := by
  apply Prod.ext
  · exact ((balancedAmbientChart_spec v).2.2.2.1 u.val).mpr u.property.2
  · rfl

noncomputable def balancedChartInv {n m p : ℕ} (v : BalancedLocus n m p)
    (y : BalancedModel n m p) : BalancedLocus n m p := by
  classical
  exact if hy : (0, y) ∈ (balancedAmbientChart v).target then
    ⟨(balancedAmbientChart v).symm (0, y),
      (balancedAmbientChart_spec v).2.2.1 _ ((balancedAmbientChart v).map_target hy),
      ((balancedAmbientChart_spec v).2.2.2.1 _).mp
        (congrArg Prod.fst ((balancedAmbientChart v).right_inv hy))⟩
    else v

theorem balancedChartInv_coe {n m p : ℕ} (v : BalancedLocus n m p)
    (y : BalancedModel n m p) (hy : (0, y) ∈ (balancedAmbientChart v).target) :
    (balancedChartInv v y).val = (balancedAmbientChart v).symm (0, y) := by
  simp only [balancedChartInv, dif_pos hy]

theorem balancedChart_target_of_source {n m p : ℕ} (v u : BalancedLocus n m p)
    (hu : u.val ∈ (balancedAmbientChart v).source) :
    (0, (balancedAmbientChart v u.val).2) ∈ (balancedAmbientChart v).target := by
  rw [← balancedAmbientChart_pair]
  exact (balancedAmbientChart v).map_source hu

noncomputable def balancedChart {n m p : ℕ} (v : BalancedLocus n m p) :
    PartialHomeomorph (BalancedLocus n m p) (BalancedModel n m p) where
  toFun u := (balancedAmbientChart v u.val).2
  invFun := balancedChartInv v
  source := {u | u.val ∈ (balancedAmbientChart v).source}
  target := {y | (0, y) ∈ (balancedAmbientChart v).target}
  map_source' u hu := balancedChart_target_of_source v u hu
  map_target' y hy := by
    change (balancedChartInv v y).val ∈ (balancedAmbientChart v).source
    rw [balancedChartInv_coe v y hy]
    exact (balancedAmbientChart v).map_target hy
  left_inv' u hu := by
    apply Subtype.ext
    rw [balancedChartInv_coe v _ (balancedChart_target_of_source v u hu),
      ← balancedAmbientChart_pair]
    exact (balancedAmbientChart v).left_inv hu
  right_inv' y hy := by
    rw [balancedChartInv_coe v y hy]
    exact congrArg Prod.snd ((balancedAmbientChart v).right_inv hy)
  open_source := (balancedAmbientChart v).open_source.preimage continuous_subtype_val
  open_target := (balancedAmbientChart v).open_target.preimage
    (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    ((balancedAmbientChart v).continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hu => hu)).snd
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc := (balancedAmbientChart v).continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show Set.MapsTo (fun y : BalancedModel n m p => (0, y))
        {y | (0, y) ∈ (balancedAmbientChart v).target}
        (balancedAmbientChart v).target from fun _ hy => hy)
    exact hc.congr (fun y hy => balancedChartInv_coe v y hy)

theorem balancedChart_apply {n m p : ℕ} (v u : BalancedLocus n m p) :
    balancedChart v u = (balancedAmbientChart v u.val).2 := rfl

theorem balancedChart_source {n m p : ℕ} (v : BalancedLocus n m p) :
    (balancedChart v).source = {u | u.val ∈ (balancedAmbientChart v).source} := rfl

theorem balancedChart_target {n m p : ℕ} (v : BalancedLocus n m p) :
    (balancedChart v).target = {y | (0, y) ∈ (balancedAmbientChart v).target} := rfl

theorem balancedChart_symm_coe {n m p : ℕ} (v : BalancedLocus n m p)
    (y : BalancedModel n m p) (hy : y ∈ (balancedChart v).target) :
    ((balancedChart v).symm y).val = (balancedAmbientChart v).symm (0, y) :=
  balancedChartInv_coe v y hy

theorem balancedChart_self {n m p : ℕ} (v : BalancedLocus n m p) :
    balancedChart v v = 0 := by
  rw [balancedChart_apply, (balancedAmbientChart_spec v).2.1]

theorem balancedChart_mem_source {n m p : ℕ} (v : BalancedLocus n m p) :
    v ∈ (balancedChart v).source := (balancedAmbientChart_spec v).1

noncomputable def balancedChartedSpace (n m p : ℕ) :
    ChartedSpace (BalancedModel n m p) (BalancedLocus n m p) where
  atlas := Set.range (@balancedChart n m p)
  chartAt := balancedChart
  mem_chart_source := balancedChart_mem_source
  chart_mem_atlas v := ⟨v, rfl⟩

attribute [instance] balancedChartedSpace

theorem balanced_chartAt {n m p : ℕ} (v : BalancedLocus n m p) :
    chartAt (BalancedModel n m p) v = balancedChart v := rfl

end KempfNess.Realization
