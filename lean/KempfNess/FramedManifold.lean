import KempfNess.FrameCharts
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The complex manifold of minimal realizations with a fixed identity frame

The topology is inherited from the ambient matrix product. Restricting the
complex defining charts to first coordinate one yields a genuine atlas on
each frame slice, with common complex dimension n(m+p). Its inclusion is
smooth, and its transfer map is injective. Descent of these slices to a
global transfer quotient remains a separate construction.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

abbrev FramedLocus (n m p : ℕ) (c : Fin n → (ℕ × Fin m) →₀ ℂ) :=
  {x : Ambient n m p // ((coordinateEquiv n m p).symm x).Minimal ∧
    reachFrameCoordinates c x = 1}

noncomputable def framedAmbientChart {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    PartialHomeomorph (Ambient n m p) (Matrix (Fin n) (Fin n) ℂ × TransferModel n m p) :=
  Classical.choose (exists_complex_frame_model_chart ((coordinateEquiv n m p).symm v.val)
    v.property.1 c v.property.2)

theorem framedAmbientChart_spec {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    v.val ∈ (framedAmbientChart c v).source ∧ framedAmbientChart c v v.val = (1, 0) ∧
      (∀ x ∈ (framedAmbientChart c v).source, ((coordinateEquiv n m p).symm x).Minimal ∧
        (reachFrameCoordinates c x).det ≠ 0) ∧
      (∀ x, (framedAmbientChart c v x).1 = reachFrameCoordinates c x) ∧
      ContDiff ℂ ⊤ (framedAmbientChart c v) ∧
      ContDiffOn ℂ ⊤ (framedAmbientChart c v).symm (framedAmbientChart c v).target :=
  Classical.choose_spec (exists_complex_frame_model_chart ((coordinateEquiv n m p).symm v.val)
    v.property.1 c v.property.2)

theorem framedAmbientChart_pair {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v u : FramedLocus n m p c) :
    framedAmbientChart c v u.val = (1, (framedAmbientChart c v u.val).2) := by
  apply Prod.ext
  · exact ((framedAmbientChart_spec c v).2.2.2.1 u.val).trans u.property.2
  · rfl

noncomputable def framedChartInv {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) (y : TransferModel n m p) : FramedLocus n m p c := by
  classical
  exact if hy : (1, y) ∈ (framedAmbientChart c v).target then
    ⟨(framedAmbientChart c v).symm (1, y),
      ((framedAmbientChart_spec c v).2.2.1 _ ((framedAmbientChart c v).map_target hy)).1,
      ((framedAmbientChart_spec c v).2.2.2.1 _).symm.trans
        (congrArg Prod.fst ((framedAmbientChart c v).right_inv hy))⟩
    else v

theorem framedChartInv_coe {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) (y : TransferModel n m p)
    (hy : (1, y) ∈ (framedAmbientChart c v).target) :
    (framedChartInv c v y).val = (framedAmbientChart c v).symm (1, y) := by
  simp only [framedChartInv, dif_pos hy]

theorem framedChart_target_of_source {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v u : FramedLocus n m p c) (hu : u.val ∈ (framedAmbientChart c v).source) :
    (1, (framedAmbientChart c v u.val).2) ∈ (framedAmbientChart c v).target := by
  rw [← framedAmbientChart_pair]
  exact (framedAmbientChart c v).map_source hu

noncomputable def framedChart {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : PartialHomeomorph (FramedLocus n m p c) (TransferModel n m p) where
  toFun u := (framedAmbientChart c v u.val).2
  invFun := framedChartInv c v
  source := {u | u.val ∈ (framedAmbientChart c v).source}
  target := {y | (1, y) ∈ (framedAmbientChart c v).target}
  map_source' u hu := framedChart_target_of_source c v u hu
  map_target' y hy := by
    change (framedChartInv c v y).val ∈ (framedAmbientChart c v).source
    rw [framedChartInv_coe c v y hy]
    exact (framedAmbientChart c v).map_target hy
  left_inv' u hu := by
    apply Subtype.ext
    rw [framedChartInv_coe c v _ (framedChart_target_of_source c v u hu),
      ← framedAmbientChart_pair]
    exact (framedAmbientChart c v).left_inv hu
  right_inv' y hy := by
    rw [framedChartInv_coe c v y hy]
    exact congrArg Prod.snd ((framedAmbientChart c v).right_inv hy)
  open_source := (framedAmbientChart c v).open_source.preimage continuous_subtype_val
  open_target := (framedAmbientChart c v).open_target.preimage
    (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    ((framedAmbientChart c v).continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hu => hu)).snd
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc := (framedAmbientChart c v).continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show Set.MapsTo (fun y : TransferModel n m p => (1, y))
        {y | (1, y) ∈ (framedAmbientChart c v).target}
        (framedAmbientChart c v).target from fun _ hy => hy)
    exact hc.congr (fun y hy => framedChartInv_coe c v y hy)

theorem framedChart_apply {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v u : FramedLocus n m p c) : framedChart c v u = (framedAmbientChart c v u.val).2 := rfl

theorem framedChart_symm_coe {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) (y : TransferModel n m p)
    (hy : y ∈ (framedChart c v).target) :
    ((framedChart c v).symm y).val = (framedAmbientChart c v).symm (1, y) :=
  framedChartInv_coe c v y hy

theorem framedChart_self {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : framedChart c v v = 0 := by
  rw [framedChart_apply, (framedAmbientChart_spec c v).2.1]

theorem framedChart_mem_source {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : v ∈ (framedChart c v).source :=
  (framedAmbientChart_spec c v).1

noncomputable def framedChartedSpace (n m p : ℕ) (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ChartedSpace (TransferModel n m p) (FramedLocus n m p c) where
  atlas := Set.range (framedChart c)
  chartAt := framedChart c
  mem_chart_source := framedChart_mem_source c
  chart_mem_atlas v := ⟨v, rfl⟩

attribute [instance] framedChartedSpace

theorem framed_chartAt {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : chartAt (TransferModel n m p) v = framedChart c v := rfl

theorem framedChart_inv_contDiff {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    ContDiffOn ℂ ⊤ (fun y => ((framedChart c v).symm y).val) (framedChart c v).target := by
  have h := (framedAmbientChart_spec c v).2.2.2.2.2.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
    (show Set.MapsTo (fun y : TransferModel n m p => (1, y))
      (framedChart c v).target (framedAmbientChart c v).target from fun _ hy => hy)
  exact h.congr (fun y hy => framedChart_symm_coe c v y hy)

theorem framedChart_transition_contDiff {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v w : FramedLocus n m p c) :
    ContDiffOn ℂ ⊤ ((framedChart c v).symm.trans (framedChart c w))
      ((framedChart c v).symm.trans (framedChart c w)).source := by
  have h := ((framedAmbientChart_spec c w).2.2.2.2.1.comp_contDiffOn
    (framedChart_inv_contDiff c v)).snd
  exact h.mono (fun _ hy => hy.1)

theorem framed_isManifold (n m p : ℕ) (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    IsManifold (𝓘(ℂ, TransferModel n m p)) ⊤ (FramedLocus n m p c) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using
    framedChart_transition_contDiff c v w

attribute [instance] framed_isManifold

theorem framed_inclusion_contMDiff (n m p : ℕ) (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContMDiff (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
      (Subtype.val : FramedLocus n m p c → Ambient n m p) := by
  apply contMDiff_iff.mpr
  refine ⟨continuous_subtype_val, ?_⟩
  intro v y
  simpa only [mfld_simps, framed_chartAt] using framedChart_inv_contDiff c v

theorem framed_tangentSpace_finrank {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    Module.finrank ℂ (TangentSpace (𝓘(ℂ, TransferModel n m p)) v) = n * (m + p) :=
  transferModel_finrank n m p

theorem framed_transfer_injective {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    Function.Injective (fun v : FramedLocus n m p c =>
      ((coordinateEquiv n m p).symm v.val).rationalTransfer) := by
  intro v w h
  have he := eq_of_identity_reachFrame_transfer_eq _ _ v.property.1 c
    v.property.2 w.property.2 h
  exact Subtype.ext (congrArg coordinates he)

end KempfNess.Realization
