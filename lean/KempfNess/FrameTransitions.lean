import KempfNess.FramedManifold

/-!
# Compatibility of different reachable-frame slices

On the open overlap where a second frame is invertible, normalization gives
a homeomorphism to the reverse overlap. Both directions are complex smooth
as maps into the corresponding slice manifolds. Thus changing a reachable
frame preserves the local complex geometry, not only the transfer data.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem contMDiff_framed_iff {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    (I : ModelWithCorners ℂ E H) [TopologicalSpace M] [ChartedSpace H M]
    {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    {r : WithTop ℕ∞} (f : M → FramedLocus n m p c) :
    ContMDiff I (𝓘(ℂ, TransferModel n m p)) r f ↔
      ContMDiff I (𝓘(ℂ, Ambient n m p)) r (fun x => (f x).val) := by
  constructor
  · intro hf
    exact ((framed_inclusion_contMDiff n m p c).of_le le_top).comp hf
  · intro hf x
    apply contMDiffAt_iff_target.mpr
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt, ?_⟩
    have hc := (((framedAmbientChart_spec c (f x)).2.2.2.2.1.snd).of_le
      (show r ≤ ⊤ from le_top)).contMDiff
    have hh := hc.contMDiffAt.comp x (hf x)
    simpa only [mfld_simps, framed_chartAt, Function.comp_def, framedChart_apply] using hh

def frameOverlap {n m p : ℕ} (c d : Fin n → (ℕ × Fin m) →₀ ℂ) :
    TopologicalSpace.Opens (FramedLocus n m p c) where
  carrier := {v | (reachFrameCoordinates d v.val).det ≠ 0}
  is_open' := isOpen_ne.preimage
    ((continuous_reachFrame_coordinates n m p d).matrix_det.comp continuous_subtype_val)

theorem frameNormalize_other_frame {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) (c d : Fin n → (ℕ × Fin m) →₀ ℂ)
    (hc : v.reachFrame c = 1) (hd : (v.reachFrame d).det ≠ 0) :
    (v.frameNormalize d).frameNormalize c = v := by
  have hvc : (v.reachFrame c).det ≠ 0 := by rw [hc, Matrix.det_one]; exact one_ne_zero
  have hdc : ((v.frameNormalize d).reachFrame c).det ≠ 0 := by
    rw [frameNormalize_eq_gauge v d hd]
    exact (reachFrame_det_ne_zero_gauge_iff v c _).mpr hvc
  have he := (frameNormalize_eq_iff_transfer_eq (v.frameNormalize d) v
    (frameNormalize_minimal v hv d hd) c hdc hvc).mpr (frameNormalize_rationalTransfer v d hd)
  exact he.trans (frameNormalize_fixes v c hc)

noncomputable def frameTransition {n m p : ℕ}
    (c d : Fin n → (ℕ × Fin m) →₀ ℂ) :
    frameOverlap (p := p) c d → frameOverlap (p := p) d c := by
  intro v
  let w := (coordinateEquiv n m p).symm v.val.val
  have hv : w.Minimal := v.val.property.1
  have hc : w.reachFrame c = 1 := v.val.property.2
  have hd : (w.reachFrame d).det ≠ 0 := v.property
  have hdc : ((w.frameNormalize d).reachFrame c).det ≠ 0 := by
    rw [frameNormalize_eq_gauge w d hd]
    apply (reachFrame_det_ne_zero_gauge_iff w c _).mpr
    rw [hc, Matrix.det_one]
    exact one_ne_zero
  exact ⟨⟨(w.frameNormalize d).coordinates, frameNormalize_minimal w hv d hd,
    frameNormalize_reachFrame w d hd⟩, hdc⟩

theorem frameTransition_coe {n m p : ℕ} (c d : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : frameOverlap (p := p) c d) :
    (frameTransition c d v).val.val = frameNormalizeCoordinates d v.val.val := rfl

theorem frameTransition_inverse {n m p : ℕ} (c d : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : frameOverlap (p := p) c d) : frameTransition d c (frameTransition c d v) = v := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg coordinates (frameNormalize_other_frame
    ((coordinateEquiv n m p).symm v.val.val) v.val.property.1 c d v.val.property.2 v.property)

theorem frameTransition_continuous {n m p : ℕ} (c d : Fin n → (ℕ × Fin m) →₀ ℂ) :
    Continuous (frameTransition (p := p) c d) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  change ContinuousAt (fun u : frameOverlap (p := p) c d =>
    frameNormalizeCoordinates d u.val.val) v
  exact (frameNormalizeCoordinates_contDiffAt d v.val.val v.property).continuousAt.comp
    (f := fun u : frameOverlap (p := p) c d => u.val.val)
    ((continuous_subtype_val.comp continuous_subtype_val).continuousAt)

noncomputable def frameOverlapHomeomorph {n m p : ℕ}
    (c d : Fin n → (ℕ × Fin m) →₀ ℂ) :
    frameOverlap (p := p) c d ≃ₜ frameOverlap (p := p) d c where
  toFun := frameTransition c d
  invFun := frameTransition d c
  left_inv := frameTransition_inverse c d
  right_inv := frameTransition_inverse d c
  continuous_toFun := frameTransition_continuous c d
  continuous_invFun := frameTransition_continuous d c

theorem frameTransition_contMDiff {n m p : ℕ}
    (c d : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContMDiff (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, TransferModel n m p)) ⊤
      (fun v : frameOverlap (p := p) c d => (frameTransition c d v).val) := by
  apply (contMDiff_framed_iff (𝓘(ℂ, TransferModel n m p)) d _).mpr
  have hi : ContMDiff (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
      (fun v : frameOverlap (p := p) c d => v.val.val) :=
    (framed_inclusion_contMDiff n m p c).comp contMDiff_subtype_val
  intro v
  change ContMDiffAt (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
    (fun u : frameOverlap (p := p) c d => frameNormalizeCoordinates d u.val.val) v
  have hn : ContMDiffAt (𝓘(ℂ, Ambient n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
      (frameNormalizeCoordinates d) v.val.val :=
    (frameNormalizeCoordinates_contDiffAt d v.val.val v.property).contMDiffAt
  exact hn.comp (f := fun u : frameOverlap (p := p) c d => u.val.val) v (hi v)

end KempfNess.Realization
