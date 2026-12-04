import KempfNess.QuotientSlices

/-!
# Compatible complex charts on the minimal gauge quotient

The frame charts are transported through the proved open slice embeddings.
On overlaps their coordinate changes are the actual inverse-frame
normalizations. This proves complex smoothness in the quotient topology.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def quotientChart {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    PartialHomeomorph (TransferQuotient n m p) (TransferModel n m p) :=
  (framedChart c v).lift_openEmbedding (framedProjection_isOpenEmbedding c)

theorem quotientChart_source {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    (quotientChart c v).source = framedProjection c '' (framedChart c v).source := rfl

theorem quotientChart_target {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : (quotientChart c v).target = (framedChart c v).target := rfl

theorem quotientChart_project {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v u : FramedLocus n m p c) :
    quotientChart c v (framedProjection c u) = framedChart c v u :=
  (framedChart c v).lift_openEmbedding_apply (framedProjection_isOpenEmbedding c)

theorem quotientChart_symm {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) (y : TransferModel n m p) :
    (quotientChart c v).symm y = framedProjection c ((framedChart c v).symm y) := rfl

theorem framedProjection_frameTransition {n m p : ℕ}
    (c d : Fin n → (ℕ × Fin m) →₀ ℂ) (v : frameOverlap (p := p) c d) :
    framedProjection d (frameTransition c d v).val = framedProjection c v.val := by
  apply (transferQuotientMk_eq_iff _ _).mpr
  exact frameNormalize_rationalTransfer _ d v.property

theorem quotientChart_cross_apply {n m p : ℕ} (c d : Fin n → (ℕ × Fin m) →₀ ℂ)
    (w : FramedLocus n m p d) (u : FramedLocus n m p c)
    (hu : (reachFrameCoordinates d u.val).det ≠ 0) :
    quotientChart d w (framedProjection c u) =
      (framedAmbientChart d w (frameNormalizeCoordinates d u.val)).2 := by
  rw [← framedProjection_frameTransition c d ⟨u, hu⟩, quotientChart_project,
    framedChart_apply]
  rfl

theorem quotientChart_transition_frame {n m p : ℕ} (c d : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) (w : FramedLocus n m p d) (y : TransferModel n m p)
    (hy : y ∈ ((quotientChart c v).symm.trans (quotientChart d w)).source) :
    (reachFrameCoordinates d ((framedChart c v).symm y).val).det ≠ 0 := by
  apply (transferQuotientMk_mem_frameDomain_iff d
    (framedMinimal c ((framedChart c v).symm y))).mp
  obtain ⟨u, _, hu⟩ := hy.2
  exact ⟨u, hu⟩

theorem quotientChart_transition_contDiff {n m p : ℕ} (c d : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) (w : FramedLocus n m p d) :
    ContDiffOn ℂ ⊤ ((quotientChart c v).symm.trans (quotientChart d w))
      ((quotientChart c v).symm.trans (quotientChart d w)).source := by
  have hh : ContDiffOn ℂ ⊤
      (fun y => (framedAmbientChart d w
        (frameNormalizeCoordinates d ((framedChart c v).symm y).val)).2)
      ((quotientChart c v).symm.trans (quotientChart d w)).source := by
    intro y hy
    have hi := (framedChart_inv_contDiff c v).contDiffAt
      ((framedChart c v).open_target.mem_nhds hy.1)
    have hn := (frameNormalizeCoordinates_contDiffAt d ((framedChart c v).symm y).val
      (quotientChart_transition_frame c d v w y hy)).comp y hi
    exact (((framedAmbientChart_spec d w).2.2.2.2.1.snd.contDiffAt).comp y hn).contDiffWithinAt
  apply hh.congr
  intro y hy
  exact quotientChart_cross_apply c d w ((framedChart c v).symm y)
    (quotientChart_transition_frame c d v w y hy)

end KempfNess.Realization
