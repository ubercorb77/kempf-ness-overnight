import KempfNess.QuotientProjection
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth frame sections of the quotient

The inverse of each open frame-slice homeomorphism is complex smooth into
the actual slice manifold. Its ambient inclusion is therefore a smooth
local choice of minimal realization for the original quotient projection.
-/

namespace KempfNess.Realization

open IsManifold
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem quotientChart_mem_atlas {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    quotientChart c v ∈ atlas (TransferModel n m p) (TransferQuotient n m p) :=
  ⟨⟨c, v⟩, rfl⟩

theorem framedQuotientHomeomorph_apply {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    (framedQuotientHomeomorph c v).val = framedProjection c v := rfl

theorem framedQuotientHomeomorph_symm_project {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (q : quotientFrameDomain (p := p) c) :
    framedProjection c ((framedQuotientHomeomorph c).symm q) = q.val :=
  congrArg Subtype.val ((framedQuotientHomeomorph c).apply_symm_apply q)

theorem framedQuotientHomeomorph_symm_chart {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (v : FramedLocus n m p c)
    (q : quotientFrameDomain (p := p) c) (hq : q.val ∈ (quotientChart c v).source) :
    (framedQuotientHomeomorph c).symm q =
      (framedChart c v).symm (quotientChart c v q.val) := by
  apply framedProjection_injective c
  exact (framedQuotientHomeomorph_symm_project c q).trans
    ((quotientChart c v).left_inv hq).symm

theorem framedQuotientHomeomorph_symm_contMDiff {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContMDiff (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, TransferModel n m p)) ⊤
      (framedQuotientHomeomorph (p := p) c).symm := by
  apply (contMDiff_framed_iff (𝓘(ℂ, TransferModel n m p)) c _).mpr
  intro q
  let v := (framedQuotientHomeomorph c).symm q
  have hq : q.val ∈ (quotientChart c v).source :=
    ⟨v, framedChart_mem_source c v, framedQuotientHomeomorph_symm_project c q⟩
  have ha : quotientChart c v ∈
      maximalAtlas (𝓘(ℂ, TransferModel n m p)) ⊤ (TransferQuotient n m p) :=
    IsManifold.subset_maximalAtlas (quotientChart_mem_atlas c v)
  have hc : ContMDiffAt (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, TransferModel n m p)) ⊤
      (fun r : quotientFrameDomain (p := p) c => quotientChart c v r.val) q :=
    (contMDiffAt_of_mem_maximalAtlas ha hq).comp q contMDiff_subtype_val.contMDiffAt
  have hi : ContMDiffAt (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
      (fun y => ((framedChart c v).symm y).val) (quotientChart c v q.val) :=
    ((framedChart_inv_contDiff c v).contDiffAt
      ((framedChart c v).open_target.mem_nhds ((quotientChart c v).map_source hq))).contMDiffAt
  have hh := hi.comp (f := fun r : quotientFrameDomain (p := p) c =>
    quotientChart c v r.val) q hc
  apply hh.congr_of_eventuallyEq
  have he : IsOpen {r : quotientFrameDomain (p := p) c |
      r.val ∈ (quotientChart c v).source} :=
    (quotientChart c v).open_source.preimage continuous_subtype_val
  filter_upwards [he.mem_nhds hq] with r hr
  exact congrArg Subtype.val (framedQuotientHomeomorph_symm_chart c v r hr)

theorem quotientFrame_section_contMDiff {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContMDiff (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
      (fun q : quotientFrameDomain (p := p) c =>
        ((framedQuotientHomeomorph c).symm q).val) :=
  (framed_inclusion_contMDiff n m p c).comp (framedQuotientHomeomorph_symm_contMDiff c)

theorem quotientFrame_section_rightInverse {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (q : quotientFrameDomain (p := p) c) :
    transferQuotientMk (framedMinimal c ((framedQuotientHomeomorph c).symm q)) = q.val :=
  framedQuotientHomeomorph_symm_project c q

end KempfNess.Realization
