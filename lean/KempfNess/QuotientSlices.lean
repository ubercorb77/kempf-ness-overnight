import KempfNess.MinimalQuotient
import KempfNess.FrameTransitions

/-!
# Open frame slices of the actual gauge quotient

Each identity-frame slice embeds openly in the minimal gauge quotient, and
these images cover it. Openness is proved using the continuous normalization
on the invertible-frame domain and the open quotient projection. Thus the
slice topology agrees with the quotient topology, without imposing a new
topology on the quotient.
-/

namespace KempfNess.Realization

open scoped Matrix.Norms.Elementwise

def framedMinimal {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : MinimalLocus n m p := ⟨v.val, v.property.1⟩

def framedProjection {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : TransferQuotient n m p :=
  transferQuotientMk (framedMinimal c v)

theorem framedProjection_injective {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    Function.Injective (framedProjection (p := p) c) := by
  intro v w h
  apply framed_transfer_injective (p := p) c
  exact (transferQuotientMk_eq_iff (framedMinimal c v) (framedMinimal c w)).mp h

theorem framedProjection_continuous {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    Continuous (framedProjection (p := p) c) :=
  (transferQuotientMk_isOpenQuotientMap n m p).continuous.comp
    (continuous_subtype_val.subtype_mk (fun v => v.property.1))

def minimalFrameDomain {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    TopologicalSpace.Opens (MinimalLocus n m p) where
  carrier := {v | ((minimalRealization v).reachFrame c).det ≠ 0}
  is_open' := isOpen_ne.preimage
    ((continuous_reachFrame_coordinates n m p c).matrix_det.comp continuous_subtype_val)

noncomputable def minimalFrameNormalize {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (v : minimalFrameDomain (p := p) c) :
    FramedLocus n m p c :=
  ⟨((minimalRealization v.val).frameNormalize c).coordinates,
    frameNormalize_minimal _ v.val.property c v.property,
    frameNormalize_reachFrame _ c v.property⟩

theorem minimalFrameNormalize_continuous {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) : Continuous (minimalFrameNormalize (p := p) c) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  change ContinuousAt (fun u : minimalFrameDomain (p := p) c =>
    frameNormalizeCoordinates c u.val.val) v
  exact (frameNormalizeCoordinates_contDiffAt c v.val.val v.property).continuousAt.comp
    (f := fun u : minimalFrameDomain (p := p) c => u.val.val)
    ((continuous_subtype_val.comp continuous_subtype_val).continuousAt)

theorem framedProjection_normalize {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : minimalFrameDomain (p := p) c) :
    framedProjection c (minimalFrameNormalize c v) = transferQuotientMk v.val :=
  (transferQuotientMk_eq_iff _ _).mpr (frameNormalize_rationalTransfer _ c v.property)

def framedAsFrameDomain {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : minimalFrameDomain (p := p) c :=
  ⟨framedMinimal c v, by
    change (reachFrameCoordinates c v.val).det ≠ 0
    rw [v.property.2, Matrix.det_one]
    exact one_ne_zero⟩

theorem minimalFrameNormalize_framed {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) : minimalFrameNormalize c (framedAsFrameDomain c v) = v :=
  Subtype.ext (congrArg coordinates (frameNormalize_fixes _ c v.property.2))

theorem framedProjection_image {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (U : Set (FramedLocus n m p c)) :
    framedProjection c '' U = transferQuotientMk ''
      (Subtype.val '' (minimalFrameNormalize c ⁻¹' U)) := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨framedMinimal c v, ⟨framedAsFrameDomain c v, ?_, rfl⟩, rfl⟩
    change minimalFrameNormalize c (framedAsFrameDomain c v) ∈ U
    rwa [minimalFrameNormalize_framed]
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨minimalFrameNormalize c u, hu, framedProjection_normalize c u⟩

theorem framedProjection_isOpenMap {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    IsOpenMap (framedProjection (p := p) c) := by
  intro U hU
  rw [framedProjection_image]
  exact (transferQuotientMk_isOpenQuotientMap n m p).isOpenMap _
    ((minimalFrameDomain (p := p) c).2.isOpenMap_subtype_val _
      (hU.preimage (minimalFrameNormalize_continuous c)))

theorem framedProjection_isOpenEmbedding {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    Topology.IsOpenEmbedding (framedProjection (p := p) c) :=
  .of_continuous_injective_isOpenMap (framedProjection_continuous c)
    (framedProjection_injective c) (framedProjection_isOpenMap c)

def quotientFrameDomain {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    TopologicalSpace.Opens (TransferQuotient n m p) :=
  ⟨Set.range (framedProjection c), (framedProjection_isOpenEmbedding c).isOpen_range⟩

noncomputable def framedQuotientHomeomorph {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    FramedLocus n m p c ≃ₜ quotientFrameDomain (p := p) c :=
  (framedProjection_isOpenEmbedding c).isEmbedding.toHomeomorph

theorem transferQuotientMk_mem_frameDomain_iff {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (v : MinimalLocus n m p) :
    transferQuotientMk v ∈ quotientFrameDomain (p := p) c ↔
      ((minimalRealization v).reachFrame c).det ≠ 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have h := (transferQuotientMk_eq_iff (framedMinimal c w) v).mp hw
    obtain ⟨g, hg, _⟩ := existsUnique_gauge_of_rationalTransfer_eq _ _ w.property.1 h
    rw [← hg]
    apply (reachFrame_det_ne_zero_gauge_iff _ c g).mpr
    change (reachFrameCoordinates c w.val).det ≠ 0
    rw [w.property.2, Matrix.det_one]
    exact one_ne_zero
  · intro hv
    exact ⟨minimalFrameNormalize c ⟨v, hv⟩, framedProjection_normalize c ⟨v, hv⟩⟩

theorem exists_framedProjection {n m p : ℕ} (q : TransferQuotient n m p) :
    ∃ c : Fin n → (ℕ × Fin m) →₀ ℂ, ∃ v : FramedLocus n m p c,
      framedProjection c v = q := by
  induction q using Quotient.inductionOn with | _ v =>
    obtain ⟨c, hc⟩ := controllable_exists_reachFrame_identity
      (minimalRealization v) v.property.1
    exact ⟨c, ⟨v.val, v.property, hc⟩, rfl⟩

theorem quotientFrameDomain_cover (n m p : ℕ) :
    (⋃ c : Fin n → (ℕ × Fin m) →₀ ℂ,
      (quotientFrameDomain (p := p) c : Set (TransferQuotient n m p))) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨c, v, hv⟩ := exists_framedProjection q
  exact Set.mem_iUnion.mpr ⟨c, v, hv⟩

end KempfNess.Realization
