import KempfNess.MarkovTopology
import KempfNess.HankelRealization

/-! The actual minimal quotient is homeomorphic to the intrinsic finite-Hankel-rank stratum. -/

namespace KempfNess.Realization

open Matrix

theorem quotientMarkov_mem_range_iff {n m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    h ∈ Set.range (@quotientMarkov n m p) ↔
      FiniteDimensional ℂ (HankelRealization.stateSpace h) ∧
        Module.finrank ℂ (HankelRealization.stateSpace h) = n := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨v, rfl⟩ := transferQuotientMk_surjective n m p q
    exact ⟨HankelRealization.stateSpace_finite_of_minimal (minimalRealization v) v.property,
      HankelRealization.stateSpace_finrank_of_minimal (minimalRealization v) v.property⟩
  · rintro ⟨hf, hn⟩
    letI := hf
    obtain ⟨v, hv, he⟩ := HankelRealization.exists_minimal_of_state_finrank h hn
    exact ⟨transferQuotientMk ⟨v.coordinates, hv⟩, he⟩

abbrev MarkovRankStratum (n m p : ℕ) :=
  {h : ℕ → Matrix (Fin p) (Fin m) ℂ //
    FiniteDimensional ℂ (HankelRealization.stateSpace h) ∧
      Module.finrank ℂ (HankelRealization.stateSpace h) = n}

noncomputable def quotientHankelHomeomorph (n m p : ℕ) :
    TransferQuotient n m p ≃ₜ MarkovRankStratum n m p :=
  (quotientMarkovHomeomorph n m p).trans
    (Homeomorph.setCongr (Set.ext (fun _ => quotientMarkov_mem_range_iff _)))

theorem quotientHankelHomeomorph_apply {n m p : ℕ} (q : TransferQuotient n m p) :
    (quotientHankelHomeomorph n m p q).val = quotientMarkov q := rfl

end KempfNess.Realization
