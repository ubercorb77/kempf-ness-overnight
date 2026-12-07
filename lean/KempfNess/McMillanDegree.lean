import KempfNess.RationalRecurrence
import KempfNess.HankelStratum

/-! Exact minimal realizations exist for every strictly-proper rational matrix; minimum order equals Hankel rank. -/

namespace KempfNess

open scoped Polynomial

theorem exists_minimal_rationalTransfer_of_proper {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (hH : StrictlyProperInfinity H) :
    ∃ v : Realization (Module.finrank ℂ
      (HankelRealization.stateSpace (rationalCoefficientData H))) m p,
      v.Minimal ∧ v.rationalTransfer = H := by
  letI := rationalCoefficientData_finite_state H
  obtain ⟨v, hv, he⟩ := HankelRealization.exists_minimal_of_finite_state
    (rationalCoefficientData H)
  exact ⟨v, hv, v.rationalTransfer_eq_of_proper_data H hH he⟩

theorem strictlyProperInfinity_iff_exists_realization {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) :
    StrictlyProperInfinity H ↔ ∃ n, ∃ v : Realization n m p, v.rationalTransfer = H := by
  constructor
  · intro hH
    obtain ⟨v, _, hv⟩ := exists_minimal_rationalTransfer_of_proper H hH
    exact ⟨_, v, hv⟩
  · rintro ⟨n, v, rfl⟩
    exact v.rationalTransfer_strictlyProperInfinity

theorem strictDegree_iff_exists_realization {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) :
    (∀ a b, (H a b).num.degree < (H a b).denom.degree) ↔
      ∃ n, ∃ v : Realization n m p, v.rationalTransfer = H := by
  rw [← strictlyProperInfinity_iff_degree, strictlyProperInfinity_iff_exists_realization]

/-- The minimum state dimension of an exact strictly-proper realization.
For improper matrices the set is empty and the natural-number infimum defaults to zero;
all interpretation theorems below include strict properness explicitly. -/
noncomputable def mcmillanDegree {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) : ℕ :=
  sInf {n : ℕ | ∃ v : Realization n m p, v.rationalTransfer = H}

theorem mcmillanDegree_le_realization {n m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (v : Realization n m p)
    (hv : v.rationalTransfer = H) : mcmillanDegree H ≤ n :=
  Nat.sInf_le ⟨v, hv⟩

theorem mcmillanDegree_achieved {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (hH : StrictlyProperInfinity H) :
    ∃ v : Realization (mcmillanDegree H) m p, v.rationalTransfer = H := by
  exact Nat.sInf_mem ((strictlyProperInfinity_iff_exists_realization H).mp hH)

theorem rationalCoefficientData_rank_le_realization {n m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (v : Realization n m p)
    (hv : v.rationalTransfer = H) :
    Module.finrank ℂ (HankelRealization.stateSpace (rationalCoefficientData H)) ≤ n := by
  rw [← hv, v.rationalTransfer_coefficientData]
  exact HankelRealization.stateSpace_finrank_le v

theorem mcmillanDegree_eq_hankel_rank {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (hH : StrictlyProperInfinity H) :
    mcmillanDegree H = Module.finrank ℂ
      (HankelRealization.stateSpace (rationalCoefficientData H)) := by
  apply le_antisymm
  · obtain ⟨v, _, hv⟩ := exists_minimal_rationalTransfer_of_proper H hH
    exact mcmillanDegree_le_realization H v hv
  · obtain ⟨v, hv⟩ := mcmillanDegree_achieved H hH
    exact rationalCoefficientData_rank_le_realization H v hv

theorem Realization.minimal_iff_mcmillanDegree {n m p : ℕ} (v : Realization n m p) :
    v.Minimal ↔ mcmillanDegree v.rationalTransfer = n := by
  rw [mcmillanDegree_eq_hankel_rank _ v.rationalTransfer_strictlyProperInfinity,
    v.rationalTransfer_coefficientData]
  exact HankelRealization.minimal_iff_state_finrank v

theorem exists_minimal_rationalTransfer_iff {n m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) :
    (∃ v : Realization n m p, v.Minimal ∧ v.rationalTransfer = H) ↔
      (∀ a b, (H a b).num.degree < (H a b).denom.degree) ∧ mcmillanDegree H = n := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.rationalTransfer_strictDegree, v.minimal_iff_mcmillanDegree.mp hv⟩
  · rintro ⟨hH, hn⟩
    have hp := (strictlyProperInfinity_iff_degree H).mpr hH
    letI := rationalCoefficientData_finite_state H
    have hr : Module.finrank ℂ (HankelRealization.stateSpace (rationalCoefficientData H)) = n :=
      (mcmillanDegree_eq_hankel_rank H hp).symm.trans hn
    obtain ⟨v, hv, he⟩ := HankelRealization.exists_minimal_of_state_finrank
      (rationalCoefficientData H) hr
    exact ⟨v, hv, v.rationalTransfer_eq_of_proper_data H hp he⟩

theorem Realization.quotientTransfer_mem_range_iff {n m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) :
    H ∈ Set.range (@Realization.quotientTransfer n m p) ↔
      (∀ a b, (H a b).num.degree < (H a b).denom.degree) ∧ mcmillanDegree H = n := by
  rw [← exists_minimal_rationalTransfer_iff]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨v, rfl⟩ := Realization.transferQuotientMk_surjective n m p q
    exact ⟨Realization.minimalRealization v, v.property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Realization.transferQuotientMk ⟨v.coordinates, hv⟩, rfl⟩

end KempfNess
