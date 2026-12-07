import KempfNess.McMillanDegree

/-! The original minimal quotient is homeomorphic to the entire strictly-proper McMillan-degree stratum. -/

namespace KempfNess

open scoped Polynomial LaurentSeries

/-- All integer Laurent coefficients of the native rational expansion at infinity. -/
noncomputable def rationalLaurentData {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) : ℤ → Matrix (Fin p) (Fin m) ℂ :=
  fun j a b => (rationalInfinityHom (H a b)).coeff j

def positiveLaurentExtension {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    ℤ → Matrix (Fin p) (Fin m) ℂ :=
  fun j => if 0 < j then h (j.toNat - 1) else 0

theorem positiveLaurentExtension_continuous (m p : ℕ) :
    Continuous (@positiveLaurentExtension m p) := by
  apply continuous_pi
  intro j
  by_cases hj : 0 < j
  · simpa only [positiveLaurentExtension, if_pos hj] using
      (continuous_apply (j.toNat - 1) : Continuous
        (fun h : ℕ → Matrix (Fin p) (Fin m) ℂ => h (j.toNat - 1)))
  · simp only [positiveLaurentExtension, if_neg hj]
    exact continuous_const

theorem rationalLaurentData_of_proper {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (hH : StrictlyProperInfinity H) :
    rationalLaurentData H = positiveLaurentExtension (rationalCoefficientData H) := by
  funext j
  by_cases hj : 0 < j
  · simp only [positiveLaurentExtension, if_pos hj]
    have he : (((j.toNat - 1) + 1 : ℕ) : ℤ) = j := by
      have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      omega
    ext a b
    simp only [rationalLaurentData, rationalCoefficientData, he]
  · simp only [positiveLaurentExtension, if_neg hj]
    ext a b
    change (rationalInfinityHom (H a b)).coeff j = 0
    have ho : rationalInfinityHom (H a b) = 0 ∨
        0 < (rationalInfinityHom (H a b)).order := by
      apply (laurent_exists_X_powerSeries_iff _).mp
      apply (rationalInfinityHom_exists_X_powerSeries_iff _).mpr
      exact (rational_strictDegree_iff _).mp ((strictlyProperInfinity_iff_degree H).mp hH a b)
    rcases ho with hz | ho
    · simp [hz]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt (le_of_not_gt hj) ho)

/-- Strictly-proper rational transfer matrices of a fixed McMillan degree. -/
def RationalTransferStratum (n m p : ℕ) :=
  {H : Matrix (Fin p) (Fin m) (RatFunc ℂ) //
    (∀ a b, (H a b).num.degree < (H a b).denom.degree) ∧ mcmillanDegree H = n}

/-- Coefficient topology from all integer Laurent coefficients with their usual complex topology.
This definition refers only to rational functions and their native expansion, not realizations. -/
noncomputable def rationalTransferStratumTopology (n m p : ℕ) :
    TopologicalSpace (RationalTransferStratum n m p) :=
  TopologicalSpace.induced (fun H => rationalLaurentData H.val) inferInstance

attribute [instance] rationalTransferStratumTopology

noncomputable def rationalStratumCoefficients {n m p : ℕ}
    (H : RationalTransferStratum n m p) : Realization.MarkovRankStratum n m p :=
  ⟨rationalCoefficientData H.val, rationalCoefficientData_finite_state H.val,
    (mcmillanDegree_eq_hankel_rank H.val
      ((strictlyProperInfinity_iff_degree H.val).mpr H.property.1)).symm.trans H.property.2⟩

theorem rationalStratumCoefficients_injective (n m p : ℕ) :
    Function.Injective (@rationalStratumCoefficients n m p) := by
  intro H K he
  apply Subtype.ext
  apply rationalCoefficientData_injective_on_proper
    ((strictlyProperInfinity_iff_degree H.val).mpr H.property.1)
    ((strictlyProperInfinity_iff_degree K.val).mpr K.property.1)
  exact congrArg Subtype.val he

theorem rationalStratumCoefficients_surjective (n m p : ℕ) :
    Function.Surjective (@rationalStratumCoefficients n m p) := by
  intro h
  letI := h.property.1
  obtain ⟨v, hv, he⟩ := HankelRealization.exists_minimal_of_state_finrank h.val h.property.2
  refine ⟨⟨v.rationalTransfer, v.rationalTransfer_strictDegree,
    v.minimal_iff_mcmillanDegree.mp hv⟩, ?_⟩
  apply Subtype.ext
  exact v.rationalTransfer_coefficientData.trans he

noncomputable def rationalStratumCoefficientEquiv (n m p : ℕ) :
    RationalTransferStratum n m p ≃ Realization.MarkovRankStratum n m p :=
  Equiv.ofBijective rationalStratumCoefficients
    ⟨rationalStratumCoefficients_injective n m p, rationalStratumCoefficients_surjective n m p⟩

theorem rationalStratumCoefficients_continuous (n m p : ℕ) :
    Continuous (@rationalStratumCoefficients n m p) := by
  apply Continuous.subtype_mk
  have hZ : Continuous (fun H : RationalTransferStratum n m p => rationalLaurentData H.val) :=
    continuous_induced_dom
  apply continuous_pi
  intro k
  exact (continuous_apply ((k + 1 : ℕ) : ℤ)).comp hZ

theorem rationalStratumCoefficientEquiv_symm_continuous (n m p : ℕ) :
    Continuous (rationalStratumCoefficientEquiv n m p).symm := by
  apply continuous_induced_rng.mpr
  change Continuous (fun h : Realization.MarkovRankStratum n m p =>
    rationalLaurentData ((rationalStratumCoefficientEquiv n m p).symm h).val)
  have he : (fun h : Realization.MarkovRankStratum n m p =>
      rationalLaurentData ((rationalStratumCoefficientEquiv n m p).symm h).val) =
      positiveLaurentExtension ∘ Subtype.val := by
    funext h
    rw [rationalLaurentData_of_proper _ ((strictlyProperInfinity_iff_degree _).mpr
      ((rationalStratumCoefficientEquiv n m p).symm h).property.1)]
    exact congrArg positiveLaurentExtension
      (congrArg Subtype.val ((rationalStratumCoefficientEquiv n m p).apply_symm_apply h))
  rw [he]
  exact (positiveLaurentExtension_continuous m p).comp continuous_subtype_val

noncomputable def rationalStratumCoefficientHomeomorph (n m p : ℕ) :
    RationalTransferStratum n m p ≃ₜ Realization.MarkovRankStratum n m p where
  toEquiv := rationalStratumCoefficientEquiv n m p
  continuous_toFun := rationalStratumCoefficients_continuous n m p
  continuous_invFun := rationalStratumCoefficientEquiv_symm_continuous n m p

namespace Realization

noncomputable def quotientRationalStratumHomeomorph (n m p : ℕ) :
    TransferQuotient n m p ≃ₜ RationalTransferStratum n m p :=
  (quotientHankelHomeomorph n m p).trans (rationalStratumCoefficientHomeomorph n m p).symm

theorem quotientRationalStratumHomeomorph_apply {n m p : ℕ} (q : TransferQuotient n m p) :
    (quotientRationalStratumHomeomorph n m p q).val = quotientTransfer q := by
  obtain ⟨v, rfl⟩ := transferQuotientMk_surjective n m p q
  apply rationalCoefficientData_injective_on_proper
    ((strictlyProperInfinity_iff_degree _).mpr
      ((quotientRationalStratumHomeomorph n m p) (transferQuotientMk v)).property.1)
    (minimalRealization v).rationalTransfer_strictlyProperInfinity
  have he := (rationalStratumCoefficientHomeomorph n m p).apply_symm_apply
    (quotientHankelHomeomorph n m p (transferQuotientMk v))
  have he' := congrArg Subtype.val he
  exact he'.trans (minimalRealization v).rationalTransfer_coefficientData.symm

theorem quotientRationalStratumHomeomorph_isOpenEmbedding (n m p : ℕ) :
    Topology.IsOpenEmbedding (quotientRationalStratumHomeomorph n m p) :=
  (quotientRationalStratumHomeomorph n m p).isOpenEmbedding

theorem quotientRationalStratumHomeomorph_range (n m p : ℕ) :
    Set.range (quotientRationalStratumHomeomorph n m p) = Set.univ :=
  Set.range_eq_univ.mpr (quotientRationalStratumHomeomorph n m p).surjective

end Realization
end KempfNess
