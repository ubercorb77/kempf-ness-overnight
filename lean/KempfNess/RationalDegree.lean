import KempfNess.ProperTransferData

/-! Strict properness at infinity is equivalent to the conventional polynomial-degree condition. -/

namespace KempfNess

open scoped PowerSeries LaurentSeries Polynomial

theorem rationalInfinityHom_monomial (i : ℕ) (c : ℂ) :
    rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.monomial i c)) =
      HahnSeries.single (-(i : ℤ)) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    rationalInfinityHom_C, rationalInfinityHom_X]
  change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C ℂ c) *
    (HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X)⁻¹ ^ i = _
  simp [HahnSeries.C_apply, HahnSeries.single_pow]

theorem rationalInfinityHom_polynomial (q : ℂ[X]) :
    rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) q) =
      ∑ i ∈ q.support, HahnSeries.single (-(i : ℤ)) (q.coeff i) := by
  conv_lhs => rw [← q.sum_monomial_eq]
  simp only [Polynomial.sum, map_sum, rationalInfinityHom_monomial]

theorem rationalInfinityHom_polynomial_coeff (q : ℂ[X]) (i : ℕ) :
    (rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) q)).coeff (-(i : ℤ)) =
      q.coeff i := by
  classical
  rw [rationalInfinityHom_polynomial, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single, neg_inj, Nat.cast_inj]
  by_cases hi : i ∈ q.support
  · simp [hi]
  · have hc : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    simp [hi, hc]

theorem rationalInfinityHom_polynomial_coeff_below (q : ℂ[X]) (j : ℤ)
    (hj : j < -(q.natDegree : ℤ)) :
    (rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) q)).coeff j = 0 := by
  classical
  rw [rationalInfinityHom_polynomial, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i hi
  apply HahnSeries.coeff_single_of_ne
  have hi' : i ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero
    (Polynomial.mem_support_iff.mp hi)
  omega

theorem rationalInfinityHom_polynomial_order (q : ℂ[X]) (hq : q ≠ 0) :
    (rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) q)).order =
      -(q.natDegree : ℤ) := by
  have hq' : rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) q) ≠ 0 :=
    by simpa only [map_zero] using
      rationalInfinityHom_injective.ne (RatFunc.algebraMap_ne_zero hq)
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [rationalInfinityHom_polynomial_coeff]
    simpa only [Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hq
  · by_contra h
    exact HahnSeries.coeff_order_ne_zero hq'
      (rationalInfinityHom_polynomial_coeff_below q _ (lt_of_not_ge h))

theorem rationalInfinityHom_order (f : RatFunc ℂ) (hf : f ≠ 0) :
    (rationalInfinityHom f).order =
      (f.denom.natDegree : ℤ) - (f.num.natDegree : ℤ) := by
  have hd : (algebraMap ℂ[X] (RatFunc ℂ) f.denom) ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have he : f * algebraMap ℂ[X] (RatFunc ℂ) f.denom =
      algebraMap ℂ[X] (RatFunc ℂ) f.num := by
    exact ((div_eq_iff hd).mp f.num_div_denom).symm
  have he' := congrArg (fun x : RatFunc ℂ => (rationalInfinityHom x).order) he
  dsimp only at he'
  have hf' : rationalInfinityHom f ≠ 0 := by
    simpa only [map_zero] using rationalInfinityHom_injective.ne hf
  have hd' : rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) f.denom) ≠ 0 := by
    simpa only [map_zero] using rationalInfinityHom_injective.ne hd
  rw [map_mul, HahnSeries.order_mul hf' hd',
    rationalInfinityHom_polynomial_order f.denom f.denom_ne_zero,
    rationalInfinityHom_polynomial_order f.num (RatFunc.num_ne_zero hf)] at he'
  omega

theorem laurent_exists_X_powerSeries_iff (x : ℂ⸨X⸩) :
    (∃ S : ℂ⟦X⟧, x = HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X *
      HahnSeries.ofPowerSeries ℤ ℂ S) ↔ x = 0 ∨ 0 < x.order := by
  constructor
  · rintro ⟨S, hS⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hc (j : ℤ) (hj : j ≤ 0) : x.coeff j = 0 := by
      rw [hS, HahnSeries.ofPowerSeries_X]
      have hj' : j = (j - 1) + 1 := by omega
      rw [hj', HahnSeries.coeff_single_mul_add, one_mul]
      change ((S : ℂ⸨X⸩).coeff (j - 1)) = 0
      rw [PowerSeries.coeff_coe, if_pos (by omega)]
    by_contra ho
    exact HahnSeries.coeff_order_ne_zero hx (hc _ (le_of_not_gt ho))
  · rintro (rfl | ho)
    · exact ⟨0, by simp⟩
    let n : ℕ := (x.order - 1).toNat
    have hn : ((n + 1 : ℕ) : ℤ) = x.order := by
      dsimp only [n]
      rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]
      omega
    refine ⟨PowerSeries.X ^ n * x.powerSeriesPart, ?_⟩
    have he := LaurentSeries.X_order_mul_powerSeriesPart hn
    change HahnSeries.ofPowerSeries ℤ ℂ
      (PowerSeries.X ^ (n + 1) * x.powerSeriesPart) = x at he
    rw [pow_succ', mul_assoc, map_mul] at he
    exact he.symm

theorem rationalInfinityHom_exists_X_powerSeries_iff (f : RatFunc ℂ) :
    (∃ S : ℂ⟦X⟧, rationalInfinityHom f =
      HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X * HahnSeries.ofPowerSeries ℤ ℂ S) ↔
      f = 0 ∨ f.num.natDegree < f.denom.natDegree := by
  rw [laurent_exists_X_powerSeries_iff]
  by_cases hf : f = 0
  · simp [hf]
  have hf' : rationalInfinityHom f ≠ 0 := by
    simpa only [map_zero] using rationalInfinityHom_injective.ne hf
  rw [or_iff_right hf', or_iff_right hf, rationalInfinityHom_order f hf]
  omega

theorem rational_strictDegree_iff (f : RatFunc ℂ) :
    f.num.degree < f.denom.degree ↔ f = 0 ∨ f.num.natDegree < f.denom.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  rw [Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hf),
    Polynomial.degree_eq_natDegree f.denom_ne_zero, or_iff_right hf]
  exact_mod_cast (Iff.rfl : f.num.natDegree < f.denom.natDegree ↔
    f.num.natDegree < f.denom.natDegree)

theorem strictlyProperInfinity_iff_degree {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) :
    StrictlyProperInfinity H ↔ ∀ a b, (H a b).num.degree < (H a b).denom.degree := by
  classical
  constructor
  · rintro ⟨S, hS⟩ a b
    rw [rational_strictDegree_iff, ← rationalInfinityHom_exists_X_powerSeries_iff]
    exact ⟨S a b, congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M a b) hS⟩
  · intro h
    have he : ∀ a b, ∃ S : ℂ⟦X⟧, rationalInfinityHom (H a b) =
        HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X * HahnSeries.ofPowerSeries ℤ ℂ S := by
      intro a b
      rw [rationalInfinityHom_exists_X_powerSeries_iff, ← rational_strictDegree_iff]
      exact h a b
    choose S hS using he
    exact ⟨S, Matrix.ext hS⟩

theorem Realization.rationalTransfer_strictDegree {n m p : ℕ} (v : Realization n m p) :
    ∀ a b, (v.rationalTransfer a b).num.degree < (v.rationalTransfer a b).denom.degree :=
  (strictlyProperInfinity_iff_degree v.rationalTransfer).mp v.rationalTransfer_strictlyProperInfinity

end KempfNess
