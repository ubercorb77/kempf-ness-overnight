import KempfNess.PolynomialLieDerivative

/-! Exact monomial and antidiagonal formulas for derivative and Lie coefficients. -/

namespace KempfNess.PolynomialInvariants

open MvPolynomial

theorem coeff_pderiv_formula {R σ : Type*} [CommRing R]
    (p : MvPolynomial σ R) (i : σ) (t : σ →₀ ℕ) :
    coeff t (pderiv i p) = ((t i + 1 : ℕ) : R) * coeff (t + Finsupp.single i 1) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]
  | monomial s a =>
      rw [pderiv_monomial, coeff_monomial, coeff_monomial]
      by_cases hz : s i = 0
      · have hs : s ≠ t + Finsupp.single i 1 := by
          intro he
          have hi := congrArg (fun u : σ →₀ ℕ => u i) he
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hz] at hi
          omega
        simp [hz, hs]
      · have he : s - Finsupp.single i 1 = t ↔ s = t + Finsupp.single i 1 := by
          constructor
          · intro h
            rw [← h, Finsupp.sub_add_single_one_cancel hz]
          · intro h
            rw [h, add_tsub_cancel_right]
        by_cases hs : s = t + Finsupp.single i 1
        · subst s
          simp only [add_tsub_cancel_right, ↓reduceIte, Finsupp.add_apply,
            Finsupp.single_eq_same]
          ring
        · simp [he, hs]

theorem coeff_lie_monomial {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (s t : σ →₀ ℕ) (a : R) (loss : MvPolynomial σ R) :
    coeff t (liePolynomial (monomial s a) loss) =
      ∑ i : σ, if s - Finsupp.single i 1 ≤ t then
        (a * (s i : R)) * ((((t - (s - Finsupp.single i 1) : σ →₀ ℕ) i) + 1 : ℕ) : R) *
          coeff (t - (s - Finsupp.single i 1) + Finsupp.single i 1) loss
        else 0 := by
  classical
  simp only [liePolynomial, coeff_sum, pderiv_monomial, coeff_monomial_mul',
    coeff_pderiv_formula, mul_assoc]

theorem coeff_lie_antidiagonal {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (p loss : MvPolynomial σ R) (t : σ →₀ ℕ) :
    coeff t (liePolynomial p loss) =
      ∑ i, ∑ u ∈ Finset.antidiagonal t,
        (((u.1 i + 1 : ℕ) : R) * coeff (u.1 + Finsupp.single i 1) p) *
          (((u.2 i + 1 : ℕ) : R) * coeff (u.2 + Finsupp.single i 1) loss) := by
  classical
  simp only [liePolynomial, coeff_sum, coeff_mul, coeff_pderiv_formula]

end KempfNess.PolynomialInvariants
