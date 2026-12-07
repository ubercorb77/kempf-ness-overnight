import KempfNess.RationalDegree
import KempfNess.HankelRecurrence
import Mathlib.RingTheory.Localization.Integer

/-! Common polynomial denominators prove finite Hankel rank for every rational matrix. -/

namespace KempfNess

open scoped Polynomial PowerSeries LaurentSeries

theorem rationalInfinityHom_polynomial_coeff_positive (q : ℂ[X]) (j : ℤ) (hj : 0 < j) :
    (rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) q)).coeff j = 0 := by
  classical
  rw [rationalInfinityHom_polynomial, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply HahnSeries.coeff_single_of_ne
  omega

theorem rationalInfinityHom_polynomial_range (q : ℂ[X]) :
    rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) q) =
      ∑ i ∈ Finset.range (q.natDegree + 1), HahnSeries.single (-(i : ℤ)) (q.coeff i) := by
  conv_lhs => rw [q.as_sum_range]
  simp only [map_sum, rationalInfinityHom_monomial]

theorem rationalInfinityHom_polynomial_mul_coeff (q : ℂ[X]) (f : RatFunc ℂ) (k : ℕ) :
    (rationalInfinityHom (algebraMap ℂ[X] (RatFunc ℂ) q) * rationalInfinityHom f).coeff
      ((k + 1 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i *
        (rationalInfinityHom f).coeff ((k + i + 1 : ℕ) : ℤ) := by
  rw [rationalInfinityHom_polynomial_range, Finset.sum_mul, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ((k + 1 : ℕ) : ℤ) = ((k + i + 1 : ℕ) : ℤ) + -(i : ℤ) := by omega
  rw [hi, HahnSeries.coeff_single_mul_add]

theorem rationalMatrix_common_denominator {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) :
    ∃ q : ℂ[X], q ≠ 0 ∧ ∀ a b, ∃ r : ℂ[X],
      algebraMap ℂ[X] (RatFunc ℂ) q * H a b = algebraMap ℂ[X] (RatFunc ℂ) r := by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℂ[X]) (fun j : Fin p × Fin m => H j.1 j.2)
  refine ⟨q.val, nonZeroDivisors.ne_zero q.property, ?_⟩
  intro a b
  obtain ⟨r, hr⟩ := hq (a, b)
  refine ⟨r, ?_⟩
  symm
  simpa only [Algebra.smul_def] using hr

theorem rationalCoefficientData_annihilator {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (q : ℂ[X])
    (hq : ∀ a b, ∃ r : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) q * H a b =
      algebraMap ℂ[X] (RatFunc ℂ) r) (k : ℕ) :
    ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • rationalCoefficientData H (k + i) = 0 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  obtain ⟨r, hr⟩ := hq a b
  have he := congrArg (fun f : RatFunc ℂ => (rationalInfinityHom f).coeff ((k + 1 : ℕ) : ℤ)) hr
  dsimp only at he
  rw [map_mul, rationalInfinityHom_polynomial_mul_coeff,
    rationalInfinityHom_polynomial_coeff_positive r _ (by omega)] at he
  exact he

theorem rationalCoefficientData_recurrence {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (q : ℂ[X]) (hq0 : q ≠ 0)
    (hq : ∀ a b, ∃ r : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) q * H a b =
      algebraMap ℂ[X] (RatFunc ℂ) r) (k : ℕ) :
    rationalCoefficientData H (k + q.natDegree) =
      ∑ i ∈ Finset.range q.natDegree,
        (-(q.leadingCoeff)⁻¹ * q.coeff i) • rationalCoefficientData H (k + i) := by
  have hc := rationalCoefficientData_annihilator H q hq k
  rw [Finset.sum_range_succ, Polynomial.coeff_natDegree] at hc
  have hlead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  ext a b
  have he := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M a b) hc
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at he ⊢
  apply mul_left_cancel₀ hlead
  rw [eq_neg_of_add_eq_zero_right he, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

theorem rationalCoefficientData_finite_state {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) :
    FiniteDimensional ℂ (HankelRealization.stateSpace (rationalCoefficientData H)) := by
  obtain ⟨q, hq0, hq⟩ := rationalMatrix_common_denominator H
  exact HankelRealization.stateSpace_finite_of_recurrence (rationalCoefficientData H)
    q.natDegree (fun i => -(q.leadingCoeff)⁻¹ * q.coeff i)
    (rationalCoefficientData_recurrence H q hq0 hq)

end KempfNess
