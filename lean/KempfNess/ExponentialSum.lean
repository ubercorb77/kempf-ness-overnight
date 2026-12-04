import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Log-convexity of a finite positive sum of exponentials

The Cauchy–Schwarz step and both derivatives are checked. Coefficients may
vanish; at least one must be positive so that the logarithm has its intended
positive domain everywhere.
-/

namespace KempfNess

noncomputable def exponentialSum {ι : Type*} [Fintype ι] (w a : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (a i * t)

theorem exponentialSum_pos {ι : Type*} [Fintype ι] (w a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) (t : ℝ) :
    0 < exponentialSum w a t := by
  obtain ⟨i, hi⟩ := hpos
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩

theorem exponentialSum_hasDerivAt {ι : Type*} [Fintype ι] (w a : ι → ℝ) (t : ℝ) :
    HasDerivAt (exponentialSum w a) (exponentialSum (fun i => a i * w i) a t) t := by
  unfold exponentialSum
  convert HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (((hasDerivAt_id t).const_mul (a i)).exp).const_mul (w i)) using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_one, id_eq]
  ring

theorem exponentialSum_cauchy {ι : Type*} [Fintype ι] (w a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    (exponentialSum (fun i => a i * w i) a t) ^ 2 ≤
      exponentialSum w a t * exponentialSum (fun i => a i * (a i * w i)) a t := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
  · intro i _
    exact mul_nonneg (hw i) (Real.exp_pos _).le
  · intro i _
    have h : 0 ≤ a i ^ 2 * (w i * Real.exp (a i * t)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (hw i) (Real.exp_pos _).le)
    nlinarith only [h]
  · intro i _
    ring

theorem convexOn_log_exponentialSum {ι : Type*} [Fintype ι] (w a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (exponentialSum w a t)) := by
  let f := exponentialSum w a
  let f' := exponentialSum (fun i => a i * w i) a
  let f'' := exponentialSum (fun i => a i * (a i * w i)) a
  have hp (t : ℝ) : 0 < f t := exponentialSum_pos w a hw hpos t
  have hd (t : ℝ) : HasDerivAt (fun t => Real.log (f t)) (f' t / f t) t :=
    (exponentialSum_hasDerivAt w a t).log (hp t).ne'
  have hdd (t : ℝ) : HasDerivAt (fun t => f' t / f t)
      ((f'' t * f t - f' t * f' t) / (f t) ^ 2) t :=
    (exponentialSum_hasDerivAt (fun i => a i * w i) a t).div
      (exponentialSum_hasDerivAt w a t) (hp t).ne'
  apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => (hdd t).hasDerivWithinAt)
  intro t _
  apply div_nonneg _ (sq_nonneg _)
  have hc := exponentialSum_cauchy w a hw t
  change (f' t) ^ 2 ≤ f t * f'' t at hc
  nlinarith only [hc]

end KempfNess
