import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The integrated variance inequality and fundamental theorem give the finite-interval loss bound. -/

namespace KempfNess.SpeedBound

open MeasureTheory Set
open scoped Interval

theorem integral_square_bound (s : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) :
    (∫ t in a..b, s t) ^ 2 ≤ (b-a) * ∫ t in a..b, s t ^ 2 := by
  let L := b-a
  let J := ∫ t in a..b, s t
  have hL : 0 < L := sub_pos.mpr hab
  have h₁ := hs.intervalIntegrable_of_Icc (μ := volume) hab.le
  have h₂ := (hs.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun t => sq_nonneg (L*s t-J))
  have heq : (fun t => (L*s t-J)^2) =
      (fun t => L^2*s t^2 - (2*L*J)*s t + J^2) := by
    funext t
    ring
  rw [heq,intervalIntegral.integral_add ((h₂.const_mul _).sub (h₁.const_mul _))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (h₂.const_mul _) (h₁.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hn
  have hp : 0 ≤ L*(L*(∫ t in a..b, s t^2)-J^2) := by
    change 0 ≤ L^2*(∫ t in a..b, s t^2)-(2*L*J)*J+L*J^2 at hn
    nlinarith only [hn]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hL)

theorem energy_identity (f s : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (-(s t^2)) t) :
    f a-f b = ∫ t in a..b, s t^2 := by
  have hi := ((hs.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le).neg
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t ((uIcc_of_le hab.le) ▸ ht)) hi
  rw [intervalIntegral.integral_neg] at hd
  linarith

theorem loss_bound_of_length (f s : ℝ → ℝ) {a b d : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (-(s t^2)) t)
    (hd : 0 ≤ d) (hds : d ≤ ∫ t in a..b, s t) :
    d^2/(b-a) ≤ f a-f b := by
  rw [energy_identity f s hab hs hf]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have hi := integral_square_bound s hab hs
  have hsq := sq_le_sq₀ hd (hd.trans hds) |>.mpr hds
  nlinarith

end KempfNess.SpeedBound
