import KempfNess.SpeedIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Equality in the finite-interval energy bound requires constant speed and sharp distance-to-length comparison. -/

namespace KempfNess.SpeedEquality

open MeasureTheory Set
open scoped Interval

theorem variance_identity (s : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) :
    (∫ t in a..b, ((b-a)*s t-(∫ u in a..b, s u))^2) =
      (b-a)*((b-a)*(∫ t in a..b, s t^2)-(∫ t in a..b, s t)^2) := by
  let L := b-a
  let J := ∫ t in a..b, s t
  have h₁ := hs.intervalIntegrable_of_Icc (μ := volume) hab.le
  have h₂ := (hs.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have heq : (fun t => (L*s t-J)^2) =
      (fun t => L^2*s t^2-(2*L*J)*s t+J^2) := by
    funext t
    ring
  change (∫ t in a..b, (L*s t-J)^2) = L*(L*(∫ t in a..b, s t^2)-J^2)
  rw [heq,intervalIntegral.integral_add ((h₂.const_mul _).sub (h₁.const_mul _))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (h₂.const_mul _) (h₁.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  change L^2*(∫ t in a..b, s t^2)-(2*L*J)*J+L*J^2 = _
  ring

theorem integral_square_eq_iff_constant (s : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) :
    (∫ t in a..b, s t)^2 = (b-a)*(∫ t in a..b, s t^2) ↔
      ∃ c : ℝ, ∀ t ∈ Icc a b, s t = c := by
  constructor
  · intro he
    let L := b-a
    let J := ∫ t in a..b, s t
    have hc : ContinuousOn (fun t => (L*s t-J)^2) (Icc a b) :=
      ((continuousOn_const.mul hs).sub continuousOn_const).pow 2
    have hz : (∫ t in Icc a b, (L*s t-J)^2) = 0 := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le]
      change (∫ t in a..b, ((b-a)*s t-(∫ u in a..b,s u))^2) = 0
      rw [variance_identity s hab hs,← he,sub_self,mul_zero]
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (fun t => sq_nonneg (L*s t-J))) hc.integrableOn_Icc).mp hz
    have hp := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hc continuousOn_const
    refine ⟨J/L,fun t ht => ?_⟩
    have ht0 := hp ht
    change (L*s t-J)^2 = 0 at ht0
    apply (eq_div_iff (sub_pos.mpr hab).ne').mpr
    nlinarith only [ht0]
  · rintro ⟨c,hc⟩
    have h₁ : (∫ t in a..b, s t) = (b-a)*c := by
      calc
        _ = ∫ _ in a..b, c := intervalIntegral.integral_congr
          (fun t ht => hc t ((uIcc_of_le hab.le) ▸ ht))
        _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]
    have h₂ : (∫ t in a..b, s t^2) = (b-a)*c^2 := by
      calc
        _ = ∫ _ in a..b, c^2 := intervalIntegral.integral_congr
          (fun t ht => congrArg (fun x : ℝ => x^2) (hc t ((uIcc_of_le hab.le) ▸ ht)))
        _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]
    rw [h₁,h₂]
    ring

theorem loss_equality_iff_constant_and_length (f s : ℝ → ℝ) {a b d : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (-(s t^2)) t)
    (hd : 0 ≤ d) (hds : d ≤ ∫ t in a..b, s t) :
    f a-f b = d^2/(b-a) ↔
      (∃ c : ℝ, ∀ t ∈ Icc a b, s t = c) ∧ d = ∫ t in a..b, s t := by
  rw [SpeedBound.energy_identity f s hab hs hf]
  constructor
  · intro he
    have hL := sub_pos.mpr hab
    have hmul : (b-a)*(∫ t in a..b, s t^2) = d^2 := by
      have h := (eq_div_iff hL.ne').mp he
      nlinarith only [h]
    have hcs := SpeedBound.integral_square_bound s hab hs
    have hnon : 0 ≤ ∫ t in a..b, s t := hd.trans hds
    have hsq : d^2 ≤ (∫ t in a..b, s t)^2 := (sq_le_sq₀ hd hnon).mpr hds
    have hsame : d = ∫ t in a..b, s t := by nlinarith
    refine ⟨(integral_square_eq_iff_constant s hab hs).mp ?_,hsame⟩
    nlinarith
  · rintro ⟨hc,hlen⟩
    have hcs := (integral_square_eq_iff_constant s hab hs).mpr hc
    apply (eq_div_iff (sub_pos.mpr hab).ne').mpr
    rw [hlen]
    nlinarith only [hcs]

end KempfNess.SpeedEquality
