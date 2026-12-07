import KempfNess.EscapeInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! No escapes through dimension three; exact integer and real-power growth bounds in higher dimensions. -/

namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem control_parameter_tendsto_atTop {α : Type*} {l : Filter α}
    (M s : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (k : ℕ)
    (hM : Tendsto M l atTop) (hs : ∀ᶠ t in l, 0 ≤ s t)
    (hb : ∀ᶠ t in l, M t ^ 2 ≤ C * (s t + 1) ^ k) : Tendsto s l atTop := by
  apply tendsto_atTop.mpr
  intro B
  let R : ℝ := C * (max B 0 + 1) ^ k
  have hR : 0 ≤ R := by dsimp [R]; positivity
  filter_upwards [hs, hb, hM.eventually_ge_atTop (R + 1)] with t hst hbt hMt
  by_contra hlt
  have hp : (s t + 1) ^ k ≤ (max B 0 + 1) ^ k :=
    pow_le_pow_left₀ (by linarith) (by have := le_max_left B 0; linarith) k
  have hbound : M t ^ 2 ≤ R := hbt.trans (mul_le_mul_of_nonneg_left hp hC)
  have hM0 : 0 ≤ M t := by linarith
  have hM1 : 0 ≤ M t - 1 := by linarith
  nlinarith [mul_nonneg hM0 hM1]

theorem critical_control_parameter_tendsto_atTop {n : ℕ} {α : Type*} {l : Filter α}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ)
    (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t)) :
    Tendsto (fun t => ‖epsilon t‖ * ‖E t‖) l atTop := by
  obtain ⟨C,hC,hb⟩ := critical_interpolation_bound u v hu hv b
  apply control_parameter_tendsto_atTop (fun t => ‖E t‖) _ C hC.le (n - 1) hescape
    (Eventually.of_forall (fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  filter_upwards [hc] with t ht
  exact hb (epsilon t) (E t) ht.1 ht.2

theorem critical_homogeneous_bound {n : ℕ} {α : Type*} {l : Filter α}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ)
    (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in l, ‖E t‖ ^ 2 ≤ D * (‖epsilon t‖ * ‖E t‖) ^ (n - 1) := by
  obtain ⟨C,hC,hb⟩ := critical_interpolation_bound u v hu hv b
  have hs := critical_control_parameter_tendsto_atTop u v hu hv b epsilon E hescape hc
  refine ⟨C * 2 ^ (n - 1), mul_pos hC (pow_pos (by norm_num) _), ?_⟩
  filter_upwards [hc, hs.eventually_ge_atTop 1] with t ht hst
  calc
    ‖E t‖ ^ 2 ≤ C * (‖epsilon t‖ * ‖E t‖ + 1) ^ (n - 1) := hb (epsilon t) (E t) ht.1 ht.2
    _ ≤ C * (2 * (‖epsilon t‖ * ‖E t‖)) ^ (n - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le
    _ = (C * 2 ^ (n - 1)) * (‖epsilon t‖ * ‖E t‖) ^ (n - 1) := by rw [mul_pow, mul_assoc]

theorem no_escape_in_dimension_at_most_three {n : ℕ} (hn : n ≤ 3)
    {α : Type*} {l : Filter α} [l.NeBot]
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t)) : False := by
  obtain ⟨D,hD,hb⟩ := critical_homogeneous_bound u v hu hv b epsilon E hescape hc
  have hs := critical_control_parameter_tendsto_atTop u v hu hv b epsilon E hescape hc
  have hineq : ∀ᶠ t in l, (1 : ℝ) ≤ D * ‖epsilon t‖ ^ 2 := by
    filter_upwards [hb, hs.eventually_ge_atTop 1, hescape.eventually_gt_atTop 0] with t ht hst hEt
    have hp : (‖epsilon t‖ * ‖E t‖) ^ (n - 1) ≤ (‖epsilon t‖ * ‖E t‖) ^ 2 :=
      pow_le_pow_right₀ hst (by omega)
    have hmul : 1 * ‖E t‖ ^ 2 ≤ (D * ‖epsilon t‖ ^ 2) * ‖E t‖ ^ 2 := by
      calc
        1 * ‖E t‖ ^ 2 = ‖E t‖ ^ 2 := one_mul _
        _ ≤ D * (‖epsilon t‖ * ‖E t‖) ^ (n - 1) := ht
        _ ≤ D * (‖epsilon t‖ * ‖E t‖) ^ 2 := mul_le_mul_of_nonneg_left hp hD.le
        _ = _ := by ring
    exact (mul_le_mul_right (sq_pos_of_pos hEt)).mp hmul
  have hlim : Tendsto (fun t => D * ‖epsilon t‖ ^ 2) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hepsilon.norm.pow 2)
  have hbad : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hineq
  norm_num at hbad

theorem escape_integer_power_rate {n : ℕ} (hn : 4 ≤ n)
    {α : Type*} {l : Filter α}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ)
    (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in l,
      c * (‖epsilon t‖⁻¹) ^ (n - 1) ≤ ‖E t‖ ^ (n - 3) := by
  obtain ⟨D,hD,hb⟩ := critical_homogeneous_bound u v hu hv b epsilon E hescape hc
  have hs := critical_control_parameter_tendsto_atTop u v hu hv b epsilon E hescape hc
  refine ⟨D⁻¹, inv_pos.mpr hD, ?_⟩
  filter_upwards [hb, hs.eventually_ge_atTop 1, hescape.eventually_gt_atTop 0] with t ht hst hEt
  have hepos : 0 < ‖epsilon t‖ := by
    by_contra he
    have hez : ‖epsilon t‖ = 0 := le_antisymm (le_of_not_gt he) (norm_nonneg _)
    rw [hez, zero_mul] at hst
    norm_num at hst
  have hexp : n - 1 = (n - 3) + 2 := by omega
  have hmul : 1 * ‖E t‖ ^ 2 ≤
      (D * (‖epsilon t‖ ^ (n - 1) * ‖E t‖ ^ (n - 3))) * ‖E t‖ ^ 2 := by
    have hpowers : ‖E t‖ ^ (n - 1) = ‖E t‖ ^ (n - 3) * ‖E t‖ ^ 2 := by
      rw [hexp, pow_add]
    calc
      1 * ‖E t‖ ^ 2 = ‖E t‖ ^ 2 := one_mul _
      _ ≤ D * (‖epsilon t‖ * ‖E t‖) ^ (n - 1) := ht
      _ = D * (‖epsilon t‖ ^ (n - 1) * (‖E t‖ ^ (n - 3) * ‖E t‖ ^ 2)) := by
        rw [mul_pow, hpowers]
      _ = _ := by ring
  have hlarge : 1 ≤ D * (‖epsilon t‖ ^ (n - 1) * ‖E t‖ ^ (n - 3)) :=
    (mul_le_mul_right (sq_pos_of_pos hEt)).mp hmul
  have hprod : D⁻¹ ≤ ‖epsilon t‖ ^ (n - 1) * ‖E t‖ ^ (n - 3) := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hD).mpr (by simpa [mul_comm] using hlarge)
  rw [inv_pow, ← div_eq_mul_inv]
  exact (div_le_iff₀ (pow_pos hepos _)).mpr (by simpa [mul_comm] using hprod)

end KempfNess.Escape


namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem real_power_rate_of_integer_bound (a x c : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (p q : ℕ) (hq : 0 < q)
    (h : c * (a⁻¹) ^ p ≤ x ^ q) :
    c ^ ((q : ℝ)⁻¹) * a ^ (-(p : ℝ) / (q : ℝ)) ≤ x := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hh : (c * (a⁻¹) ^ p) ^ ((q : ℝ)⁻¹) ≤ x :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hx hqR).mpr
      (by simpa only [Real.rpow_natCast] using h)
  rw [Real.mul_rpow hc (by positivity)] at hh
  have he : ((a⁻¹) ^ p) ^ ((q : ℝ)⁻¹) = a ^ (-(p : ℝ) / (q : ℝ)) := by
    rw [← Real.rpow_natCast_mul (inv_nonneg.mpr ha), Real.inv_rpow ha, ← Real.rpow_neg ha]
    congr 1
    ring
  rwa [he] at hh

theorem escape_power_rate {n : ℕ} (hn : 4 ≤ n)
    {α : Type*} {l : Filter α}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ)
    (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in l, 0 < ‖epsilon t‖ ∧
      c * ‖epsilon t‖ ^ (-((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ)) ≤ ‖E t‖ := by
  obtain ⟨c,hcpos,hb⟩ := escape_integer_power_rate hn u v hu hv b epsilon E hescape hc
  have hs := critical_control_parameter_tendsto_atTop u v hu hv b epsilon E hescape hc
  refine ⟨c ^ (((n - 3 : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos hcpos _, ?_⟩
  filter_upwards [hb, hs.eventually_ge_atTop 1] with t ht hst
  have hepos : 0 < ‖epsilon t‖ := by
    by_contra he
    have hez : ‖epsilon t‖ = 0 := le_antisymm (le_of_not_gt he) (norm_nonneg _)
    rw [hez, zero_mul] at hst
    norm_num at hst
  exact ⟨hepos, real_power_rate_of_integer_bound _ _ _ hepos.le (norm_nonneg _) hcpos.le
    (n - 1) (n - 3) (by omega) ht⟩

end KempfNess.Escape

