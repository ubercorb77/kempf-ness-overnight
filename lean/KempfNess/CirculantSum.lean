import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! An exact finite Fourier sum follows from a unit-circle identity, second differences and endpoint values. -/

namespace KempfNess.Circulant

open Finset Complex

variable {n : ℕ} [NeZero n]

theorem char_normSq (k : ZMod n) : normSq (ZMod.stdAddChar k) = 1 :=
  Circle.normSq_coe (ZMod.toCircle k)

theorem char_eq_one_iff (k : ZMod n) : ZMod.stdAddChar k = 1 ↔ k = 0 := by
  rw [← (ZMod.stdAddChar (N := n)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.eq_iff

noncomputable def weight (k : ZMod n) : ℂ :=
  (normSq (1 - ZMod.stdAddChar k) : ℂ)⁻¹

theorem weight_zero : weight (0 : ZMod n) = 0 := by
  simp [weight]

theorem weight_mul_square {k : ZMod n} (hk : k ≠ 0) :
    weight k * (1 - ZMod.stdAddChar k)^2 = -ZMod.stdAddChar k := by
  let z := ZMod.stdAddChar k
  have hz : z ≠ 1 := fun h => hk ((char_eq_one_iff k).mp h)
  have hd : (normSq (1-z) : ℂ) ≠ 0 := by
    exact_mod_cast (show normSq (1-z) ≠ 0 from by
      simpa only [ne_eq, normSq_eq_zero, sub_eq_zero] using Ne.symm hz)
  have hu : (starRingEnd ℂ) z * z = 1 := by
    rw [← normSq_eq_conj_mul_self, char_normSq, ofReal_one]
  have he : (normSq (1-z) : ℂ)*z = -(1-z)^2 := by
    rw [normSq_eq_conj_mul_self, map_sub, map_one]
    linear_combination -(1-z)*hu
  change (normSq (1-z) : ℂ)⁻¹ * (1-z)^2 = -z
  apply (mul_left_cancel₀ hd)
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  linear_combination he

noncomputable def symbol (n : ℕ) [NeZero n] (m : ℕ) : ℂ :=
  ∑ k : ZMod n, weight k * (1 - ZMod.stdAddChar ((m : ZMod n)*k))

theorem symbol_zero : symbol n 0 = 0 := by
  simp [symbol]

theorem symbol_period : symbol n n = 0 := by
  simp [symbol]

theorem char_sum (m : ZMod n) :
    ∑ k : ZMod n, ZMod.stdAddChar (m*k) = if m = 0 then (n : ℂ) else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg hm]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hm)

theorem symbol_second_difference (m : ℕ) (hm : m+1 < n) :
    symbol n (m+2) - 2*symbol n (m+1) + symbol n m = -1 := by
  have hpoint (k : ZMod n) :
      weight k * (1-ZMod.stdAddChar (((m+2 : ℕ) : ZMod n)*k)) -
        2*(weight k * (1-ZMod.stdAddChar (((m+1 : ℕ) : ZMod n)*k))) +
        weight k * (1-ZMod.stdAddChar ((m : ZMod n)*k)) =
        if k = 0 then 0 else ZMod.stdAddChar (((m+1 : ℕ) : ZMod n)*k) := by
    by_cases hk : k = 0
    · simp [hk, weight_zero]
    · rw [if_neg hk]
      have h1 : (((m+1 : ℕ) : ZMod n)*k) = (m : ZMod n)*k+k := by push_cast; ring
      have h2 : (((m+2 : ℕ) : ZMod n)*k) = (m : ZMod n)*k+k+k := by push_cast; ring
      rw [h1,h2]
      simp only [AddChar.map_add_eq_mul]
      linear_combination -(ZMod.stdAddChar ((m : ZMod n)*k)) * weight_mul_square hk
  have hsum := sum_congr rfl (fun k (_ : k ∈ (univ : Finset (ZMod n))) => hpoint k)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
  change symbol n (m+2)-2*symbol n (m+1)+symbol n m = _ at hsum
  rw [hsum]
  have hm0 : ((m+1 : ℕ) : ZMod n) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt (by omega) hm ((ZMod.natCast_eq_zero_iff (m+1) n).mp he)
  have hs := char_sum ((m+1 : ℕ) : ZMod n)
  rw [if_neg hm0] at hs
  have hex : (∑ k : ZMod n, if k = 0 then (0 : ℂ) else
      ZMod.stdAddChar (((m+1 : ℕ) : ZMod n)*k)) =
      (∑ k : ZMod n, ZMod.stdAddChar (((m+1 : ℕ) : ZMod n)*k))-1 := by
    calc
      _ = ∑ k : ZMod n, (ZMod.stdAddChar (((m+1 : ℕ) : ZMod n)*k)-
          (if k = 0 then 1 else 0)) := by
        apply sum_congr rfl
        intro k _
        by_cases hk : k = 0 <;> simp [hk]
      _ = _ := by rw [sum_sub_distrib]; simp
  rw [hex,hs]
  ring

theorem symbol_affine (m : ℕ) : m ≤ n →
    symbol n m = (m : ℂ)*symbol n 1-(m : ℂ)*((m : ℂ)-1)/2 := by
  induction m using Nat.twoStepInduction with
  | zero => intro _; simp [symbol_zero]
  | one => intro _; simp
  | more m ih₀ ih₁ =>
    intro hm
    have h₀ := ih₀ (by omega)
    have h₁ := ih₁ (by omega)
    have hd := symbol_second_difference m (by omega : m+1 < n)
    push_cast at h₁ ⊢
    linear_combination hd+2*h₁-h₀

theorem symbol_one : symbol n 1 = ((n : ℂ)-1)/2 := by
  have h := symbol_affine (n := n) n (le_refl n)
  rw [symbol_period] at h
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have he : (n : ℂ)*(symbol n 1-((n : ℂ)-1)/2) = 0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)

theorem symbol_closed (m : ℕ) (hm : m ≤ n) :
    symbol n m = (m : ℂ)*((n : ℂ)-(m : ℂ))/2 := by
  rw [symbol_affine m hm, symbol_one]
  ring

end KempfNess.Circulant
