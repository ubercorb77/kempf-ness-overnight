import KempfNess.OrderTwoContinuity
import KempfNess.OrderTwoBoundary
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Limits of the actual order-two balancing solution

Source: `RESULTS.md:79-81`. The excess energy means the attained minimum
minus the moving pole contribution. The small-gap limit is taken through
distinct poles and includes opposite residues, where no finite beta exists.
These statements use the realization and global-minimum identification in
`OrderTwoContinuity`; the linearization in reference Theorem 6.2 is separate.
-/

namespace KempfNess.OrderTwo

open Filter
open scoped Topology

theorem rootValue_le_div (D P Q : ℝ) (hD : 0 < D) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    rootValue D P Q ≤ Q / D := by
  obtain ⟨ht0, ht⟩ := rootValue_spec D P Q hD hP hQ
  have hs := Real.self_le_sinh_iff.mpr ht0
  have hh := tanh_nonneg ht0
  apply (le_div_iff₀ hD).mpr
  unfold rootFunction at ht
  nlinarith [mul_nonneg hP hh]

theorem rootValue_tendsto_atTop (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    Tendsto (fun D : ℝ => rootValue D P Q) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun D : ℝ => Q / D)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    exact (rootValue_spec D P Q hD hP hQ).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    exact rootValue_le_div D P Q hD hP hQ
  · exact tendsto_const_nhds.div_atTop tendsto_id

theorem stateTerm_le_sinh (D P Q : ℝ) (hD : 0 < D) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    D * Real.sinh (rootValue D P Q) ^ 2 ≤ Q * Real.sinh (rootValue D P Q) := by
  obtain ⟨ht0, ht⟩ := rootValue_spec D P Q hD hP hQ
  have hs := Real.sinh_nonneg_iff.mpr ht0
  have hh := tanh_nonneg ht0
  have he := mul_nonneg (mul_nonneg hP hh) hs
  unfold rootFunction at ht
  nlinarith

theorem stateTerm_tendsto_atTop (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    Tendsto (fun D : ℝ => D * Real.sinh (rootValue D P Q) ^ 2) atTop (𝓝 0) := by
  have hs : Tendsto (fun D : ℝ => Real.sinh (rootValue D P Q)) atTop (𝓝 0) := by
    simpa only [Real.sinh_zero] using
      Real.continuous_sinh.continuousAt.tendsto.comp (rootValue_tendsto_atTop P Q hP hQ)
  apply squeeze_zero' (g := fun D : ℝ => Q * Real.sinh (rootValue D P Q))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    exact mul_nonneg hD.le (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    exact stateTerm_le_sinh D P Q hD hP hQ
  · simpa only [mul_zero] using tendsto_const_nhds.mul hs

theorem energy_tendsto_atTop (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    Tendsto (fun D : ℝ => reducedEnergy D P Q (rootValue D P Q)) atTop (𝓝 (2 * P)) := by
  have ht := rootValue_tendsto_atTop P Q hP hQ
  have hs : Tendsto (fun D : ℝ => Real.sinh (rootValue D P Q)) atTop (𝓝 0) := by
    simpa only [Real.sinh_zero] using Real.continuous_sinh.continuousAt.tendsto.comp ht
  have hc : Tendsto (fun D : ℝ => Real.cosh (rootValue D P Q)) atTop (𝓝 1) := by
    simpa only [Real.cosh_zero] using Real.continuous_cosh.continuousAt.tendsto.comp ht
  have hport : Tendsto (fun D : ℝ => 2 * (P * Real.cosh (rootValue D P Q) -
      Q * Real.sinh (rootValue D P Q))) atTop (𝓝 (2 * (P * 1 - Q * 0))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.mul hc).sub (tendsto_const_nhds.mul hs))
  simpa only [reducedEnergy, mul_one, mul_zero, sub_zero, zero_add] using
    (stateTerm_tendsto_atTop P Q hP hQ).add hport

theorem port_floor (P Q h t : ℝ) (hP : 0 ≤ P) (_hQ : 0 ≤ Q) (hQP : Q ≤ P)
    (_hh : 0 ≤ h) (hid : P ^ 2 - Q ^ 2 = h ^ 2) (ht : 0 ≤ t) :
    h ≤ P * Real.cosh t - Q * Real.sinh t := by
  have hs := Real.sinh_nonneg_iff.mpr ht
  have hcs : 0 ≤ Real.cosh t - Real.sinh t := by
    rw [Real.cosh_sub_sinh]
    exact (Real.exp_pos _).le
  have hn : 0 ≤ P * Real.cosh t - Q * Real.sinh t := by
    have he : P * Real.cosh t - Q * Real.sinh t =
        P * (Real.cosh t - Real.sinh t) + (P - Q) * Real.sinh t := by ring
    rw [he]
    exact add_nonneg (mul_nonneg hP hcs) (mul_nonneg (sub_nonneg.mpr hQP) hs)
  have he : (P * Real.cosh t - Q * Real.sinh t) ^ 2 - h ^ 2 =
      (P * Real.sinh t - Q * Real.cosh t) ^ 2 := by
    linear_combination (P ^ 2 - Q ^ 2) * Real.cosh_sq_sub_sinh_sq t + hid
  nlinarith [sq_nonneg (P * Real.sinh t - Q * Real.cosh t)]

theorem energy_floor (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) :
    2 * ‖r₁ + r₂‖ ≤ reducedEnergy D (residueTotal r₁ r₂) (residueShear r₁ r₂)
      (rootValue D (residueTotal r₁ r₂) (residueShear r₁ r₂)) := by
  have ht := rootValue_spec D _ _ hD (residueTotal_nonneg r₁ r₂) (residueShear_nonneg r₁ r₂)
  have hf := port_floor _ _ _ _ (residueTotal_nonneg r₁ r₂) (residueShear_nonneg r₁ r₂)
    (residueShear_le_total r₁ r₂) (norm_nonneg _) (residue_sum_norm_sq r₁ r₂) ht.1
  unfold reducedEnergy
  nlinarith [mul_nonneg hD.le (sq_nonneg (Real.sinh (rootValue D
    (residueTotal r₁ r₂) (residueShear r₁ r₂))))]

theorem port_test_approximant (r₁ r₂ : ℂ) (a : ℝ) (ha : 2 * ‖r₁ + r₂‖ < a) :
    ∃ t : ℝ, 2 * (residueTotal r₁ r₂ * Real.cosh t -
      residueShear r₁ r₂ * Real.sinh t) < a := by
  by_cases hr : r₁ + r₂ = 0
  · have hh : ‖r₁ + r₂‖ = 0 := by rw [hr, norm_zero]
    have hQ : residueShear r₁ r₂ = residueTotal r₁ r₂ := by
      have hid := residue_sum_norm_sq r₁ r₂
      rw [hh] at hid
      nlinarith [residueTotal_nonneg r₁ r₂, residueShear_nonneg r₁ r₂]
    have he : Tendsto (fun t : ℝ => 2 * residueTotal r₁ r₂ * Real.exp (-t))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
    have ha0 : 0 < a := by simpa only [hh, mul_zero] using ha
    obtain ⟨t, ht⟩ := (he.eventually_lt_const ha0).exists
    refine ⟨t, ?_⟩
    rw [hQ]
    have heq : 2 * (residueTotal r₁ r₂ * Real.cosh t -
        residueTotal r₁ r₂ * Real.sinh t) =
        2 * residueTotal r₁ r₂ * Real.exp (-t) := by
      linear_combination 2 * residueTotal r₁ r₂ * Real.cosh_sub_sinh t
    rw [heq]
    exact ht
  · refine ⟨finiteBeta r₁ r₂, ?_⟩
    have he := auxiliary_energy_identity (finiteBeta_cosh r₁ r₂ hr)
      (finiteBeta_sinh r₁ r₂ hr) (finiteBeta r₁ r₂)
    simp only [sub_self, Real.cosh_zero, mul_one] at he
    rw [← he]
    exact ha

theorem energy_tendsto_zero_gap (r₁ r₂ : ℂ) :
    Tendsto (fun D : ℝ => reducedEnergy D (residueTotal r₁ r₂) (residueShear r₁ r₂)
      (rootValue D (residueTotal r₁ r₂) (residueShear r₁ r₂)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * ‖r₁ + r₂‖)) := by
  have hD : ∀ᶠ D : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < D := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hD] with D hDp
    exact ha.trans_le (energy_floor D hDp r₁ r₂)
  · intro a ha
    obtain ⟨t, ht⟩ := port_test_approximant r₁ r₂ a ha
    have hc : ContinuousAt (fun D : ℝ => reducedEnergy D (residueTotal r₁ r₂)
        (residueShear r₁ r₂) t) 0 :=
      (continuousAt_id.mul continuousAt_const).add continuousAt_const
    have htest : Tendsto (fun D : ℝ => reducedEnergy D (residueTotal r₁ r₂)
        (residueShear r₁ r₂) t) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (2 * (residueTotal r₁ r₂ * Real.cosh t - residueShear r₁ r₂ * Real.sinh t))) := by
      simpa only [reducedEnergy, zero_mul, zero_add] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hD, htest.eventually_lt_const ht] with D hDp hupper
    have hroot := (rootValue_spec D _ _ hDp (residueTotal_nonneg r₁ r₂)
      (residueShear_nonneg r₁ r₂)).2
    exact (root_global_minimum hDp (residueTotal_nonneg r₁ r₂) hroot t).trans_lt hupper

theorem minimumEnergyData_excess (l₁ l₂ r₁ r₂ : ℂ) :
    minimumEnergyData l₁ l₂ r₁ r₂ - (‖l₁‖ ^ 2 + ‖l₂‖ ^ 2) =
      reducedEnergy (poleGap l₁ l₂) (residueTotal r₁ r₂) (residueShear r₁ r₂)
        (rootValue (poleGap l₁ l₂) (residueTotal r₁ r₂) (residueShear r₁ r₂)) := by
  unfold minimumEnergyData dataRoot
  ring

theorem dataRoot_tendsto_large_gap {α : Type*} {f : Filter α}
    (l₁ l₂ : α → ℂ) (r₁ r₂ : ℂ)
    (hgap : Tendsto (fun y => poleGap (l₁ y) (l₂ y)) f atTop) :
    Tendsto (fun y => dataRoot (l₁ y) (l₂ y) r₁ r₂) f (𝓝 0) :=
  (rootValue_tendsto_atTop _ _ (residueTotal_nonneg r₁ r₂)
    (residueShear_nonneg r₁ r₂)).comp hgap

theorem minimumEnergyData_tendsto_large_gap {α : Type*} {f : Filter α}
    (l₁ l₂ : α → ℂ) (r₁ r₂ : ℂ)
    (hgap : Tendsto (fun y => poleGap (l₁ y) (l₂ y)) f atTop) :
    Tendsto (fun y => minimumEnergyData (l₁ y) (l₂ y) r₁ r₂ -
      (‖l₁ y‖ ^ 2 + ‖l₂ y‖ ^ 2)) f (𝓝 (2 * residueTotal r₁ r₂)) := by
  simp_rw [minimumEnergyData_excess]
  exact (energy_tendsto_atTop _ _ (residueTotal_nonneg r₁ r₂)
    (residueShear_nonneg r₁ r₂)).comp hgap

theorem minimumEnergyData_tendsto_zero_gap {α : Type*} {f : Filter α}
    (l₁ l₂ : α → ℂ) (r₁ r₂ : ℂ)
    (hgap : Tendsto (fun y => poleGap (l₁ y) (l₂ y)) f (nhdsWithin 0 (Set.Ioi 0))) :
    Tendsto (fun y => minimumEnergyData (l₁ y) (l₂ y) r₁ r₂ -
      (‖l₁ y‖ ^ 2 + ‖l₂ y‖ ^ 2)) f (𝓝 (2 * ‖r₁ + r₂‖)) := by
  simp_rw [minimumEnergyData_excess]
  exact (energy_tendsto_zero_gap r₁ r₂).comp hgap

theorem dataRoot_common_phase (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hθ : Complex.arg (r₁ * star r₂) = 0) : dataRoot l₁ l₂ r₁ r₂ = 0 := by
  have hQ : residueShear r₁ r₂ = 0 := by
    rw [residueShear, hθ]
    norm_num
  exact zero_shear_root _ (poleGap_pos hl) r₁ r₂ _ hQ (dataRoot_spec l₁ l₂ r₁ r₂ hl).2

theorem minimumEnergyData_common_phase (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hθ : Complex.arg (r₁ * star r₂) = 0) :
    minimumEnergyData l₁ l₂ r₁ r₂ =
      ‖l₁‖ ^ 2 + ‖l₂‖ ^ 2 + 2 * residueTotal r₁ r₂ := by
  simp [minimumEnergyData, dataRoot_common_phase l₁ l₂ r₁ r₂ hl hθ, reducedEnergy]

theorem large_pole_separation {α : Type*} {f : Filter α}
    (l₁ l₂ : α → ℂ) (r₁ r₂ : ℂ)
    (hsep : Tendsto (fun y => ‖l₁ y - l₂ y‖) f atTop) :
    Tendsto (fun y => dataRoot (l₁ y) (l₂ y) r₁ r₂) f (𝓝 0) ∧
      Tendsto (fun y => minimumEnergyData (l₁ y) (l₂ y) r₁ r₂ -
        (‖l₁ y‖ ^ 2 + ‖l₂ y‖ ^ 2)) f (𝓝 (2 * residueTotal r₁ r₂)) := by
  have hgap : Tendsto (fun y => poleGap (l₁ y) (l₂ y)) f atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hsep
  exact ⟨dataRoot_tendsto_large_gap l₁ l₂ r₁ r₂ hgap,
    minimumEnergyData_tendsto_large_gap l₁ l₂ r₁ r₂ hgap⟩

theorem small_pole_separation {α : Type*} {f : Filter α}
    (l₁ l₂ : α → ℂ) (r₁ r₂ : ℂ)
    (hsep : Tendsto (fun y => ‖l₁ y - l₂ y‖) f (𝓝 0))
    (hl : ∀ᶠ y in f, l₁ y ≠ l₂ y) :
    Tendsto (fun y => minimumEnergyData (l₁ y) (l₂ y) r₁ r₂ -
      (‖l₁ y‖ ^ 2 + ‖l₂ y‖ ^ 2)) f (𝓝 (2 * ‖r₁ + r₂‖)) := by
  have hzero : Tendsto (fun y => poleGap (l₁ y) (l₂ y)) f (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hsep.pow 2
  have hgap : Tendsto (fun y => poleGap (l₁ y) (l₂ y)) f (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hl.mono (fun _ hy => poleGap_pos hy)⟩
  exact minimumEnergyData_tendsto_zero_gap l₁ l₂ r₁ r₂ hgap

end KempfNess.OrderTwo
