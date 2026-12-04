import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The order-two scalar balancing equation

Source: `RESULTS.md:61-87`. These statements cover the scalar equation, including
`Q = P` (opposite residues), without introducing a finite auxiliary `beta`.
Identification with a globally minimizing realization is a separate obligation.
-/

namespace KempfNess.OrderTwo

noncomputable def rootFunction (D P t : ℝ) : ℝ :=
  D * Real.sinh t + P * Real.tanh t

theorem tanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have h := Real.sinh_pos_iff.mpr (sub_pos.mpr hab)
  rw [Real.sinh_sub] at h
  nlinarith

theorem tanh_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  simpa only [Real.tanh_zero] using tanh_strictMono.monotone ht

theorem continuous_rootFunction (D P : ℝ) : Continuous (rootFunction D P) := by
  unfold rootFunction
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  exact (continuous_const.mul Real.continuous_sinh).add
    (continuous_const.mul (Real.continuous_sinh.div Real.continuous_cosh
      (fun t => ne_of_gt (Real.cosh_pos t))))

theorem rootFunction_strictMono {D P : ℝ} (hD : 0 < D) (hP : 0 ≤ P) :
    StrictMono (rootFunction D P) := by
  intro a b hab
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (Real.sinh_strictMono hab) hD)
    (mul_le_mul_of_nonneg_left (tanh_strictMono hab).le hP)

@[simp] theorem rootFunction_zero (D P : ℝ) : rootFunction D P 0 = 0 := by
  simp [rootFunction]

/-- The root exists and is unique even at `Q = P`; no finite `beta` is needed. -/
theorem existsUnique_root {D P Q : ℝ} (hD : 0 < D) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    ∃! t : ℝ, 0 ≤ t ∧ rootFunction D P t = Q := by
  have hu : 0 ≤ Q / D := div_nonneg hQ hD.le
  have hs := mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr hu) hD.le
  have hc : D * (Q / D) = Q := by field_simp
  rw [hc] at hs
  have hb : Q ≤ rootFunction D P (Q / D) := by
    have ht := mul_nonneg hP (tanh_nonneg hu)
    unfold rootFunction
    linarith
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu
    (continuous_rootFunction D P).continuousOn
    (show Q ∈ Set.Icc (rootFunction D P 0) (rootFunction D P (Q / D)) from
      ⟨by simpa only [rootFunction_zero] using hQ, hb⟩)
  refine ⟨t, ⟨ht.1, he⟩, ?_⟩
  intro s hs
  exact (rootFunction_strictMono hD hP).injective (hs.2.trans he.symm)

theorem root_zero_iff {D P t : ℝ} (hD : 0 < D) (hP : 0 ≤ P) :
    rootFunction D P t = 0 ↔ t = 0 := by
  constructor
  · intro h
    apply (rootFunction_strictMono hD hP).injective
    simpa only [rootFunction_zero] using h
  · rintro rfl
    exact rootFunction_zero D P

theorem root_le_finite_beta {D P Q t beta : ℝ}
    (hD : 0 < D) (hP : 0 < P) (hbeta : 0 ≤ beta)
    (he : Real.tanh beta = Q / P) (ht : rootFunction D P t = Q) : t ≤ beta := by
  apply (rootFunction_strictMono hD hP.le).le_iff_le.mp
  rw [ht]
  have hc : P * Real.tanh beta = Q := by rw [he]; field_simp
  have hs := mul_nonneg hD.le (Real.sinh_nonneg_iff.mpr hbeta)
  unfold rootFunction
  linarith

theorem tanh_lt_one (t : ℝ) : Real.tanh t < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t)]
  have h := Real.exp_pos (-t)
  have he := Real.cosh_sub_sinh t
  linarith

/-- The source's finite-beta definition has no solution at opposite residues. -/
theorem no_finite_beta_at_opposite_residues : ¬ ∃ beta : ℝ, Real.tanh beta = 1 := by
  rintro ⟨beta, h⟩
  exact (ne_of_lt (tanh_lt_one beta)) h

theorem quartic_identity (D P Q t : ℝ) :
    D * (Real.exp t) ^ 4 + 2 * (P - Q) * (Real.exp t) ^ 3 -
      2 * (P + Q) * Real.exp t - D =
    (2 * Real.exp t * ((Real.exp t) ^ 2 + 1)) * (rootFunction D P t - Q) := by
  rw [rootFunction, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    Real.exp_neg]
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hs : Real.exp t + (Real.exp t)⁻¹ ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos t) (inv_pos.mpr (Real.exp_pos t)))
  field_simp [he, hs]
  ring

theorem root_iff_quartic (D P Q t : ℝ) :
    rootFunction D P t = Q ↔
    D * (Real.exp t) ^ 4 + 2 * (P - Q) * (Real.exp t) ^ 3 -
      2 * (P + Q) * Real.exp t - D = 0 := by
  have hn : 2 * Real.exp t * ((Real.exp t) ^ 2 + 1) ≠ 0 := by positivity
  rw [quartic_identity, mul_eq_zero]
  simp only [hn, false_or, sub_eq_zero]

noncomputable def reducedEnergy (D P Q t : ℝ) : ℝ :=
  D * (Real.sinh t) ^ 2 + 2 * (P * Real.cosh t - Q * Real.sinh t)

theorem hasDerivAt_reducedEnergy (D P Q t : ℝ) :
    HasDerivAt (reducedEnergy D P Q)
      (2 * Real.cosh t * (rootFunction D P t - Q)) t := by
  have hd := (((Real.hasDerivAt_sinh t).pow 2).const_mul D).add
    ((((Real.hasDerivAt_cosh t).const_mul P).sub
      ((Real.hasDerivAt_sinh t).const_mul Q)).const_mul 2)
  convert hd using 1
  simp only [rootFunction, Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.cosh_pos t)]
  ring

theorem reducedEnergy_strictAntiOn_left {D P Q t : ℝ}
    (hD : 0 < D) (hP : 0 ≤ P) (ht : rootFunction D P t = Q) :
    StrictAntiOn (reducedEnergy D P Q) (Set.Iic t) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic t)
    (fun x _ => (hasDerivAt_reducedEnergy D P Q x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [(hasDerivAt_reducedEnergy D P Q x).deriv]
  apply mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.cosh_pos x))
  rw [← ht]
  exact sub_neg.mpr (rootFunction_strictMono hD hP hx)

theorem reducedEnergy_strictMonoOn_right {D P Q t : ℝ}
    (hD : 0 < D) (hP : 0 ≤ P) (ht : rootFunction D P t = Q) :
    StrictMonoOn (reducedEnergy D P Q) (Set.Ici t) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici t)
    (fun x _ => (hasDerivAt_reducedEnergy D P Q x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_reducedEnergy D P Q x).deriv]
  apply mul_pos (mul_pos (by norm_num) (Real.cosh_pos x))
  rw [← ht]
  exact sub_pos.mpr (rootFunction_strictMono hD hP hx)

theorem root_strict_global_minimum {D P Q t : ℝ}
    (hD : 0 < D) (hP : 0 ≤ P) (ht : rootFunction D P t = Q)
    {s : ℝ} (hs : s ≠ t) : reducedEnergy D P Q t < reducedEnergy D P Q s := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact reducedEnergy_strictAntiOn_left hD hP ht
      (Set.mem_Iic.mpr h.le) (Set.mem_Iic.mpr le_rfl) h
  · exact reducedEnergy_strictMonoOn_right hD hP ht
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h

theorem root_global_minimum {D P Q t : ℝ}
    (hD : 0 < D) (hP : 0 ≤ P) (ht : rootFunction D P t = Q) (s : ℝ) :
    reducedEnergy D P Q t ≤ reducedEnergy D P Q s := by
  by_cases hs : s = t
  · subst s
    exact le_rfl
  · exact (root_strict_global_minimum hD hP ht hs).le

theorem auxiliary_energy_identity {P Q h beta : ℝ}
    (hP : h * Real.cosh beta = P) (hQ : h * Real.sinh beta = Q) (t : ℝ) :
    h * Real.cosh (beta - t) = P * Real.cosh t - Q * Real.sinh t := by
  rw [Real.cosh_sub, mul_sub, ← mul_assoc, ← mul_assoc, hP, hQ]

end KempfNess.OrderTwo
