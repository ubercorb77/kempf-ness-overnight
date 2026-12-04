import KempfNess.OrderTwo
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Connecting the scalar equation to pole and residue data

The definitions here are those in `RESULTS.md:61-62`. In particular the explicit
opposite-residue counterexample uses nonzero residues `1` and `-1`; any distinct
poles, for example `0` and `1`, satisfy the source's remaining hypotheses.
-/

namespace KempfNess.OrderTwo

noncomputable def poleGap (l₁ l₂ : ℂ) : ℝ := ‖l₁ - l₂‖ ^ 2

noncomputable def residueTotal (r₁ r₂ : ℂ) : ℝ := ‖r₁‖ + ‖r₂‖

noncomputable def residueShear (r₁ r₂ : ℂ) : ℝ :=
  2 * Real.sqrt (‖r₁‖ * ‖r₂‖) * |Real.sin (Complex.arg (r₁ * star r₂) / 2)|

theorem poleGap_pos {l₁ l₂ : ℂ} (h : l₁ ≠ l₂) : 0 < poleGap l₁ l₂ :=
  pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2

theorem residueTotal_nonneg (r₁ r₂ : ℂ) : 0 ≤ residueTotal r₁ r₂ :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem residueShear_nonneg (r₁ r₂ : ℂ) : 0 ≤ residueShear r₁ r₂ := by
  unfold residueShear
  positivity

theorem residueShear_le_total (r₁ r₂ : ℂ) : residueShear r₁ r₂ ≤ residueTotal r₁ r₂ := by
  have hs := mul_le_mul_of_nonneg_left
    (Real.abs_sin_le_one (Complex.arg (r₁ * star r₂) / 2))
    (show 0 ≤ 2 * Real.sqrt (‖r₁‖ * ‖r₂‖) by positivity)
  have ha := Real.sq_sqrt (norm_nonneg r₁)
  have hb := Real.sq_sqrt (norm_nonneg r₂)
  rw [Real.sqrt_mul (norm_nonneg r₁)] at hs
  unfold residueShear residueTotal
  rw [Real.sqrt_mul (norm_nonneg r₁)]
  nlinarith [sq_nonneg (Real.sqrt ‖r₁‖ - Real.sqrt ‖r₂‖)]

theorem existsUnique_root_from_data (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂) :
    ∃! t : ℝ, 0 ≤ t ∧
      rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂ :=
  existsUnique_root (poleGap_pos hl) (residueTotal_nonneg r₁ r₂)
    (residueShear_nonneg r₁ r₂)

@[simp] theorem opposite_residues_total : residueTotal 1 (-1) = 2 := by
  norm_num [residueTotal]

@[simp] theorem opposite_residues_shear : residueShear 1 (-1) = 2 := by
  norm_num [residueShear, Complex.arg_neg_one]

theorem opposite_residues_no_finite_beta :
    ¬ ∃ beta : ℝ, Real.tanh beta = residueShear 1 (-1) / residueTotal 1 (-1) := by
  simpa using no_finite_beta_at_opposite_residues

end KempfNess.OrderTwo
