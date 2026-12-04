import KempfNess.Learning
import Mathlib.Tactic.Module

/-!
# The exact moment defect of a finite Euler step

The continuous-time conservation theorem removes the linear term, not the
quadratic term, from a finite update. For a gauge-invariant real loss the
moment defect is exactly the squared step size times the moment of its
Frobenius gradient. This gives a necessary and sufficient condition for a
nonzero Euler step from a balanced point to remain balanced.
-/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable def eulerStep {n m p : ℕ} (v G : KempfNess.Realization n m p) (η : ℝ) :
    KempfNess.Realization n m p := v.add (G.smul (-(η : ℂ)))

theorem eulerStep_coordinates {n m p : ℕ} (v G : KempfNess.Realization n m p) (η : ℝ) :
    (eulerStep v G η).coordinates = v.coordinates - η • G.coordinates := by
  simp [eulerStep, add, smul, coordinates, sub_eq_add_neg]

theorem eulerStep_zero {n m p : ℕ} (v G : KempfNess.Realization n m p) : eulerStep v G 0 = v := by
  cases v
  simp [eulerStep, add, smul]

theorem moment_add_smul_real {n m p : ℕ} (v w : KempfNess.Realization n m p) (t : ℝ) :
    (v.add (w.smul (t : ℂ))).moment =
      v.moment + (t : ℂ) • v.momentVariation w + ((t : ℂ) ^ 2) • w.moment := by
  simp only [moment, add, smul, momentVariation_formula, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
    smul_smul]
  module

theorem eulerStep_moment_of_horizontal {n m p : ℕ} (v G : KempfNess.Realization n m p)
    (hG : v.orbitAdjoint G = 0) (η : ℝ) :
    (eulerStep v G η).moment = v.moment + ((η : ℂ) ^ 2) • G.moment := by
  have hv : v.momentVariation G = 0 := by
    simp only [momentVariation, hG, Matrix.conjTranspose_zero, add_zero]
  have h := moment_add_smul_real v G (-η)
  simpa only [Complex.ofReal_neg, hv, smul_zero, add_zero, neg_sq, eulerStep] using h

theorem invariant_gradient_eulerStep_moment {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : KempfNess.Realization n m p)
    (hG : IsFrobeniusGradient L v G) (η : ℝ) :
    (eulerStep v G η).moment = v.moment + ((η : ℂ) ^ 2) • G.moment :=
  eulerStep_moment_of_horizontal v G (invariant_gradient_orbitAdjoint_zero L hL v G hG) η

theorem invariant_gradient_eulerStep_balanced_iff {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : KempfNess.Realization n m p)
    (hv : v.MomentZero) (hG : IsFrobeniusGradient L v G) (η : ℝ) (hη : η ≠ 0) :
    (eulerStep v G η).MomentZero ↔ G.MomentZero := by
  change (eulerStep v G η).moment = 0 ↔ G.moment = 0
  rw [invariant_gradient_eulerStep_moment L hL v G hG η, hv, zero_add]
  have hs : (η : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη)
  exact smul_eq_zero.trans (or_iff_right hs)

end KempfNess.Realization
