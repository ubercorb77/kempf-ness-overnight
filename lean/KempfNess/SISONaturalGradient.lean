import KempfNess.SISOQuotientGradient
import KempfNess.TransposeGradients

/-!
The exact dense source direction refutes a universal finite-training reading.
The source stores a Wirtinger half-gradient: a step of 1/32 gives the checked
real-gradient step of 1/64. The universal SISO assertion quantifies the routine's
arbitrary horizon. The witness has N=2,K=4; the benchmark harness uses K=4N.
No behavior of a particular benchmark seed is inferred.
-/

namespace KempfNess.SISOTraining

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def sourceDirection (v : KempfNess.Realization 2 1 1) : KempfNess.Realization 2 1 1 :=
  DenseMarkov.sourceGradient v (fun k => v.markov k 0 0 - target k) 4

theorem sourceDirection_eq_half (v G : KempfNess.Realization 2 1 1)
    (hG : IsFrobeniusGradient loss v G) : sourceDirection v = G.smul (1 / 2) := by
  have he := (DenseMarkov.sourceGradient_is_halfGradient v target 4).unique hG
  apply (coordinateEquiv 2 1 1).injective
  have hc := congrArg (fun w : KempfNess.Realization 2 1 1 => (1 / 2 : ℂ) • w.coordinates) he
  change (1 / 2 : ℂ) • ((2 : ℂ) • (sourceDirection v).coordinates) =
    (1 / 2 : ℂ) • G.coordinates at hc
  simpa only [smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using hc

theorem source_first_step : eulerStep start (sourceDirection start) (1 / 32) = current := by
  rw [sourceDirection_eq_half start startGradient start_gradient]
  rw [← first_step]
  apply (coordinateEquiv 2 1 1).injective
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [coordinateEquiv, coordinates, eulerStep, Realization.add, Realization.smul,
      start, startGradient, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem source_current_twice_coordinates :
    (2 : ℝ) • (sourceDirection current).coordinates = currentGradient.coordinates := by
  rw [sourceDirection_eq_half current currentGradient current_gradient]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Realization.smul, coordinates, currentGradient, Complex.real_smul,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem source_current_quotient_not_collinear (a : ℝ) :
    quotientDerivative currentPoint (sourceDirection current).coordinates ≠
      a • quotientGradient quotientLoss (transferQuotientMk currentPoint) := by
  intro h
  have he := congrArg ((quotientDerivative currentPoint).restrictScalars ℝ)
    source_current_twice_coordinates
  change (quotientDerivative currentPoint).restrictScalars ℝ
    ((2 : ℝ) • (sourceDirection current).coordinates) = _ at he
  rw [map_smul] at he
  change (2 : ℝ) • quotientDerivative currentPoint (sourceDirection current).coordinates = _ at he
  rw [h, smul_smul] at he
  exact current_quotient_not_collinear (2 * a) he.symm

def SISOSourceEulerGradientClaim : Prop :=
  ∀ (n K : ℕ) (h : ℕ → ℂ) (v : BalancedLocus n 1 1) (η : ℝ),
    0 < η → η < 1 / 2 →
    ∀ w : MinimalLocus n 1 1,
      w.val = (eulerStep (balancedRealization v)
        (DenseMarkov.sourceGradient (balancedRealization v)
          (fun k => (balancedRealization v).markov k 0 0 - h k) K) η).coordinates →
      markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => h k) w.val <
        markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => h k) v.val →
      ∃ a : ℝ, quotientDerivative w
        (DenseMarkov.sourceGradient (minimalRealization w)
          (fun k => (minimalRealization w).markov k 0 0 - h k) K).coordinates =
        a • quotientGradient
          (quotientMarkovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => h k))
          (transferQuotientMk w)

theorem siso_source_euler_gradient_claim_false : ¬ SISOSourceEulerGradientClaim := by
  intro h
  obtain ⟨a, ha⟩ := h 2 4 target startPoint (1 / 32) (by norm_num) (by norm_num)
    currentPoint (congrArg coordinates source_first_step.symm) first_step_decreases
  exact source_current_quotient_not_collinear a ha

end KempfNess.SISOTraining
