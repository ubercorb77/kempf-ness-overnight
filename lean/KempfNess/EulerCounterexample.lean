import KempfNess.RealMarkovLoss
import KempfNess.EulerMoment
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Loss-decreasing Euler steps need not preserve balance

An exact two-state SISO example separates the checked continuous-time
gradient theorem from a finite-step extrapolation. The loss is the real
part of the second Markov coefficient. Its actual Frechet gradient is
proved below. Every real Euler step remains minimal, but every nonzero
step is unbalanced. All positive step sizes at most one decrease the loss.
-/

namespace KempfNess.EulerCounterexample

open Matrix Realization
open scoped Matrix.Norms.Elementwise

def system : KempfNess.Realization 2 1 1 :=
  ⟨!![Complex.I, 0; 0, 1], !![1; 1], !![1, 1]⟩

def gradient : KempfNess.Realization 2 1 1 :=
  ⟨!![1, 1; 1, 1], !![-Complex.I; 1], !![-Complex.I, 1]⟩

noncomputable def loss : Ambient 2 1 1 → ℝ := realMarkovLoss 1 0 0

theorem loss_contDiff : ContDiff ℝ ⊤ loss := realMarkovLoss_contDiff 2 1 1 1 0 0

theorem loss_gaugeInvariant : GaugeInvariant loss := realMarkovLoss_gaugeInvariant 1 0 0

theorem gradient_pairing (w : KempfNess.Realization 2 1 1) :
    system.markovVariation w 1 0 0 = gradient.frobenius w := by
  norm_num [markovVariation, powerVariation, system, gradient, Realization.frobenius,
    KempfNess.frobenius, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

theorem gradient_isFrobeniusGradient : IsFrobeniusGradient loss system gradient := by
  refine ⟨loss_contDiff.differentiable (by simp) system.coordinates, ?_⟩
  intro w
  rw [show loss = realMarkovLoss (n := 2) 1 0 0 from rfl,
    realMarkovLoss_fderiv_apply, gradient_pairing]

theorem system_balanced : system.MomentZero := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [moment, system, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem gradient_moment : gradient.moment = !![0, -2 * Complex.I; 2 * Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [moment, gradient, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring

theorem step_moment (η : ℝ) :
    (eulerStep system gradient η).moment =
      ((η : ℂ) ^ 2) • (!![0, -2 * Complex.I; 2 * Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [invariant_gradient_eulerStep_moment loss loss_gaugeInvariant system gradient
    gradient_isFrobeniusGradient η, system_balanced, zero_add, gradient_moment]

theorem step_not_balanced (η : ℝ) (hη : η ≠ 0) :
    ¬ (eulerStep system gradient η).MomentZero := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  rw [step_moment] at he
  have hs : (η : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη)
  have hi : (-2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact (mul_ne_zero hs hi) he

noncomputable def reachWitness : Fin 2 → (ℕ × Fin 1) →₀ ℂ := by
  classical
  exact ![Finsupp.single (0, 0) 1, Finsupp.single (1, 0) 1]

theorem step_reachFrame_det_im (η : ℝ) :
    ((eulerStep system gradient η).reachFrame reachWitness).det.im = -1 + 2 * η - 3 * η ^ 2 := by
  norm_num [Matrix.det_fin_two, reachFrame, reachWitness, reachMap_single, reachableColumn,
    eulerStep, Realization.add, Realization.smul, system, gradient, Matrix.mul_apply,
    Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  ring

theorem step_controllable (η : ℝ) : (eulerStep system gradient η).Controllable := by
  apply controllable_of_reachFrame_det_ne_zero _ reachWitness
  intro he
  have hi := congrArg Complex.im he
  rw [step_reachFrame_det_im] at hi
  norm_num at hi
  nlinarith [sq_nonneg (3 * η - 1)]

theorem step_transpose (η : ℝ) :
    (eulerStep system gradient η).transpose = eulerStep system gradient η := by
  apply (coordinateEquiv 2 1 1).injective
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [coordinateEquiv, coordinates, Realization.transpose, eulerStep, Realization.add,
      Realization.smul, system, gradient, Matrix.transpose_apply]

theorem step_minimal (η : ℝ) : (eulerStep system gradient η).Minimal := by
  refine ⟨step_controllable η, ?_⟩
  have h := (controllable_iff_transpose_observable _).mp (step_controllable η)
  rwa [step_transpose] at h

theorem system_minimal : system.Minimal := by
  simpa only [eulerStep_zero] using step_minimal 0

theorem step_loss (η : ℝ) : loss (eulerStep system gradient η).coordinates = 1 - 8 * η + 5 * η ^ 2 := by
  change ((eulerStep system gradient η).markov 1 0 0).re = _
  norm_num [markov, eulerStep, Realization.add, Realization.smul, system, gradient,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  ring

theorem system_loss : loss system.coordinates = 1 := by
  simpa only [eulerStep_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero] using step_loss 0

theorem step_decreases_loss (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    loss (eulerStep system gradient η).coordinates < loss system.coordinates := by
  rw [step_loss, system_loss]
  nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le]

theorem arbitrarily_small_unbalanced_steps (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ (eulerStep system gradient η).Minimal ∧
      ¬ (eulerStep system gradient η).MomentZero ∧
      loss (eulerStep system gradient η).coordinates < loss system.coordinates := by
  let η := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have he : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  exact ⟨η, hη, he, step_minimal η, step_not_balanced η hη.ne', step_decreases_loss η hη hη1⟩

theorem finite_step_balance_counterexample :
    ∃ (L : Ambient 2 1 1 → ℝ) (v G : KempfNess.Realization 2 1 1),
      ContDiff ℝ ⊤ L ∧ GaugeInvariant L ∧ v.Minimal ∧ v.MomentZero ∧
      IsFrobeniusGradient L v G ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        (eulerStep v G η).Minimal ∧ ¬ (eulerStep v G η).MomentZero ∧
          L (eulerStep v G η).coordinates < L v.coordinates :=
  ⟨loss, system, gradient, loss_contDiff, loss_gaugeInvariant, system_minimal, system_balanced,
    gradient_isFrobeniusGradient, fun η hη hη1 =>
      ⟨step_minimal η, step_not_balanced η hη.ne', step_decreases_loss η hη hη1⟩⟩

end KempfNess.EulerCounterexample
