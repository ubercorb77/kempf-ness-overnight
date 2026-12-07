import KempfNess.SquaredMarkovLoss
import KempfNess.AmbientLossGradient
import KempfNess.EulerMoment
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Actual gradients at gauge-equivalent MIMO representatives

The two-state, two-input, two-output witness has an explicit balancing gauge.
Every displayed gradient is checked against the actual squared Markov derivative.
This is a MIMO mathematical counterexample, not a SISO benchmark result.
-/

namespace KempfNess.UnbalancedGradient

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def identityPorts (A : Matrix (Fin 2) (Fin 2) ℂ) :
    KempfNess.Realization 2 2 2 := ⟨A, 1, 1⟩

noncomputable def start : KempfNess.Realization 2 2 2 := identityPorts 0

noncomputable def current (c : ℝ) : KempfNess.Realization 2 2 2 :=
  identityPorts !![0, -(c : ℂ); 0, 0]

noncomputable def balanced (c : ℝ) : KempfNess.Realization 2 2 2 :=
  ⟨!![0, -(c : ℂ) / 4; 0, 0], !![1 / 2, 0; 0, 2], !![2, 0; 0, 1 / 2]⟩

noncomputable def startGradient (c : ℝ) : KempfNess.Realization 2 2 2 :=
  ⟨!![0, 2 * ((c : ℂ) + 1); 0, 0], 0, 0⟩

noncomputable def currentGradient (c : ℝ) : KempfNess.Realization 2 2 2 :=
  ⟨!![0, 2; 0, 0], !![0, 0; 0, -2 * (c : ℂ)], !![-2 * (c : ℂ), 0; 0, 0]⟩

noncomputable def balancedGradient (c : ℝ) : KempfNess.Realization 2 2 2 :=
  ⟨!![0, 8; 0, 0], !![0, 0; 0, -(c : ℂ)], !![-(c : ℂ), 0; 0, 0]⟩

noncomputable def loss (c : ℝ) : Ambient 2 2 2 → ℝ :=
  squaredMarkovLoss 1 0 1 (-((c : ℂ) + 1))

noncomputable def reachWitness : Fin 2 → (ℕ × Fin 2) →₀ ℂ :=
  fun j => Finsupp.single (0, j) 1

theorem identityPorts_minimal (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (identityPorts A).Minimal := by
  constructor
  · apply controllable_of_reachFrame_det_ne_zero _ reachWitness
    have he : (identityPorts A).reachFrame reachWitness = 1 := by
      ext i j
      simp [reachFrame, reachWitness, reachMap_single, reachableColumn, identityPorts]
    rw [he, Matrix.det_one]
    exact one_ne_zero
  · intro x hx
    simpa [identityPorts] using hx 0

theorem start_balanced : start.MomentZero := by
  ext i j
  simp [moment, start, identityPorts]

noncomputable def balancingGauge : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![1 / 2, 0; 0, 2]
  inv := !![2, 0; 0, 1 / 2]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]

theorem balanced_eq_gauge (c : ℝ) : balanced c = gauge balancingGauge (current c) := by
  apply (coordinateEquiv 2 2 2).injective
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [coordinateEquiv, coordinates, Realization.gauge, conjugate, balancingGauge, current, balanced,
      identityPorts, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]
  ring

theorem balanced_minimal (c : ℝ) : (balanced c).Minimal := by
  rw [balanced_eq_gauge]
  exact minimal_gauge _ (identityPorts_minimal _) balancingGauge

theorem balanced_moment (c : ℝ) (hc : c ^ 2 = 60) : (balanced c).MomentZero := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [moment, balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, map_ofNat, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem start_gradient (c : ℝ) : IsFrobeniusGradient (loss c) start (startGradient c) := by
  refine ⟨(squaredMarkovLoss_contDiff 2 2 2 1 0 1 _).differentiable (by simp) _, ?_⟩
  intro w
  rw [loss, squaredMarkovLoss_fderiv_apply]
  norm_num [markov, markovVariation, powerVariation, start, identityPorts, startGradient,
    Realization.frobenius, KempfNess.frobenius, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

theorem current_gradient (c : ℝ) :
    IsFrobeniusGradient (loss c) (current c) (currentGradient c) := by
  refine ⟨(squaredMarkovLoss_contDiff 2 2 2 1 0 1 _).differentiable (by simp) _, ?_⟩
  intro w
  rw [loss, squaredMarkovLoss_fderiv_apply]
  norm_num [markov, markovVariation, powerVariation, current, identityPorts, currentGradient,
    Realization.frobenius, KempfNess.frobenius, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

theorem balanced_gradient (c : ℝ) :
    IsFrobeniusGradient (loss c) (balanced c) (balancedGradient c) := by
  refine ⟨(squaredMarkovLoss_contDiff 2 2 2 1 0 1 _).differentiable (by simp) _, ?_⟩
  intro w
  rw [loss, squaredMarkovLoss_fderiv_apply]
  norm_num [markov, markovVariation, powerVariation, balanced, balancedGradient,
    Realization.frobenius, KempfNess.frobenius, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

theorem current_markov_zero (c : ℝ) :
    (current c).markovVariation (currentGradient c) 0 0 0 = -2 * (c : ℂ) := by
  norm_num [markovVariation, powerVariation, current, identityPorts, currentGradient,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]

theorem balanced_markov_zero (c : ℝ) :
    (balanced c).markovVariation (balancedGradient c) 0 0 0 = -(c : ℂ) / 2 := by
  norm_num [markovVariation, powerVariation, balanced, balancedGradient,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]
  ring

theorem current_markov_one (c : ℝ) :
    (current c).markovVariation (currentGradient c) 1 0 1 = 2 + 4 * (c : ℂ) ^ 2 := by
  norm_num [markovVariation, powerVariation, current, identityPorts, currentGradient,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]
  ring

theorem balanced_markov_one (c : ℝ) :
    (balanced c).markovVariation (balancedGradient c) 1 0 1 = 32 + (c : ℂ) ^ 2 := by
  norm_num [markovVariation, powerVariation, balanced, balancedGradient,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]
  ring

end KempfNess.UnbalancedGradient
