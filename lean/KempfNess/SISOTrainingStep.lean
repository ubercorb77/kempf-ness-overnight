import KempfNess.SISOTrainingGradient
import KempfNess.EulerMoment

/-!
A balanced minimal start takes a positive loss-decreasing Euler step to an
unbalanced minimal representative. An explicit invertible gauge balances it.
Minimality, the gauge identity and the full fitting-loss values are checked.
-/

namespace KempfNess.SISOTraining

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem start_balanced : start.MomentZero := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [moment, start, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_balanced : balanced.MomentZero := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [moment, balanced, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Complex.mul_re, Complex.mul_im, map_ofNat]

noncomputable def reachWitness : Fin 2 → (ℕ × Fin 1) →₀ ℂ :=
  ![Finsupp.single (0, 0) 1, Finsupp.single (1, 0) 1]

theorem start_reach_det : (start.reachFrame reachWitness).det.im = -7 / 288 := by
  norm_num [Matrix.det_fin_two, reachFrame, reachWitness, reachMap_single, reachableColumn,
    start, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_reach_det : (current.reachFrame reachWitness).det.im = 7 / 729 := by
  norm_num [Matrix.det_fin_two, reachFrame, reachWitness, reachMap_single, reachableColumn,
    current, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.mul_re, Complex.mul_im, map_ofNat]

theorem start_minimal : start.Minimal := by
  have hc : start.Controllable := by
    apply controllable_of_reachFrame_det_ne_zero _ reachWitness
    intro he
    have hi := congrArg Complex.im he
    rw [start_reach_det] at hi
    norm_num at hi
  have ht : Realization.transpose start = start := by
    apply (coordinateEquiv 2 1 1).injective
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [coordinateEquiv, coordinates, Realization.transpose, start]
  exact ⟨hc, by simpa only [ht] using (controllable_iff_transpose_observable _).mp hc⟩

theorem current_minimal : current.Minimal := by
  have hc : current.Controllable := by
    apply controllable_of_reachFrame_det_ne_zero _ reachWitness
    intro he
    have hi := congrArg Complex.im he
    rw [current_reach_det] at hi
    norm_num at hi
  have ht : Realization.transpose current = current := by
    apply (coordinateEquiv 2 1 1).injective
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [coordinateEquiv, coordinates, Realization.transpose, current]
  exact ⟨hc, by simpa only [ht] using (controllable_iff_transpose_observable _).mp hc⟩

noncomputable def balancingGauge : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![5 / 4, 3 * Complex.I / 4; -3 * Complex.I / 4, 5 / 4]
  inv := !![5 / 4, -3 * Complex.I / 4; 3 * Complex.I / 4, 5 / 4]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im]

theorem balanced_eq_gauge : balanced = gauge balancingGauge current := by
  change balanced = ⟨
    !![5 / 4, 3 * Complex.I / 4; -3 * Complex.I / 4, 5 / 4] * current.A *
      !![5 / 4, -3 * Complex.I / 4; 3 * Complex.I / 4, 5 / 4],
    !![5 / 4, 3 * Complex.I / 4; -3 * Complex.I / 4, 5 / 4] * current.B,
    current.C * !![5 / 4, -3 * Complex.I / 4; 3 * Complex.I / 4, 5 / 4]⟩
  apply (coordinateEquiv 2 1 1).injective
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [coordinateEquiv, coordinates, current, balanced, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four] <;> ring

theorem balanced_minimal : balanced.Minimal := by
  rw [balanced_eq_gauge]
  exact minimal_gauge _ current_minimal balancingGauge

theorem first_step : eulerStep start startGradient (1 / 64) = current := by
  apply (coordinateEquiv 2 1 1).injective
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [coordinateEquiv, coordinates, eulerStep, Realization.add, Realization.smul,
      start, startGradient, current, Complex.mul_re, Complex.mul_im]

theorem start_loss_value : loss start.coordinates = 16384 := by
  simp only [loss, markovFitLoss, Fin.sum_univ_one]
  change (∑ k ∈ Finset.range 4, ‖start.markov k 0 0 - target k‖ ^ 2) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, start_markov_0,
    start_markov_1, start_markov_2, start_markov_3]
  simp_rw [← Complex.normSq_eq_norm_sq]
  norm_num [target, start_markov_0, start_markov_2, start_markov_3,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

theorem current_loss_value : loss current.coordinates = 46175956643156069 / 2821109907456 := by
  simp only [loss, markovFitLoss, Fin.sum_univ_one]
  change (∑ k ∈ Finset.range 4, ‖current.markov k 0 0 - target k‖ ^ 2) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, current_markov_0,
    current_markov_1, current_markov_2, current_markov_3]
  simp_rw [← Complex.normSq_eq_norm_sq]
  norm_num [target, start_markov_0, start_markov_2, start_markov_3,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

theorem first_step_decreases : loss current.coordinates < loss start.coordinates := by
  rw [current_loss_value, start_loss_value]
  norm_num

theorem current_unbalanced : ¬ current.MomentZero := by
  intro he
  have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) he
  norm_num [moment, current, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.mul_re, Complex.mul_im, map_ofNat] at hx

end KempfNess.SISOTraining
