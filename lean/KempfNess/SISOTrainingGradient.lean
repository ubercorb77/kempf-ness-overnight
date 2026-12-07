import KempfNess.SISOTrainingData
import KempfNess.DenseGradientImplementation

/-!
The three exact real Frobenius gradients of the full finite fitting loss.
The computed adjoint is connected to the actual real derivative; its first
two native Markov variations distinguish the later quotient directions.
-/

namespace KempfNess.SISOTraining

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem start_gradient : IsFrobeniusGradient loss start startGradient := by
  refine ⟨(markovFitLoss_contDiff 2 1 1 4 targetMatrix).differentiable (by simp) _, ?_⟩
  intro w
  rw [loss, markovFitLoss_fderiv_apply]
  norm_num [targetMatrix, target, markov, markovVariation, powerVariation, start, startGradient,
    Realization.frobenius, KempfNess.frobenius, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, Finset.sum_range_succ, pow_succ,
    Complex.mul_re, Complex.mul_im, map_ofNat]
  ring

theorem current_adjoint_A :
    ((DenseMarkov.denseAdjoint current (fun k => current.markov k - targetMatrix k) 4).smul 2).A =
      currentGradient.A := by
  dsimp only [DenseMarkov.denseAdjoint, Realization.smul]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    current_forward_0, current_forward_1, current_forward_2, current_forward_3, current_backward_0, current_backward_1, current_backward_2, current_backward_3, current_markov_0, current_markov_1, current_markov_2, current_markov_3, start_markov_0, start_markov_1, start_markov_2, start_markov_3, targetMatrix, target, Matrix.of_apply, reduceIte]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [currentGradient, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_adjoint_B :
    ((DenseMarkov.denseAdjoint current (fun k => current.markov k - targetMatrix k) 4).smul 2).B =
      currentGradient.B := by
  dsimp only [DenseMarkov.denseAdjoint, Realization.smul]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    current_forward_0, current_forward_1, current_forward_2, current_forward_3, current_backward_0, current_backward_1, current_backward_2, current_backward_3, current_markov_0, current_markov_1, current_markov_2, current_markov_3, start_markov_0, start_markov_1, start_markov_2, start_markov_3, targetMatrix, target, Matrix.of_apply, reduceIte]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [currentGradient, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_adjoint_C :
    ((DenseMarkov.denseAdjoint current (fun k => current.markov k - targetMatrix k) 4).smul 2).C =
      currentGradient.C := by
  dsimp only [DenseMarkov.denseAdjoint, Realization.smul]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    current_forward_0, current_forward_1, current_forward_2, current_forward_3, current_backward_0, current_backward_1, current_backward_2, current_backward_3, current_markov_0, current_markov_1, current_markov_2, current_markov_3, start_markov_0, start_markov_1, start_markov_2, start_markov_3, targetMatrix, target, Matrix.of_apply, reduceIte]
  ext i j
  fin_cases i
  fin_cases j <;>
    norm_num [currentGradient, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_gradient : IsFrobeniusGradient loss current currentGradient := by
  have he : (DenseMarkov.denseAdjoint current (fun k => current.markov k - targetMatrix k) 4).smul 2 =
      currentGradient := by
    apply (coordinateEquiv 2 1 1).injective
    exact Prod.ext current_adjoint_A (Prod.ext current_adjoint_B current_adjoint_C)
  rw [← he]
  exact DenseMarkov.denseAdjoint_gradient current targetMatrix 4

theorem balanced_adjoint_A :
    ((DenseMarkov.denseAdjoint balanced (fun k => balanced.markov k - targetMatrix k) 4).smul 2).A =
      balancedGradient.A := by
  dsimp only [DenseMarkov.denseAdjoint, Realization.smul]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    balanced_forward_0, balanced_forward_1, balanced_forward_2, balanced_forward_3, balanced_backward_0, balanced_backward_1, balanced_backward_2, balanced_backward_3, balanced_markov_0, balanced_markov_1, balanced_markov_2, balanced_markov_3, start_markov_0, start_markov_1, start_markov_2, start_markov_3, targetMatrix, target, Matrix.of_apply, reduceIte]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [balancedGradient, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_adjoint_B :
    ((DenseMarkov.denseAdjoint balanced (fun k => balanced.markov k - targetMatrix k) 4).smul 2).B =
      balancedGradient.B := by
  dsimp only [DenseMarkov.denseAdjoint, Realization.smul]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    balanced_forward_0, balanced_forward_1, balanced_forward_2, balanced_forward_3, balanced_backward_0, balanced_backward_1, balanced_backward_2, balanced_backward_3, balanced_markov_0, balanced_markov_1, balanced_markov_2, balanced_markov_3, start_markov_0, start_markov_1, start_markov_2, start_markov_3, targetMatrix, target, Matrix.of_apply, reduceIte]
  ext i j
  fin_cases j
  fin_cases i <;>
    norm_num [balancedGradient, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_adjoint_C :
    ((DenseMarkov.denseAdjoint balanced (fun k => balanced.markov k - targetMatrix k) 4).smul 2).C =
      balancedGradient.C := by
  dsimp only [DenseMarkov.denseAdjoint, Realization.smul]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    balanced_forward_0, balanced_forward_1, balanced_forward_2, balanced_forward_3, balanced_backward_0, balanced_backward_1, balanced_backward_2, balanced_backward_3, balanced_markov_0, balanced_markov_1, balanced_markov_2, balanced_markov_3, start_markov_0, start_markov_1, start_markov_2, start_markov_3, targetMatrix, target, Matrix.of_apply, reduceIte]
  ext i j
  fin_cases i
  fin_cases j <;>
    norm_num [balancedGradient, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_gradient : IsFrobeniusGradient loss balanced balancedGradient := by
  have he : (DenseMarkov.denseAdjoint balanced (fun k => balanced.markov k - targetMatrix k) 4).smul 2 =
      balancedGradient := by
    apply (coordinateEquiv 2 1 1).injective
    exact Prod.ext balanced_adjoint_A (Prod.ext balanced_adjoint_B balanced_adjoint_C)
  rw [← he]
  exact DenseMarkov.denseAdjoint_gradient balanced targetMatrix 4

theorem current_variation_zero : current.markovVariation currentGradient 0 0 0 =
    4534098729517 / 235092492288 := by
  norm_num [markovVariation, powerVariation, current, currentGradient,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Finset.sum_range_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem current_variation_one : current.markovVariation currentGradient 1 0 0 =
    1079116832308267 / 76169967501312 := by
  norm_num [markovVariation, powerVariation, current, currentGradient,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Finset.sum_range_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_variation_zero : balanced.markovVariation balancedGradient 0 0 0 =
    1939485145073 / 528958107648 := by
  norm_num [markovVariation, powerVariation, balanced, balancedGradient,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Finset.sum_range_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

theorem balanced_variation_one : balanced.markovVariation balancedGradient 1 0 0 =
    41264950054057 / 19042491875328 := by
  norm_num [markovVariation, powerVariation, balanced, balancedGradient,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Finset.sum_range_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

end KempfNess.SISOTraining
