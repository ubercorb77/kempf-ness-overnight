import KempfNess.MarkovReverse

/-!
# The dense Krylov-convolution gradient

The finite convolution is the complex adjoint of the actual Markov derivative
in all finite state and port dimensions. Twice its residual specialization is
the real gradient. The source's finite arrays and slices are connected to this
formula in the implementation module.
-/

namespace KempfNess.DenseMarkov

open Matrix Realization
open scoped Matrix.Norms.Elementwise

theorem frobenius_sum_left {n m : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin n) (Fin m) ℂ) (N : Matrix (Fin n) (Fin m) ℂ) :
    KempfNess.frobenius (∑ j ∈ s, M j) N = ∑ j ∈ s, KempfNess.frobenius (M j) N := by
  simp only [KempfNess.frobenius_eq_trace, Matrix.conjTranspose_sum, Matrix.sum_mul,
    Matrix.trace_sum]

theorem frobenius_sum_right {n m : ℕ} {ι : Type*} (s : Finset ι)
    (M : Matrix (Fin n) (Fin m) ℂ) (N : ι → Matrix (Fin n) (Fin m) ℂ) :
    KempfNess.frobenius M (∑ j ∈ s, N j) = ∑ j ∈ s, KempfNess.frobenius M (N j) := by
  simp only [KempfNess.frobenius_eq_trace, Matrix.mul_sum, Matrix.trace_sum]

noncomputable def denseAdjoint {n m p : ℕ} (v : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (K : ℕ) : KempfNess.Realization n m p :=
  ⟨∑ k ∈ Finset.range K, ∑ j ∈ Finset.range k,
      ((v.C * v.A ^ j)ᴴ * r k) * (v.A ^ (k - 1 - j) * v.B)ᴴ,
    ∑ k ∈ Finset.range K, (v.C * v.A ^ k)ᴴ * r k,
    ∑ k ∈ Finset.range K, r k * (v.A ^ k * v.B)ᴴ⟩

theorem denseAdjoint_pairing {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (K : ℕ) :
    (denseAdjoint v r K).frobenius w =
      ∑ k ∈ Finset.range K, KempfNess.frobenius (r k) (v.markovVariation w k) := by
  simp only [denseAdjoint, Realization.frobenius, frobenius_sum_left]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hA (j : ℕ) :
      KempfNess.frobenius (((v.C * v.A ^ j)ᴴ * r k) * (v.A ^ (k - 1 - j) * v.B)ᴴ) w.A =
        KempfNess.frobenius (r k) (v.C * v.A ^ j * w.A * v.A ^ (k - 1 - j) * v.B) := by
    rw [KempfNess.frobenius_mul_right, Matrix.conjTranspose_conjTranspose,
      KempfNess.frobenius_mul_left, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hB : KempfNess.frobenius ((v.C * v.A ^ k)ᴴ * r k) w.B =
      KempfNess.frobenius (r k) (v.C * v.A ^ k * w.B) := by
    rw [KempfNess.frobenius_mul_left, Matrix.conjTranspose_conjTranspose]
  have hC : KempfNess.frobenius (r k * (v.A ^ k * v.B)ᴴ) w.C =
      KempfNess.frobenius (r k) (w.C * v.A ^ k * v.B) := by
    rw [KempfNess.frobenius_mul_right, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp_rw [hA]
  rw [hB, hC, markovVariation_formula, KempfNess.frobenius_add_right,
    KempfNess.frobenius_add_right, frobenius_sum_right]
  abel

theorem denseAdjoint_gradient {n m p : ℕ} (v : KempfNess.Realization n m p)
    (target : ℕ → Matrix (Fin p) (Fin m) ℂ) (K : ℕ) :
    IsFrobeniusGradient (markovFitLoss K target) v
      ((denseAdjoint v (fun k => v.markov k - target k) K).smul 2) := by
  refine ⟨(markovFitLoss_contDiff n m p K target).differentiable (by simp) v.coordinates, ?_⟩
  intro w
  rw [markovFitLoss_fderiv_apply, Realization.frobenius_smul_left, denseAdjoint_pairing]
  simp

noncomputable def backwardState {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ℕ → Matrix (Fin p) (Fin n) ℂ
  | 0 => v.C
  | k + 1 => backwardState v k * v.A

theorem backwardState_eq {n m p : ℕ} (v : KempfNess.Realization n m p) (k : ℕ) :
    backwardState v k = v.C * v.A ^ k := by
  induction k with
  | zero => simp [backwardState]
  | succ k ih => rw [backwardState, ih, Matrix.mul_assoc, ← pow_succ]

end KempfNess.DenseMarkov
