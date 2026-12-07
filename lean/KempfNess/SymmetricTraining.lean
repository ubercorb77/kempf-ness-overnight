import KempfNess.SymmetricGradient
import KempfNess.SmoothGradientFlow

/-!
# Symmetry throughout gradient training

The flow statement uses the constructed Frobenius gradient and proved ODE
uniqueness. Discrete statements permit arbitrary real step sizes, including
the values chosen by a line search. They assert symmetry preservation, not
global existence, convergence, or floating-point symmetry.
-/

namespace KempfNess.Realization

open scoped Matrix.Norms.Elementwise

theorem transpose_gradient_iterations {n q : ℕ} (L : Ambient n q q → ℝ)
    (hL : TransposeInvariant L) (v G : ℕ → KempfNess.Realization n q q) (η : ℕ → ℝ)
    (hG : ∀ k, IsFrobeniusGradient L (v k) (G k))
    (hstep : ∀ k, v (k + 1) = eulerStep (v k) (G k) (η k))
    (hinit : (v 0).transpose = v 0) : ∀ k, (v k).transpose = v k := by
  intro k
  induction k with
  | zero => exact hinit
  | succ k ih =>
      rw [hstep]
      exact transpose_fixed_eulerStep hL ih (hG k) (η k)

theorem gradient_coordinates_eq {n m p : ℕ} {L : Ambient n m p → ℝ}
    {v G : KempfNess.Realization n m p} (hG : IsFrobeniusGradient L v G) :
    G.coordinates = gradientCoordinates L v.coordinates := by
  exact congrArg coordinates (hG.unique (gradientCoordinates_isGradient L v.coordinates hG.1))

theorem transpose_actual_gradient_flow {n q : ℕ} (L : Ambient n q q → ℝ)
    (hL : TransposeInvariant L) (hS : ContDiff ℝ ⊤ L)
    (v G : ℝ → KempfNess.Realization n q q) (I : Set ℝ) (hI : Convex ℝ I)
    (hG : ∀ t ∈ I, IsFrobeniusGradient L (v t) (G t))
    (hv : ∀ t ∈ I, HasDerivAt (fun s => (v s).coordinates) (-(G t).coordinates) t)
    (a : ℝ) (ha : a ∈ I) (hinit : (v a).transpose = v a) :
    ∀ t ∈ I, (v t).transpose = v t := by
  apply transpose_gradient_flow_convex L hL hS v I hI _ a ha hinit
  intro t ht
  simpa only [descentField, ← gradient_coordinates_eq (hG t ht)] using hv t ht

theorem markovFitLoss_symmetric_flow {n : ℕ} (K : ℕ)
    (target : ℕ → Matrix (Fin 1) (Fin 1) ℂ)
    (v G : ℝ → KempfNess.Realization n 1 1) (I : Set ℝ) (hI : Convex ℝ I)
    (hG : ∀ t ∈ I, IsFrobeniusGradient (markovFitLoss K target) (v t) (G t))
    (hv : ∀ t ∈ I, HasDerivAt (fun s => (v s).coordinates) (-(G t).coordinates) t)
    (a : ℝ) (ha : a ∈ I) (hinit : (v a).transpose = v a) :
    ∀ t ∈ I, (v t).transpose = v t :=
  transpose_actual_gradient_flow (markovFitLoss K target)
    (markovFitLoss_transposeInvariant n K target) (markovFitLoss_contDiff n 1 1 K target)
    v G I hI hG hv a ha hinit

end KempfNess.Realization

namespace KempfNess.SymmetricGradient

open Matrix Realization
open scoped Matrix.Norms.Elementwise

theorem source_training_symmetric {n K : ℕ} (x : ℕ → Parameters n)
    (r : ℕ → ℕ → ℂ) (η : ℕ → ℝ)
    (hstep : ∀ k, x (k + 1) = x k - (η k : ℂ) • sourceGradient (x k) (r k) K)
    (hinit : (x 0).1ᵀ = (x 0).1) :
    ∀ k, (realization (x k)).transpose = realization (x k) := by
  intro k
  induction k with
  | zero => exact realization_fixed _ hinit
  | succ k ih =>
      have hA : (x k).1ᵀ = (x k).1 := congrArg KempfNess.Realization.A ih
      rw [hstep]
      exact source_euler_symmetric _ hA (r k) K (η k)

end KempfNess.SymmetricGradient
