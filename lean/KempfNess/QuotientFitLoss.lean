import KempfNess.MarkovFitLoss
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# The finite Markov fitting loss on the actual quotient

Smoothness and the exact ambient pullback are checked in every finite state,
input, output and horizon dimension.
-/

namespace KempfNess.Realization

open Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def quotientMarkovFitLoss {n m p : ℕ} (K : ℕ)
    (target : ℕ → Matrix (Fin p) (Fin m) ℂ) (q : TransferQuotient n m p) : ℝ :=
  ∑ k ∈ Finset.range K, ∑ i, ∑ j, quotientSquaredMarkovLoss k i j (target k i j) q

theorem quotientMarkovFitLoss_contMDiff (n m p K : ℕ) (target : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) ⊤ (@quotientMarkovFitLoss n m p K target) :=
  ContMDiff.sum fun k _ => ContMDiff.sum fun i _ => ContMDiff.sum fun j _ =>
    quotientSquaredMarkovLoss_contMDiff n m p k i j (target k i j)

theorem quotientMarkovFitLoss_pullback {n m p : ℕ} (K : ℕ) (target : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (v : MinimalLocus n m p) : quotientMarkovFitLoss K target (transferQuotientMk v) = markovFitLoss K target v.val := by
  simp only [quotientMarkovFitLoss, markovFitLoss, quotientSquaredMarkovLoss_pullback]

end KempfNess.Realization
