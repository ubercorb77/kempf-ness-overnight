import KempfNess.UnbalancedQuotientGradient
import KempfNess.QuotientFitLoss

/-!
# The unrestricted counterexample uses the full finite fitting loss

All Markov residuals vanish except one entry at k=1. For every horizon K>1,
the actual full fitting gradients and their projections are checked; the loss
is a smooth pullback from the original quotient.
-/

namespace KempfNess.UnbalancedGradient

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def fittingTarget (c : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then 1 else if k = 1 then !![0, -((c : ℂ) + 1); 0, 0] else 0

noncomputable def fittingLoss (c : ℝ) (K : ℕ) : Ambient 2 2 2 → ℝ :=
  markovFitLoss K (fittingTarget c)

theorem start_other_markov (c : ℝ) (k : ℕ) (hk : k ≠ 1) :
    start.markov k = fittingTarget c k := by
  by_cases hz : k = 0
  · subst k
    simp [markov, start, identityPorts, fittingTarget]
  · simp [markov, start, identityPorts, fittingTarget, hz, hk]

theorem current_other_markov (c : ℝ) (k : ℕ) (hk : k ≠ 1) :
    (current c).markov k = fittingTarget c k := by
  by_cases hz : k = 0
  · subst k
    simp [markov, current, identityPorts, fittingTarget]
  · have hp : (current c).A ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [current, identityPorts, pow_two, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two]
    have he : (current c).A ^ k = 0 := pow_eq_zero_of_le (by omega : 2 ≤ k) hp
    simp [markov, he, fittingTarget, hz, hk]

theorem balanced_other_markov (c : ℝ) (k : ℕ) (hk : k ≠ 1) :
    (balanced c).markov k = fittingTarget c k := by
  rw [balanced_eq_gauge, markov_gauge]
  exact current_other_markov c k hk

theorem fitting_gradient_of_single (c : ℝ) (K : ℕ) (hK : 1 < K)
    (v G : KempfNess.Realization 2 2 2) (z : ℂ)
    (hfirst : v.markov 1 = !![0, z; 0, 0])
    (hother : ∀ k, k ≠ 1 → v.markov k = fittingTarget c k)
    (hG : IsFrobeniusGradient (loss c) v G) :
    IsFrobeniusGradient (fittingLoss c K) v G := by
  refine ⟨(markovFitLoss_contDiff 2 2 2 K (fittingTarget c)).differentiable
    (by simp) _, ?_⟩
  intro w
  change fderiv ℝ (markovFitLoss K (fittingTarget c)) v.coordinates w.coordinates = _
  rw [markovFitLoss_fderiv_apply]
  have hs : (∑ k ∈ Finset.range K, KempfNess.frobenius
      (v.markov k - fittingTarget c k) (v.markovVariation w k)) =
      KempfNess.frobenius (v.markov 1 - fittingTarget c 1) (v.markovVariation w 1) := by
    apply Finset.sum_eq_single 1
    · intro k _ hk
      simp [hother k hk, KempfNess.frobenius]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr hK))
  rw [hs, hfirst]
  have hd := hG.2 w
  change fderiv ℝ (squaredMarkovLoss 1 0 1 (-((c : ℂ) + 1)))
    v.coordinates w.coordinates = _ at hd
  rw [squaredMarkovLoss_fderiv_apply, hfirst] at hd
  simpa [KempfNess.frobenius, fittingTarget, Fin.sum_univ_two] using hd

theorem start_fitting_gradient (c : ℝ) (K : ℕ) (hK : 1 < K) :
    IsFrobeniusGradient (fittingLoss c K) start (startGradient c) := by
  apply fitting_gradient_of_single c K hK start (startGradient c) 0
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [markov, start, identityPorts]
  · exact start_other_markov c
  · exact start_gradient c

theorem current_fitting_gradient (c : ℝ) (K : ℕ) (hK : 1 < K) :
    IsFrobeniusGradient (fittingLoss c K) (current c) (currentGradient c) := by
  apply fitting_gradient_of_single c K hK (current c) (currentGradient c) (-(c : ℂ))
  · simp [markov, current, identityPorts]
  · exact current_other_markov c
  · exact current_gradient c

theorem balanced_fitting_gradient (c : ℝ) (K : ℕ) (hK : 1 < K) :
    IsFrobeniusGradient (fittingLoss c K) (balanced c) (balancedGradient c) := by
  apply fitting_gradient_of_single c K hK (balanced c) (balancedGradient c) (-(c : ℂ))
  · rw [balanced_eq_gauge, markov_gauge]
    simp [markov, current, identityPorts]
  · exact balanced_other_markov c
  · exact balanced_gradient c

noncomputable def fittingQuotientLoss (c : ℝ) (K : ℕ) : TransferQuotient 2 2 2 → ℝ :=
  quotientMarkovFitLoss K (fittingTarget c)

theorem balanced_fitting_gradient_projects (c : ℝ) (hc : c ^ 2 = 60)
    (K : ℕ) (hK : 1 < K) :
    quotientDerivative (balancedToMinimal (balancedPoint c hc)) (balancedGradient c).coordinates =
      quotientGradient (fittingQuotientLoss c K) (transferQuotientMk (currentPoint c)) := by
  rw [← quotient_point_eq c hc]
  exact ambientGradient_projects_to_quotientGradient (fittingLoss c K) (fittingQuotientLoss c K)
    (balancedPoint c hc) (quotientMarkovFitLoss_pullback K (fittingTarget c))
    ((quotientMarkovFitLoss_contMDiff 2 2 2 K (fittingTarget c)).mdifferentiableAt (by simp))
    (balancedGradient c) (balanced_fitting_gradient c K hK)

theorem current_fitting_quotient_not_collinear (c : ℝ) (hc : c ^ 2 = 60)
    (K : ℕ) (hK : 1 < K) (a : ℝ) :
    quotientDerivative (currentPoint c) (currentGradient c).coordinates ≠
      a • quotientGradient (fittingQuotientLoss c K) (transferQuotientMk (currentPoint c)) := by
  rw [← balanced_fitting_gradient_projects c hc K hK, balanced_gradient_projects c hc]
  exact current_quotient_not_collinear c hc a

end KempfNess.UnbalancedGradient
