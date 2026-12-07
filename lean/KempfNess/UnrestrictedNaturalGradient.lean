import KempfNess.UnbalancedFittingGradient

/-!
# A checked refutation of unrestricted finite-step extrapolation

The universal assertion concerns the next gradient after a positive,
loss-decreasing Euler update from a balanced minimal start. Its negation uses
the full two-state MIMO fitting loss with horizon four and c=sqrt(60).
The continuous-time quotient-gradient theorem is unaffected.
-/

namespace KempfNess.UnbalancedGradient

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem fitting_value_of_single (c : ℝ) (K : ℕ) (hK : 1 < K)
    (v : KempfNess.Realization 2 2 2) (z : ℂ)
    (hfirst : v.markov 1 = !![0, z; 0, 0])
    (hother : ∀ k, k ≠ 1 → v.markov k = fittingTarget c k) :
    fittingLoss c K v.coordinates = loss c v.coordinates := by
  change (∑ k ∈ Finset.range K, ∑ i, ∑ j,
    ‖v.markov k i j - fittingTarget c k i j‖ ^ 2) =
      ‖v.markov 1 0 1 - (-((c : ℂ) + 1))‖ ^ 2
  have hs : (∑ k ∈ Finset.range K, ∑ i, ∑ j,
      ‖v.markov k i j - fittingTarget c k i j‖ ^ 2) =
      ∑ i, ∑ j, ‖v.markov 1 i j - fittingTarget c 1 i j‖ ^ 2 := by
    apply Finset.sum_eq_single 1
    · intro k _ hk
      simp [hother k hk]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr hK))
  rw [hs, hfirst]
  simp [fittingTarget, Fin.sum_univ_two]

theorem fitting_start_value (c : ℝ) (K : ℕ) (hK : 1 < K) :
    fittingLoss c K start.coordinates = (c + 1) ^ 2 := by
  rw [fitting_value_of_single c K hK start 0
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [markov, start, identityPorts])
    (start_other_markov c), start_loss]

theorem fitting_current_value (c : ℝ) (K : ℕ) (hK : 1 < K) :
    fittingLoss c K (current c).coordinates = 1 := by
  rw [fitting_value_of_single c K hK (current c) (-(c : ℂ))
    (by simp [markov, current, identityPorts]) (current_other_markov c), current_loss]

theorem fitting_step_decreases (c : ℝ) (hc : 0 < c) (K : ℕ) (hK : 1 < K) :
    fittingLoss c K (current c).coordinates < fittingLoss c K start.coordinates := by
  rw [fitting_current_value c K hK, fitting_start_value c K hK]
  nlinarith [sq_nonneg c]

theorem step_size_bounds (c : ℝ) (hc : 0 < c) :
    0 < c / (2 * (c + 1)) ∧ c / (2 * (c + 1)) < 1 / 2 := by
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * (c + 1))).mpr
    linarith

noncomputable def startPoint : BalancedLocus 2 2 2 :=
  ⟨start.coordinates, identityPorts_minimal 0, start_balanced⟩

def UnrestrictedEulerGradientClaim : Prop :=
  ∀ (n m p : ℕ) (L : Ambient n m p → ℝ) (E : TransferQuotient n m p → ℝ),
    ContDiff ℝ ⊤ L →
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) ⊤ E →
    GaugeInvariant L → (∀ x, 0 ≤ L x) →
    (∀ z : MinimalLocus n m p, E (transferQuotientMk z) = L z.val) →
    ∀ (v : BalancedLocus n m p) (G : KempfNess.Realization n m p),
      IsFrobeniusGradient L (balancedRealization v) G →
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∀ w : MinimalLocus n m p,
        w.val = (eulerStep (balancedRealization v) G η).coordinates →
        L w.val < L v.val →
        ∀ H : KempfNess.Realization n m p,
          IsFrobeniusGradient L (minimalRealization w) H →
          ∃ a : ℝ, quotientDerivative w H.coordinates =
            a • quotientGradient E (transferQuotientMk w)

theorem unrestricted_euler_gradient_claim_false : ¬ UnrestrictedEulerGradientClaim := by
  intro h
  let c : ℝ := Real.sqrt 60
  have hc : 0 < c := positive_parameter.1
  have hs : c ^ 2 = 60 := positive_parameter.2
  obtain ⟨a, ha⟩ := h 2 2 2 (fittingLoss c 4) (fittingQuotientLoss c 4)
    (markovFitLoss_contDiff 2 2 2 4 (fittingTarget c))
    (quotientMarkovFitLoss_contMDiff 2 2 2 4 (fittingTarget c))
    (markovFitLoss_gaugeInvariant 4 (fittingTarget c))
    (markovFitLoss_nonneg 4 (fittingTarget c))
    (quotientMarkovFitLoss_pullback 4 (fittingTarget c))
    startPoint (startGradient c) (start_fitting_gradient c 4 (by norm_num))
    (c / (2 * (c + 1))) (step_size_bounds c hc).1 (step_size_bounds c hc).2
    (currentPoint c) (congrArg coordinates (start_step c hc).symm)
    (fitting_step_decreases c hc 4 (by norm_num))
    (currentGradient c) (current_fitting_gradient c 4 (by norm_num))
  exact current_fitting_quotient_not_collinear c hs 4 (by norm_num) a ha

end KempfNess.UnbalancedGradient
