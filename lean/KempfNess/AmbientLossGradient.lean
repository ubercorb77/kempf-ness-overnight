import KempfNess.MinimalLossCoordinates
import KempfNess.QuotientGradient

/-!
# Ambient representatives of quotient-loss gradients

A genuine ambient loss agreeing with a quotient pullback near a minimal
point has the same gradient as the constructed open-locus metric dual.
This connects concrete data-fit examples to the actual quotient metric.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem ambientLoss_fderiv_eq_minimalLoss {n m p : ℕ}
    (L : Ambient n m p → ℝ) (E : TransferQuotient n m p → ℝ) (v : MinimalLocus n m p)
    (hpull : ∀ w : MinimalLocus n m p, E (transferQuotientMk w) = L w.val)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v)) :
    fderiv ℝ L v.val = mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ)) (E ∘ transferQuotientMk) v := by
  have he : minimalLossCoordinates E v =ᶠ[𝓝 v.val] L := by
    filter_upwards [minimal_chartAt_symm_eventuallyEq v] with x hx
    change E (transferQuotientMk ((chartAt (Ambient n m p) v).symm x)) = L x
    rw [hpull, hx]
    rfl
  exact he.fderiv_eq.symm.trans (minimalLossCoordinates_fderiv E v hE)

theorem ambientGradient_eq_minimalLossGradient {n m p : ℕ}
    (L : Ambient n m p → ℝ) (E : TransferQuotient n m p → ℝ) (v : MinimalLocus n m p)
    (hpull : ∀ w : MinimalLocus n m p, E (transferQuotientMk w) = L w.val)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v))
    (G : KempfNess.Realization n m p) (hG : IsFrobeniusGradient L (minimalRealization v) G) :
    G = minimalLossGradient E v := by
  apply (coordinateEquiv n m p).injective
  apply metricDualVector_unique (ambientRealPairing n m p) ambientRealPairing_pos
  intro x
  let w := (coordinateEquiv n m p).symm x
  change ambientRealPairing n m p G.coordinates w.coordinates = _
  rw [ambientRealPairing_apply, ← hG.2 w]
  change fderiv ℝ L v.val w.coordinates = _
  rw [ambientLoss_fderiv_eq_minimalLoss L E v hpull hE]
  rfl

theorem ambientGradient_projects_to_quotientGradient {n m p : ℕ}
    (L : Ambient n m p → ℝ) (E : TransferQuotient n m p → ℝ) (v : BalancedLocus n m p)
    (hpull : ∀ w : MinimalLocus n m p, E (transferQuotientMk w) = L w.val)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v))
    (G : KempfNess.Realization n m p) (hG : IsFrobeniusGradient L (balancedRealization v) G) :
    quotientDerivative (balancedToMinimal v) G.coordinates = quotientGradient E (balancedProjection v) := by
  rw [ambientGradient_eq_minimalLossGradient L E (balancedToMinimal v) hpull hE G hG]
  exact quotientGradient_projection E v hE

end KempfNess.Realization
