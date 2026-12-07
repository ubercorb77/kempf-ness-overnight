import KempfNess.BandedSourceGradient
import KempfNess.LocalQuotientStep

/-!
# The banded natural-gradient claim and the local unrestricted correction

The source claim in RESULTS.md:54,348-349 is tested at the actual quotient
direction of the packed costate routine, even allowing any real rescaling.
The fitting horizon is the source runner's 2n. The three-state witness refutes
that universal assertion. Separately, sufficiently small unrestricted Euler
steps from a balanced representative agree with the checked fixed-base local
quotient step map. Neither result asserts optimizer convergence.
-/

namespace KempfNess.BandedGradient

open Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

def BandedNaturalGradientClaim : Prop :=
  ∀ (n : ℕ) (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (v : BalancedLocus (n + 1) 1 1),
    d.realization B C = balancedRealization v →
    ∀ target : ℕ → ℂ,
      let K := 2 * (n + 1)
      let G := PackedGradient.lossHalfGradient d B C target K
      ∃ a : ℝ,
        quotientDerivative (balancedToMinimal v)
          (G.diagonals.realization G.input G.output).coordinates =
          a • quotientGradient
            (quotientMarkovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k))
            (balancedProjection v)

theorem banded_natural_gradient_claim_false : ¬ BandedNaturalGradientClaim := by
  intro h
  obtain ⟨a, ha⟩ := h 2 packedSystem (fun _ => 1) (fun _ => 1) balancedSystem
    packedSystem_realization fittingTarget
  exact sourceDirection_quotient_not_collinear 6 (by norm_num) a ha

end KempfNess.BandedGradient

namespace KempfNess.LocalQuotientStep

open Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem eventually_gradient_step_retraction {n m p : ℕ}
    (L : Ambient n m p → ℝ) (E : TransferQuotient n m p → ℝ) (v : BalancedLocus n m p)
    (hpull : ∀ w : MinimalLocus n m p, E (transferQuotientMk w) = L w.val)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (balancedProjection v))
    (G : KempfNess.Realization n m p) (hG : IsFrobeniusGradient L (balancedRealization v) G) :
    ∀ᶠ η : ℝ in 𝓝 0, ∃ w : MinimalLocus n m p,
      w.val = (eulerStep (balancedRealization v) G η).coordinates ∧
      retraction (balancedToMinimal v) ((-η) • quotientGradient E (balancedProjection v)) =
        transferQuotientMk w := by
  filter_upwards [eventually_gradient_domain (balancedToMinimal v)
    (quotientGradient E (balancedProjection v))] with η hη
  exact gradient_step_retraction L E v hpull hE G hG η hη

end KempfNess.LocalQuotientStep
