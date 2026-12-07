import KempfNess.SpeedEqualityIntegral
import KempfNess.LearningSpeedBound

/-! In all dimensions the native speed-bound equality holds exactly for constant-speed length-minimizing trajectories. -/

namespace KempfNess.SpeedEquality

open Realization MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal

theorem gradient_equality_iff_constant_and_length {n m p : ℕ}
    (E : TransferQuotient n m p → ℝ) (γ : ℝ → TransferQuotient n m p)
    {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) 1 γ t)
    (hE : ∀ t ∈ Icc a b, MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) 𝓘(ℝ) E (γ t))
    (hflow : ∀ t ∈ Icc a b,
      mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ) = -quotientGradient E (γ t)) :
    E (γ a)-E (γ b) = (SpeedBound.distance (γ a) (γ b)).toReal^2/(b-a) ↔
      (∃ c : ℝ, ∀ t ∈ Icc a b, SpeedBound.speed γ t = c) ∧
      (SpeedBound.distance (γ a) (γ b)).toReal = ∫ t in a..b, SpeedBound.speed γ t := by
  exact loss_equality_iff_constant_and_length (E ∘ γ) (SpeedBound.speed γ) hab
    (SpeedBound.speed_continuousOn γ hab hγ)
    (fun t ht => SpeedBound.loss_derivative E γ t (hE t ht)
      ((hγ t ht).mdifferentiableAt (by simp)) (hflow t ht))
    ENNReal.toReal_nonneg (SpeedBound.distance_length_bound γ hab hγ).2

end KempfNess.SpeedEquality

namespace KempfNess.SpeedEquality

open Bundle Realization MeasureTheory Set Manifold
open scoped Manifold Topology ContDiff ENNReal

attribute [local instance] SpeedBound.quotientRiemannianBundle

theorem gradient_equality_iff_constant_and_minimizing {n m p : ℕ}
    (E : TransferQuotient n m p → ℝ) (γ : ℝ → TransferQuotient n m p)
    {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) 1 γ t)
    (hE : ∀ t ∈ Icc a b, MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) 𝓘(ℝ) E (γ t))
    (hflow : ∀ t ∈ Icc a b,
      mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ) = -quotientGradient E (γ t)) :
    E (γ a)-E (γ b) = (SpeedBound.distance (γ a) (γ b)).toReal^2/(b-a) ↔
      (∃ c : ℝ, ∀ t ∈ Icc a b, SpeedBound.speed γ t = c) ∧
      SpeedBound.distance (γ a) (γ b) =
        pathELength (𝓘(ℝ, TransferModel n m p)) γ a b := by
  rw [gradient_equality_iff_constant_and_length E γ hab hγ hE hflow,
    SpeedBound.pathELength_eq γ hab hγ]
  have hd := SpeedBound.distance_length_bound γ hab hγ
  have hn : 0 ≤ ∫ t in a..b, SpeedBound.speed γ t := ENNReal.toReal_nonneg.trans hd.2
  constructor
  · rintro ⟨hc,he⟩
    refine ⟨hc,?_⟩
    rw [← ENNReal.ofReal_toReal hd.1,he]
  · rintro ⟨hc,he⟩
    refine ⟨hc,?_⟩
    rw [he,ENNReal.toReal_ofReal hn]

end KempfNess.SpeedEquality
