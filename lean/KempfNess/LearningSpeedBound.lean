import KempfNess.SpeedIntegral
import KempfNess.QuotientSpeed
import KempfNess.QuotientGradientFlow

/-! The intrinsic speed bound holds for every quotient gradient trajectory and the original initially balanced learning flow. -/

namespace KempfNess.SpeedBound

open Bundle Manifold MeasureTheory Set Realization
open scoped Manifold Topology ContDiff ENNReal Matrix.Norms.Elementwise

attribute [local instance] quotientRiemannianBundle

theorem gradient_speed_bound {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (γ : ℝ → TransferQuotient n m p) {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) 1 γ t)
    (hE : ∀ t ∈ Icc a b, MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) 𝓘(ℝ) E (γ t))
    (hflow : ∀ t ∈ Icc a b,
      mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ) = -quotientGradient E (γ t)) :
    distance (γ a) (γ b) ≠ ⊤ ∧
      (distance (γ a) (γ b)).toReal^2/(b-a) ≤ E (γ a)-E (γ b) := by
  have hd := distance_length_bound γ hab hγ
  refine ⟨hd.1,?_⟩
  exact loss_bound_of_length (E ∘ γ) (speed γ) hab (speed_continuousOn γ hab hγ)
    (fun t ht => loss_derivative E γ t (hE t ht) ((hγ t ht).mdifferentiableAt (by simp))
      (hflow t ht)) ENNReal.toReal_nonneg hd.2

theorem balanced_learning_speed_bound {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : ℝ → MinimalLocus n m p) {a b : ℝ} (hab : a < b)
    (hv : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, Ambient n m p)) 1 v t)
    (hE : ∀ t ∈ Icc a b, MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) 𝓘(ℝ) E
      (transferQuotientMk (v t)))
    (hflow : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) =
      -(minimalLossGradient E (v t)).coordinates)
    (hbal : (minimalRealization (v a)).MomentZero) :
    distance (transferQuotientMk (v a)) (transferQuotientMk (v b)) ≠ ⊤ ∧
      (distance (transferQuotientMk (v a)) (transferQuotientMk (v b))).toReal^2/(b-a) ≤
        E (transferQuotientMk (v a))-E (transferQuotientMk (v b)) := by
  have hd : ∀ t ∈ Icc a b, MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, Ambient n m p)) v t :=
    fun t ht => (hv t ht).mdifferentiableAt (by simp)
  have hb := minimalGradientFlow_stays_balanced E v (Icc a b) (convex_Icc a b) hE hd hflow a
    (left_mem_Icc.mpr hab.le) hbal
  apply gradient_speed_bound E (transferQuotientMk ∘ v) hab
  · intro t ht
    exact ((transferQuotientMk_real_contMDiff n m p).of_le (by simp)).contMDiffAt.comp t (hv t ht)
  · exact hE
  · intro t ht
    exact minimalGradientFlow_projects_at E v t (hE t ht) (hd t ht) (hflow t ht) (hb t ht)

end KempfNess.SpeedBound
