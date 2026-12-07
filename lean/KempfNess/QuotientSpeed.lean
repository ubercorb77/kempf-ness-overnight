import KempfNess.LossGradients
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The native quotient metric defines intrinsic speed and distance on the original topology, with exact loss dissipation. -/

namespace KempfNess.SpeedBound

open Bundle Manifold MeasureTheory Set Realization
open scoped Manifold Topology ContDiff ENNReal

noncomputable def quotientRiemannianBundle (n m p : ℕ) :
    RiemannianBundle (TangentSpace (𝓘(ℝ, TransferModel n m p))
      (M := TransferQuotient n m p)) :=
  ⟨(quotientRiemannianMetric n m p).toRiemannianMetric⟩

attribute [local instance] quotientRiemannianBundle

theorem native_inner {n m p : ℕ} (q : TransferQuotient n m p)
    (x y : TangentSpace (𝓘(ℝ, TransferModel n m p)) q) :
    inner ℝ x y = (quotientRiemannianMetric n m p).inner q x y := rfl

noncomputable def speed {n m p : ℕ} (γ : ℝ → TransferQuotient n m p) (t : ℝ) : ℝ :=
  ‖mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ)‖

noncomputable def distance {n m p : ℕ} (x y : TransferQuotient n m p) : ℝ≥0∞ :=
  riemannianEDist (𝓘(ℝ, TransferModel n m p)) x y

theorem quotient_t3 (n m p : ℕ) : T3Space (TransferQuotient n m p) := by
  letI := transferQuotient_t2 n m p
  letI := ChartedSpace.locallyCompactSpace (TransferModel n m p) (TransferQuotient n m p)
  infer_instance

attribute [local instance] quotient_t3

noncomputable def quotientEMetricSpace (n m p : ℕ) : EMetricSpace (TransferQuotient n m p) :=
  EmetricSpace.ofRiemannianMetric (𝓘(ℝ, TransferModel n m p)) (TransferQuotient n m p)

theorem quotientEMetricSpace_topology (n m p : ℕ) :
    (quotientEMetricSpace n m p).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (TransferQuotient n m p)) := rfl

theorem distance_eq_edist {n m p : ℕ} (x y : TransferQuotient n m p) :
    letI := quotientEMetricSpace n m p
    edist x y = distance x y := rfl

theorem speed_sq {n m p : ℕ} (γ : ℝ → TransferQuotient n m p) (t : ℝ) :
    speed γ t ^ 2 = (quotientRiemannianMetric n m p).inner (γ t)
      (mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ))
      (mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ)) := by
  exact (real_inner_self_eq_norm_sq _).symm

theorem loss_derivative {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (γ : ℝ → TransferQuotient n m p) (t : ℝ)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) 𝓘(ℝ) E (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t)
    (hflow : mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ) =
      -quotientGradient E (γ t)) :
    HasDerivAt (E ∘ γ) (-(speed γ t ^ 2)) t := by
  have hd := (hE.hasMFDerivAt.comp t hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (E ∘ γ)
    (mfderiv (𝓘(ℝ, TransferModel n m p)) 𝓘(ℝ) E (γ t)
      (mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ))) t at hd
  rw [hflow, map_neg, ← quotientGradient_spec] at hd
  rw [speed_sq,hflow]
  simpa only [map_neg,ContinuousLinearMap.neg_apply,neg_neg] using hd

theorem speed_continuousOn {n m p : ℕ} (γ : ℝ → TransferQuotient n m p)
    {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) 1 γ t) :
    ContinuousOn (speed γ) (Icc a b) := by
  have huni : UniqueMDiffOn 𝓘(ℝ) (Icc a b) := (uniqueDiffOn_Icc hab).uniqueMDiffOn
  have hγon : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) 1 γ (Icc a b) :=
    fun t ht => (hγ t ht).contMDiffWithinAt
  have hc : Continuous (fun t : ℝ => (⟨t,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have ht := (hγon.continuousOn_tangentMapWithin (by simp) huni).comp hc.continuousOn
    (show MapsTo (fun t : ℝ => (⟨t,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) (Icc a b)
      (Bundle.TotalSpace.proj ⁻¹' Icc a b) from fun _ hx => hx)
  have hv : ContinuousOn (fun t =>
      (⟨γ t,mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) γ t (1 : ℝ)⟩ :
        TangentBundle (𝓘(ℝ, TransferModel n m p)) (TransferQuotient n m p))) (Icc a b) := by
    apply ht.congr
    intro t ht
    simp only [Function.comp_apply,tangentMapWithin,mfderivWithin_eq_mfderiv (huni t ht)
      ((hγ t ht).mdifferentiableAt (by simp))]
  have hi := hv.inner_bundle hv
  simpa only [speed,norm_eq_sqrt_real_inner] using hi.sqrt

theorem pathELength_eq {n m p : ℕ} (γ : ℝ → TransferQuotient n m p)
    {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) 1 γ t) :
    pathELength (𝓘(ℝ, TransferModel n m p)) γ a b =
      ENNReal.ofReal (∫ t in a..b, speed γ t) := by
  have hs := speed_continuousOn γ hab hγ
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  simp_rw [← ofReal_norm_eq_enorm]
  change (∫⁻ t in Icc a b, ENNReal.ofReal (speed γ t)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hs.integrableOn_Icc
    (Filter.Eventually.of_forall (fun t => norm_nonneg _))]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le]

theorem distance_length_bound {n m p : ℕ} (γ : ℝ → TransferQuotient n m p)
    {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) 1 γ t) :
    distance (γ a) (γ b) ≠ ⊤ ∧
      (distance (γ a) (γ b)).toReal ≤ ∫ t in a..b, speed γ t := by
  have hγon : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ, TransferModel n m p)) 1 γ (Icc a b) :=
    fun t ht => (hγ t ht).contMDiffWithinAt
  have hd := riemannianEDist_le_pathELength hγon rfl rfl hab.le
  rw [pathELength_eq γ hab hγ] at hd
  have hn : 0 ≤ ∫ t in a..b, speed γ t :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun t => norm_nonneg _)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq (ENNReal.toReal_ofReal hn)⟩

end KempfNess.SpeedBound
