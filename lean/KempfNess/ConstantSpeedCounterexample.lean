import KempfNess.ConstantSpeedEmbedding
import KempfNess.QuotientSpeed

/-! A constant-speed native quotient gradient trajectory violates the claimed equality implication. -/

namespace KempfNess.ConstantSpeedPlane

open Complex Real
open scoped ContDiff

theorem curve_contDiff : ContDiff ℝ ∞ curve := by
  have ha : ContDiff ℝ ∞ Real.arsinh := Real.contDiff_arsinh
  exact (Complex.ofRealCLM.contDiff.comp ha).add
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp ha)).mul contDiff_const)

end KempfNess.ConstantSpeedPlane

namespace KempfNess.ConstantSpeedNative

open Bundle Matrix Realization Set
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise ENNReal

attribute [local instance] SpeedBound.quotientRiemannianBundle

theorem polePoint_curve_speed (c : ℝ → ℂ) (u : ℂ) (t : ℝ)
    (hc : HasDerivAt c u t) :
    SpeedBound.speed (fun s => polePoint (c s)) t = ‖u‖ := by
  have h := SpeedBound.speed_sq (fun s => polePoint (c s)) t
  rw [polePoint_curve_mfderiv c u t hc] at h
  change SpeedBound.speed (fun s => polePoint (c s)) t ^ 2 =
    (quotientRiemannianMetric 1 1 1).inner (polePoint (c t))
      (quotientDerivative (balancedToMinimal (point (c t))) (variation u).coordinates)
      (quotientDerivative (balancedToMinimal (point (c t))) (variation u).coordinates) at h
  rw [native_metric_on_plane] at h
  have hn : 0 ≤ SpeedBound.speed (fun s => polePoint (c s)) t := by
    unfold SpeedBound.speed
    exact norm_nonneg (show TangentSpace (𝓘(ℝ, TransferModel 1 1 1))
      (polePoint (c t)) from
      mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) (fun s => polePoint (c s)) t (1 : ℝ))
  nlinarith [norm_nonneg u]

noncomputable def learning (t : ℝ) : TransferQuotient 1 1 1 :=
  polePoint (ConstantSpeedPlane.curve (t-1))

theorem learning_contMDiff :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) ∞ learning := by
  exact (polePoint_contMDiff.of_le le_top).comp
    ((ConstantSpeedPlane.curve_contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff)

theorem shifted_curve_derivative (t : ℝ) :
    HasDerivAt (fun s => ConstantSpeedPlane.curve (s-1))
      (ConstantSpeedPlane.velocity (t-1)) t := by
  simpa only [one_smul] using (ConstantSpeedPlane.curve_derivative (t-1)).scomp t
    ((hasDerivAt_id t).sub_const 1)

theorem learning_flow (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) learning t (1 : ℝ) =
      -quotientGradient quotientLoss (learning t) := by
  unfold learning
  rw [polePoint_curve_mfderiv _ _ t (shifted_curve_derivative t)]
  have hg := gradient_projects (ConstantSpeedPlane.curve (t-1))
  rw [ConstantSpeedPlane.curve_negative_gradient] at hg
  have hv : (variation (-ConstantSpeedPlane.velocity (t-1))).coordinates =
      -(variation (ConstantSpeedPlane.velocity (t-1))).coordinates := by
    ext <;> simp [variation,coordinates]
  rw [hv,map_neg] at hg
  change quotientDerivative (balancedToMinimal (point (ConstantSpeedPlane.curve (t-1))))
    (variation (ConstantSpeedPlane.velocity (t-1))).coordinates = _
  simpa only [neg_neg] using congrArg Neg.neg hg

theorem learning_unit_speed (t : ℝ) : SpeedBound.speed learning t = 1 := by
  change SpeedBound.speed (fun s => polePoint (ConstantSpeedPlane.curve (s-1))) t = 1
  rw [polePoint_curve_speed _ _ t (shifted_curve_derivative t),ConstantSpeedPlane.curve_unit_speed]

theorem learning_loss (t : ℝ) : quotientLoss (learning t) = 1-t := by
  rw [learning,polePoint_loss,ConstantSpeedPlane.curve_loss]
  ring

noncomputable def chord (t : ℝ) : ℂ :=
  ConstantSpeedPlane.curve (-1) + (t : ℂ) *
    (ConstantSpeedPlane.curve 1-ConstantSpeedPlane.curve (-1))

theorem chord_contDiff : ContDiff ℝ ⊤ chord :=
  contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem chord_derivative (t : ℝ) :
    HasDerivAt chord (ConstantSpeedPlane.curve 1-ConstantSpeedPlane.curve (-1)) t := by
  simpa only [chord,Complex.ofReal_one,one_mul] using
    ((hasDerivAt_id t).ofReal_comp.mul_const
      (ConstantSpeedPlane.curve 1-ConstantSpeedPlane.curve (-1))).const_add
      (ConstantSpeedPlane.curve (-1))

theorem endpoint_distance_strict :
    SpeedBound.distance (learning 0) (learning 2) ≠ ⊤ ∧
      (SpeedBound.distance (learning 0) (learning 2)).toReal < 2 := by
  have hsm : ContMDiff 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) ⊤ (polePoint ∘ chord) :=
    polePoint_contMDiff.comp chord_contDiff.contMDiff
  have hb := SpeedBound.distance_length_bound (polePoint ∘ chord) (a := 0) (b := 1)
    (by norm_num) (fun t _ => (hsm.of_le (by simp)).contMDiffAt)
  have hs (t : ℝ) : SpeedBound.speed (polePoint ∘ chord) t =
      ‖ConstantSpeedPlane.curve 1-ConstantSpeedPlane.curve (-1)‖ :=
    polePoint_curve_speed chord _ t (chord_derivative t)
  simp_rw [hs] at hb
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hb
  have he : (polePoint ∘ chord) 0 = learning 0 ∧ (polePoint ∘ chord) 1 = learning 2 := by
    constructor <;> norm_num [Function.comp_def,chord,learning]
  rw [he.1,he.2] at hb
  exact ⟨hb.1,hb.2.trans_lt ConstantSpeedPlane.endpoint_distance_lt_duration⟩

theorem strict_speed_bound :
    (SpeedBound.distance (learning 0) (learning 2)).toReal^2 / 2 <
      quotientLoss (learning 0)-quotientLoss (learning 2) := by
  have hd := endpoint_distance_strict.2
  have hn : 0 ≤ (SpeedBound.distance (learning 0) (learning 2)).toReal := ENNReal.toReal_nonneg
  rw [learning_loss,learning_loss]
  nlinarith

theorem constant_speed_equality_counterexample :
    ∃ (E : TransferQuotient 1 1 1 → ℝ) (γ : ℝ → TransferQuotient 1 1 1),
      ContMDiff (𝓘(ℝ, TransferModel 1 1 1)) 𝓘(ℝ) ∞ E ∧
      ContMDiff 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) ∞ γ ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) γ t (1 : ℝ) =
        -quotientGradient E (γ t)) ∧
      (∀ t : ℝ, SpeedBound.speed γ t = 1) ∧
      SpeedBound.distance (γ 0) (γ 2) ≠ ⊤ ∧
      (SpeedBound.distance (γ 0) (γ 2)).toReal^2/2 < E (γ 0)-E (γ 2) := by
  exact ⟨quotientLoss,learning,quotientLoss_contMDiff.of_le le_top,learning_contMDiff,
    learning_flow,learning_unit_speed,endpoint_distance_strict.1,strict_speed_bound⟩

theorem not_constant_speed_suffices :
    ¬ (∀ (E : TransferQuotient 1 1 1 → ℝ) (γ : ℝ → TransferQuotient 1 1 1),
      ContMDiff (𝓘(ℝ, TransferModel 1 1 1)) 𝓘(ℝ) ∞ E →
      ContMDiff 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) ∞ γ →
      (∀ t ∈ Icc (0 : ℝ) 2,
        mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) γ t (1 : ℝ) =
          -quotientGradient E (γ t)) →
      (∀ t ∈ Icc (0 : ℝ) 2, SpeedBound.speed γ t = SpeedBound.speed γ 0) →
      E (γ 0)-E (γ 2) = (SpeedBound.distance (γ 0) (γ 2)).toReal^2/2) := by
  intro h
  have he := h quotientLoss learning (quotientLoss_contMDiff.of_le le_top) learning_contMDiff
    (fun t _ => learning_flow t) (fun t _ => by rw [learning_unit_speed,learning_unit_speed])
  exact (ne_of_gt strict_speed_bound) he

end KempfNess.ConstantSpeedNative
