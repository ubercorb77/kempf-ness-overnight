import KempfNess.ConstantSpeedPlane
import KempfNess.ConstantSpeedTrace
import KempfNess.PreconditionerCounterexample

/-! The balanced one-state plane has its actual native metric and projected loss gradient. -/

namespace KempfNess.ConstantSpeedNative

open Matrix Realization
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

noncomputable def point (z : ℂ) : BalancedLocus 1 1 1 :=
  ⟨(PreconditionerCounterexample.systemAt z).coordinates,
    PreconditionerCounterexample.systemAt_minimal z,
    PreconditionerCounterexample.systemAt_balanced z⟩

noncomputable def polePoint (z : ℂ) : TransferQuotient 1 1 1 := balancedProjection (point z)

def variation (u : ℂ) : Realization 1 1 1 := ⟨fun _ _ => u,0,0⟩

noncomputable def stateEntryCLM : Ambient 1 1 1 →L[ℝ] ℂ :=
  (complexMatrixEntryRealCLM (p := 1) (m := 1) 0 0).comp (ContinuousLinearMap.fst ℝ _ _)

noncomputable def ambientLoss (x : Ambient 1 1 1) : ℝ := ConstantSpeedPlane.loss (stateEntryCLM x)

noncomputable def quotientLoss (q : TransferQuotient 1 1 1) : ℝ :=
  ConstantSpeedPlane.loss (quotientTrace q)

theorem quotientLoss_contMDiff :
    ContMDiff (𝓘(ℝ, TransferModel 1 1 1)) 𝓘(ℝ) ⊤ quotientLoss :=
  ConstantSpeedPlane.loss_contDiff.contMDiff.comp (quotientTrace_real_contMDiff 1 1 1)

theorem quotientLoss_pullback (v : MinimalLocus 1 1 1) :
    quotientLoss (transferQuotientMk v) = ambientLoss v.val := by
  simp [quotientLoss,quotientTrace_mk,ambientLoss,stateEntryCLM,
    complexMatrixEntryRealCLM,minimalRealization,coordinateEquiv,Matrix.trace]
  rfl

theorem polePoint_trace (z : ℂ) : quotientTrace (polePoint z) = z := by
  change quotientTrace (transferQuotientMk (balancedToMinimal (point z))) = z
  rw [quotientTrace_mk]
  simp [point,balancedToMinimal,minimalRealization,coordinateEquiv,coordinates,
    PreconditionerCounterexample.systemAt,Matrix.trace]

theorem polePoint_loss (z : ℂ) : quotientLoss (polePoint z) = ConstantSpeedPlane.loss z := by
  rw [quotientLoss,polePoint_trace]

theorem variation_horizontal (z u : ℂ) : (balancedRealization (point z)).orbitAdjoint (variation u) = 0 := by
  ext i j
  simp [orbitAdjoint,point,balancedRealization,coordinateEquiv,coordinates,
    PreconditionerCounterexample.systemAt,variation,Matrix.mul_apply,Fin.eq_zero,mul_comm]

theorem variation_energy (u : ℂ) : (variation u).energy = ‖u‖^2 := by
  simp [energy_eq_sum_norm_sq,variation]

theorem native_metric_on_plane (z u : ℂ) :
    (quotientRiemannianMetric 1 1 1).inner (polePoint z)
      (quotientDerivative (balancedToMinimal (point z)) (variation u).coordinates)
      (quotientDerivative (balancedToMinimal (point z)) (variation u).coordinates) = ‖u‖^2 := by
  rw [polePoint,quotientRiemannianMetric_inverse_formula,variation_horizontal]
  simp [variation_energy,KempfNess.frobenius]

theorem ambient_gradient (z : ℂ) :
    IsFrobeniusGradient ambientLoss (balancedRealization (point z))
      (variation (ConstantSpeedPlane.field z)) := by
  have hd := (ConstantSpeedPlane.loss_hasGradientAt z).hasFDerivAt.comp
    (balancedRealization (point z)).coordinates stateEntryCLM.hasFDerivAt
  change HasFDerivAt ambientLoss _ _ at hd
  refine ⟨hd.differentiableAt,?_⟩
  intro w
  rw [hd.fderiv]
  change inner ℝ (ConstantSpeedPlane.field z) (w.A 0 0) = _
  rw [real_inner_eq_re_inner (𝕜 := ℂ),RCLike.inner_apply']
  change (star (ConstantSpeedPlane.field z)*w.A 0 0).re = _
  simp [variation,Realization.frobenius,KempfNess.frobenius]

theorem gradient_projects (z : ℂ) :
    quotientDerivative (balancedToMinimal (point z))
      (variation (ConstantSpeedPlane.field z)).coordinates = quotientGradient quotientLoss (polePoint z) :=
  ambientGradient_projects_to_quotientGradient ambientLoss quotientLoss (point z) quotientLoss_pullback
    (quotientLoss_contMDiff.mdifferentiableAt (by simp)) _ (ambient_gradient z)

end KempfNess.ConstantSpeedNative
