import KempfNess.FixedPreconditioner
import KempfNess.SquaredMarkovLoss
import KempfNess.AmbientLossGradient
import KempfNess.EulerMoment

/-!
# A loss-independent preconditioner changes quotient descent

For a one-state balanced minimal SISO system, a squared Markov-error loss
has state gradient 1+i. The fixed positive operator from FixedPreconditioner
sends it to 1+2i. The actual quotient derivatives are not real collinear.
Small preconditioned Euler steps remain balanced and minimal and decrease
the loss. Thus loss dependence is not necessary for a different descent
direction, even after allowing arbitrary real rescaling.
-/

namespace KempfNess.PreconditionerCounterexample

open Matrix Realization FixedPreconditioner
open scoped Topology Manifold Matrix.Norms.Elementwise

def systemAt (a : ℂ) : KempfNess.Realization 1 1 1 := ⟨fun _ _ => a, 1, 1⟩

def system : KempfNess.Realization 1 1 1 := systemAt 0

def gradient : KempfNess.Realization 1 1 1 := ⟨fun _ _ => 1 + Complex.I, 0, 0⟩

noncomputable def loss : Ambient 1 1 1 → ℝ := squaredMarkovLoss 1 0 0 (-(1 + Complex.I) / 2)

noncomputable def quotientLoss : TransferQuotient 1 1 1 → ℝ :=
  quotientSquaredMarkovLoss 1 0 0 (-(1 + Complex.I) / 2)

theorem loss_nonneg (x : Ambient 1 1 1) : 0 ≤ loss x := squaredMarkovLoss_nonneg _ _ _ _ x

theorem loss_contDiff : ContDiff ℝ ⊤ loss := squaredMarkovLoss_contDiff 1 1 1 1 0 0 _

theorem loss_gaugeInvariant : GaugeInvariant loss := squaredMarkovLoss_gaugeInvariant _ _ _ _

theorem quotientLoss_contMDiff : ContMDiff (𝓘(ℝ, TransferModel 1 1 1)) (𝓘(ℝ)) ⊤ quotientLoss :=
  quotientSquaredMarkovLoss_contMDiff 1 1 1 1 0 0 _

theorem quotientLoss_pullback (v : MinimalLocus 1 1 1) :
    quotientLoss (transferQuotientMk v) = loss v.val := quotientSquaredMarkovLoss_pullback _ _ _ _ v

theorem systemAt_balanced (a : ℂ) : (systemAt a).MomentZero := by
  ext i j
  simp [moment, systemAt, Matrix.mul_apply, Fin.eq_zero, mul_comm]

noncomputable def reachWitness : Fin 1 → (ℕ × Fin 1) →₀ ℂ :=
  fun _ => Finsupp.single (0, 0) 1

theorem systemAt_minimal (a : ℂ) : (systemAt a).Minimal := by
  have hc : (systemAt a).Controllable := by
    apply controllable_of_reachFrame_det_ne_zero _ reachWitness
    norm_num [Matrix.det_fin_one, reachFrame, reachWitness, reachMap_single, reachableColumn,
      systemAt, Matrix.mul_apply]
  have ht : Realization.transpose (systemAt a) = systemAt a := by
    apply (coordinateEquiv 1 1 1).injective
    ext i j <;> simp [coordinateEquiv, coordinates, Realization.transpose, systemAt]
  exact ⟨hc, by simpa only [ht] using (controllable_iff_transpose_observable _).mp hc⟩

def balancedSystem : BalancedLocus 1 1 1 :=
  ⟨system.coordinates, systemAt_minimal 0, systemAt_balanced 0⟩

theorem system_markovVariation (w : KempfNess.Realization 1 1 1) :
    system.markovVariation w 1 0 0 = w.A 0 0 := by
  simp [markovVariation, powerVariation, system, systemAt, Matrix.mul_apply]

theorem gradient_isFrobeniusGradient : IsFrobeniusGradient loss system gradient := by
  refine ⟨loss_contDiff.differentiable (by simp) system.coordinates, ?_⟩
  intro w
  rw [show loss = squaredMarkovLoss (n := 1) 1 0 0 (-(1 + Complex.I) / 2) from rfl,
    squaredMarkovLoss_fderiv_apply, system_markovVariation]
  norm_num [markov, system, systemAt, gradient, Realization.frobenius, KempfNess.frobenius,
    Matrix.mul_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem gradient_horizontal : system.orbitAdjoint gradient = 0 :=
  invariant_gradient_orbitAdjoint_zero loss loss_gaugeInvariant system gradient gradient_isFrobeniusGradient

theorem preconditioned_horizontal : system.orbitAdjoint (precondition gradient) = 0 :=
  precondition_horizontal system gradient gradient_horizontal

theorem gradient_projects :
    quotientDerivative (balancedToMinimal balancedSystem) gradient.coordinates =
      quotientGradient quotientLoss (balancedProjection balancedSystem) :=
  ambientGradient_projects_to_quotientGradient loss quotientLoss balancedSystem quotientLoss_pullback
    (quotientLoss_contMDiff.mdifferentiableAt (by simp)) gradient gradient_isFrobeniusGradient

theorem quotient_directions_not_collinear (a : ℝ) :
    quotientDerivative (balancedToMinimal balancedSystem) (precondition gradient).coordinates ≠
      a • quotientGradient quotientLoss (balancedProjection balancedSystem) := by
  rw [← gradient_projects]
  intro h
  have hm := congrArg
    (fun ξ : TransferModel 1 1 1 =>
      ((quotientMarkovDerivative (balancedProjection balancedSystem) 1).restrictScalars ℝ) ξ) h
  dsimp only at hm
  rw [map_smul] at hm
  change quotientMarkovDerivative (transferQuotientMk (balancedToMinimal balancedSystem)) 1
    (quotientDerivative (balancedToMinimal balancedSystem) (precondition gradient).coordinates) =
      a • quotientMarkovDerivative (transferQuotientMk (balancedToMinimal balancedSystem)) 1
        (quotientDerivative (balancedToMinimal balancedSystem) gradient.coordinates) at hm
  rw [quotientMarkovDerivative_apply_quotientDerivative,
    quotientMarkovDerivative_apply_quotientDerivative] at hm
  have he := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hm
  change system.markovVariation (precondition gradient) 1 0 0 =
    a • system.markovVariation gradient 1 0 0 at he
  rw [system_markovVariation, system_markovVariation, precondition_A] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  norm_num [gradient, scalar_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im] at hr hi
  linarith

theorem preconditioned_step (η : ℝ) :
    eulerStep system (precondition gradient) η = systemAt (-(η : ℂ) * (1 + 2 * Complex.I)) := by
  apply (coordinateEquiv 1 1 1).injective
  ext i j <;>
    simp [coordinateEquiv, coordinates, eulerStep, Realization.add, Realization.smul,
      system, systemAt, precondition_A, precondition_B, precondition_C, gradient, scalar_apply]
  ring

theorem step_minimal_balanced (η : ℝ) :
    (eulerStep system (precondition gradient) η).Minimal ∧
      (eulerStep system (precondition gradient) η).MomentZero := by
  rw [preconditioned_step]
  exact ⟨systemAt_minimal _, systemAt_balanced _⟩

theorem step_loss (η : ℝ) :
    loss (eulerStep system (precondition gradient) η).coordinates = 1 / 2 - 3 * η + 5 * η ^ 2 := by
  rw [preconditioned_step]
  change ‖(systemAt (-(η : ℂ) * (1 + 2 * Complex.I))).markov 1 0 0 - (-(1 + Complex.I) / 2)‖ ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq]
  norm_num [markov, systemAt, Matrix.mul_apply, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem system_loss : loss system.coordinates = 1 / 2 := by
  simpa only [eulerStep_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero] using step_loss 0

theorem step_decreases_loss (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    loss (eulerStep system (precondition gradient) η).coordinates < loss system.coordinates := by
  rw [step_loss, system_loss]
  nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le]

theorem fixed_positive_preconditioner_counterexample :
    (∀ x y, ambientRealPairing 1 1 1 (operator x) y = ambientRealPairing 1 1 1 x (operator y)) ∧
    (∀ x, x ≠ 0 → 0 < ambientRealPairing 1 1 1 (operator x) x) ∧
    (∀ g v, precondition (gauge g v) = gauge g (precondition v)) ∧
    (∀ v w : KempfNess.Realization 1 1 1, v.orbitAdjoint w = 0 → v.orbitAdjoint (precondition w) = 0) ∧
    ContDiff ℝ ⊤ loss ∧ GaugeInvariant loss ∧ (∀ x, 0 ≤ loss x) ∧
    IsFrobeniusGradient loss system gradient ∧
    (∀ a : ℝ, quotientDerivative (balancedToMinimal balancedSystem) (precondition gradient).coordinates ≠
      a • quotientGradient quotientLoss (balancedProjection balancedSystem)) ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      (eulerStep system (precondition gradient) η).Minimal ∧
      (eulerStep system (precondition gradient) η).MomentZero ∧
      loss (eulerStep system (precondition gradient) η).coordinates < loss system.coordinates :=
  ⟨operator_selfAdjoint, operator_positive, precondition_gauge, precondition_horizontal,
    loss_contDiff, loss_gaugeInvariant, loss_nonneg, gradient_isFrobeniusGradient,
    quotient_directions_not_collinear,
    fun η hη hη1 => ⟨(step_minimal_balanced η).1, (step_minimal_balanced η).2,
      step_decreases_loss η hη hη1⟩⟩

theorem loss_independent_rescaling_claim_false :
    ¬ (∀ P : Ambient 1 1 1 →L[ℝ] Ambient 1 1 1,
      (∀ x y, ambientRealPairing 1 1 1 (P x) y = ambientRealPairing 1 1 1 x (P y)) →
      (∀ x, x ≠ 0 → 0 < ambientRealPairing 1 1 1 (P x) x) →
      Function.Bijective P →
      (∀ (g : (Matrix (Fin 1) (Fin 1) ℂ)ˣ) (v : KempfNess.Realization 1 1 1),
        (coordinateEquiv 1 1 1).symm (P (gauge g v).coordinates) =
          gauge g ((coordinateEquiv 1 1 1).symm (P v.coordinates))) →
      (∀ v w : KempfNess.Realization 1 1 1, v.orbitAdjoint w = 0 →
        v.orbitAdjoint ((coordinateEquiv 1 1 1).symm (P w.coordinates)) = 0) →
      ∀ (L : Ambient 1 1 1 → ℝ) (E : TransferQuotient 1 1 1 → ℝ)
        (v : BalancedLocus 1 1 1) (G : KempfNess.Realization 1 1 1),
      ContDiff ℝ ⊤ L → GaugeInvariant L → (∀ x, 0 ≤ L x) →
      ContMDiff (𝓘(ℝ, TransferModel 1 1 1)) (𝓘(ℝ)) ⊤ E →
      (∀ w : MinimalLocus 1 1 1, E (transferQuotientMk w) = L w.val) →
      IsFrobeniusGradient L (balancedRealization v) G →
      ∃ a : ℝ, quotientDerivative (balancedToMinimal v) (P G.coordinates) =
        a • quotientGradient E (balancedProjection v)) := by
  intro h
  obtain ⟨a, ha⟩ := h operator operator_selfAdjoint operator_positive operator_bijective
    precondition_gauge precondition_horizontal loss quotientLoss balancedSystem gradient
    loss_contDiff loss_gaugeInvariant loss_nonneg quotientLoss_contMDiff quotientLoss_pullback
    gradient_isFrobeniusGradient
  exact quotient_directions_not_collinear a ha

end KempfNess.PreconditionerCounterexample
