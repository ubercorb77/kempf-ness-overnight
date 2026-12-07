import KempfNess.SquaredMarkovLoss
import KempfNess.AmbientLossGradient
import KempfNess.EulerMoment
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# A balanced minimal witness for the band-restriction audit

The unrestricted and band-projected gradients have distinct actual quotient
directions. The dependent source module connects this witness to the exact
packed costate routine and the finite fitting loss used by the script.
-/

namespace KempfNess.BandedGradient

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def system : KempfNess.Realization 3 1 1 :=
  ⟨!![Complex.I / 4, 0, 0; 0, 1 / 4, 0; 0, 0, 1 / 2], !![1; 1; 1], !![1, 1, 1]⟩

noncomputable def gradient : KempfNess.Realization 3 1 1 :=
  ⟨!![1, 1, 1; 1, 1, 1; 1, 1, 1],
    !![-Complex.I / 4; 1 / 4; 1 / 2], !![-Complex.I / 4, 1 / 4, 1 / 2]⟩

noncomputable def bandGradient : KempfNess.Realization 3 1 1 :=
  ⟨!![1, 1, 0; 1, 1, 1; 0, 1, 1],
    !![-Complex.I / 4; 1 / 4; 1 / 2], !![-Complex.I / 4, 1 / 4, 1 / 2]⟩

noncomputable def loss : Ambient 3 1 1 → ℝ :=
  squaredMarkovLoss 1 0 0 (1 / 4 + Complex.I / 4)

theorem system_balanced : system.MomentZero := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [moment, system, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  ring

theorem gradient_pairing (w : KempfNess.Realization 3 1 1) :
    system.markovVariation w 1 0 0 = gradient.frobenius w := by
  norm_num [markovVariation, powerVariation, system, gradient, Realization.frobenius,
    KempfNess.frobenius, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  ring

theorem gradient_isFrobeniusGradient : IsFrobeniusGradient loss system gradient := by
  refine ⟨(squaredMarkovLoss_contDiff 3 1 1 1 0 0 _).differentiable (by simp) system.coordinates, ?_⟩
  intro w
  rw [show loss = squaredMarkovLoss (n := 3) 1 0 0 (1 / 4 + Complex.I / 4) from rfl,
    squaredMarkovLoss_fderiv_apply, gradient_pairing]
  have hm : system.markov 1 0 0 - (1 / 4 + Complex.I / 4) = 1 / 2 := by
    norm_num [markov, system, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
    ring
  rw [hm]
  norm_num [Complex.mul_re]
  ring

theorem band_gradient_represents_restricted_derivative (w : KempfNess.Realization 3 1 1)
    (h02 : w.A 0 2 = 0) (h20 : w.A 2 0 = 0) :
    fderiv ℝ loss system.coordinates w.coordinates = (bandGradient.frobenius w).re := by
  rw [gradient_isFrobeniusGradient.2 w]
  norm_num [gradient, bandGradient, Realization.frobenius, KempfNess.frobenius,
    Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat, h02, h20]

theorem band_momentVariation_entry : system.momentVariation bandGradient 0 2 = -Complex.I / 2 := by
  norm_num [momentVariation, orbitAdjoint, system, bandGradient, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  ring

theorem band_orbitAdjoint_entry : system.orbitAdjoint bandGradient 0 2 = -1 / 2 - Complex.I / 4 := by
  norm_num [orbitAdjoint, system, bandGradient, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  ring

noncomputable def reachWitness : Fin 3 → (ℕ × Fin 1) →₀ ℂ :=
  ![Finsupp.single (0, 0) 1, Finsupp.single (1, 0) 1, Finsupp.single (2, 0) 1]

theorem system_reachFrame_det_re : (system.reachFrame reachWitness).det.re = 1 / 64 := by
  norm_num [Matrix.det_fin_three, reachFrame, reachWitness, reachMap_single, reachableColumn,
    system, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat, pow_two,
    Complex.mul_re, Complex.mul_im]

theorem system_minimal : system.Minimal := by
  have hc : system.Controllable := by
    apply controllable_of_reachFrame_det_ne_zero _ reachWitness
    intro he
    have hr := congrArg Complex.re he
    rw [system_reachFrame_det_re] at hr
    norm_num at hr
  have ht : Realization.transpose system = system := by
    apply (coordinateEquiv 3 1 1).injective
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [coordinateEquiv, coordinates, Realization.transpose, system]
  exact ⟨hc, by simpa only [ht] using (controllable_iff_transpose_observable _).mp hc⟩

theorem full_gradient_horizontal : system.orbitAdjoint gradient = 0 :=
  invariant_gradient_orbitAdjoint_zero loss (squaredMarkovLoss_gaugeInvariant _ _ _ _)
    system gradient gradient_isFrobeniusGradient

theorem band_not_horizontal : system.orbitAdjoint bandGradient ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 2).re) h
  dsimp only at he
  rw [band_orbitAdjoint_entry] at he
  norm_num at he

theorem band_changes_moment : system.momentVariation bandGradient ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 2).im) h
  dsimp only at he
  rw [band_momentVariation_entry] at he
  norm_num at he

theorem full_zero_markov : system.markovVariation gradient 0 0 0 = 3 / 2 - Complex.I / 2 := by
  norm_num [markovVariation, powerVariation, system, gradient, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  ring

theorem band_zero_markov : system.markovVariation bandGradient 0 0 0 = 3 / 2 - Complex.I / 2 := by
  norm_num [markovVariation, powerVariation, system, bandGradient, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  ring

theorem full_first_markov : system.markovVariation gradient 1 0 0 = 39 / 4 := by
  apply Complex.ext <;>
    norm_num [markovVariation, powerVariation, system, gradient, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat,
      Complex.mul_re, Complex.mul_im]

theorem band_first_markov : system.markovVariation bandGradient 1 0 0 = 31 / 4 := by
  apply Complex.ext <;>
    norm_num [markovVariation, powerVariation, system, bandGradient, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat,
      Complex.mul_re, Complex.mul_im]

noncomputable def balancedSystem : BalancedLocus 3 1 1 :=
  ⟨system.coordinates, system_minimal, system_balanced⟩

noncomputable def quotientLoss : TransferQuotient 3 1 1 → ℝ :=
  quotientSquaredMarkovLoss 1 0 0 (1 / 4 + Complex.I / 4)

theorem gradient_projects :
    quotientDerivative (balancedToMinimal balancedSystem) gradient.coordinates =
      quotientGradient quotientLoss (balancedProjection balancedSystem) :=
  ambientGradient_projects_to_quotientGradient loss quotientLoss balancedSystem
    (quotientSquaredMarkovLoss_pullback _ _ _ _)
    ((quotientSquaredMarkovLoss_contMDiff 3 1 1 1 0 0 _).mdifferentiableAt (by simp))
    gradient gradient_isFrobeniusGradient

theorem quotient_band_direction_not_collinear (a : ℝ) :
    quotientDerivative (balancedToMinimal balancedSystem) bandGradient.coordinates ≠
      a • quotientGradient quotientLoss (balancedProjection balancedSystem) := by
  rw [← gradient_projects]
  intro h
  have hm (k : ℕ) : system.markovVariation bandGradient k = a • system.markovVariation gradient k := by
    have ht := congrArg
      (fun ξ : TransferModel 3 1 1 =>
        ((quotientMarkovDerivative (balancedProjection balancedSystem) k).restrictScalars ℝ) ξ) h
    dsimp only at ht
    rw [map_smul] at ht
    change quotientMarkovDerivative (transferQuotientMk (balancedToMinimal balancedSystem)) k
      (quotientDerivative (balancedToMinimal balancedSystem) bandGradient.coordinates) =
        a • quotientMarkovDerivative (transferQuotientMk (balancedToMinimal balancedSystem)) k
          (quotientDerivative (balancedToMinimal balancedSystem) gradient.coordinates) at ht
    rw [quotientMarkovDerivative_apply_quotientDerivative,
      quotientMarkovDerivative_apply_quotientDerivative] at ht
    exact ht
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) (hm 0)
  have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) (hm 1)
  change (system.markovVariation bandGradient 0 0 0).re =
    (a • system.markovVariation gradient 0 0 0).re at h0
  change (system.markovVariation bandGradient 1 0 0).re =
    (a • system.markovVariation gradient 1 0 0).re at h1
  rw [full_zero_markov, band_zero_markov] at h0
  rw [full_first_markov, band_first_markov] at h1
  norm_num [Complex.real_smul, Complex.mul_re, Complex.mul_im] at h0 h1
  linarith

end KempfNess.BandedGradient
