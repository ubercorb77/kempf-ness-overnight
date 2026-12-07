import KempfNess.BandGradientWitness
import KempfNess.QuotientFitLoss
import KempfNess.PackedCalculus
import KempfNess.TransposeGradients

/-!
# The actual packed banded gradient differs from the quotient gradient

The target matches the witness Markov data except at k=1. For every K>1 the
finite fitting loss has the stated actual gradient. The exact source reverse
loop returns its band projection divided by two. Its quotient direction is
not a real multiple of the quotient-metric gradient, including at K=2n=6.
-/

namespace KempfNess.BandedGradient

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem bandProjection_gradient : bandProjection 1 gradient = bandGradient := by
  apply (coordinateEquiv 3 1 1).injective
  ext i j
  · change (bandProjection 1 gradient).A i j = bandGradient.A i j
    rw [bandProjection_A]
    fin_cases i <;> fin_cases j <;>
      norm_num [InBand, gradient, bandGradient, Matrix.cons_val_two]
  · rfl
  · rfl

theorem system_bandProjection : bandProjection 1 system = system := by
  apply (coordinateEquiv 3 1 1).injective
  ext i j
  · change (bandProjection 1 system).A i j = system.A i j
    rw [bandProjection_A]
    fin_cases i <;> fin_cases j <;> norm_num [InBand, system, Matrix.cons_val_two]
  · rfl
  · rfl

theorem system_banded : IsBanded 1 system := by
  rw [← system_bandProjection]
  exact bandProjection_isBanded 1 system

noncomputable def fittingTarget (k : ℕ) : ℂ :=
  if k = 1 then 1 / 4 + Complex.I / 4 else system.markov k 0 0

noncomputable def fittingMatrixTarget (k : ℕ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of (fun _ _ => fittingTarget k)

noncomputable def fittingLoss (K : ℕ) : Ambient 3 1 1 → ℝ :=
  markovFitLoss K fittingMatrixTarget

theorem fittingTarget_eq (k : ℕ) (hk : k ≠ 1) : fittingMatrixTarget k = system.markov k := by
  ext i j
  fin_cases i
  fin_cases j
  simp [fittingMatrixTarget, fittingTarget, hk]

theorem fitting_gradient (K : ℕ) (hK : 1 < K) :
    IsFrobeniusGradient (fittingLoss K) system gradient := by
  refine ⟨(markovFitLoss_contDiff 3 1 1 K fittingMatrixTarget).differentiable
    (by simp) system.coordinates, ?_⟩
  intro w
  change fderiv ℝ (markovFitLoss K fittingMatrixTarget) system.coordinates w.coordinates = _
  rw [markovFitLoss_fderiv_apply]
  have hsum : (∑ k ∈ Finset.range K, KempfNess.frobenius
      (system.markov k - fittingMatrixTarget k) (system.markovVariation w k)) =
      KempfNess.frobenius (system.markov 1 - fittingMatrixTarget 1)
        (system.markovVariation w 1) := by
    apply Finset.sum_eq_single 1
    · intro k _ hk
      simp [fittingTarget_eq k hk, KempfNess.frobenius]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr hK))
  rw [hsum]
  have h := gradient_isFrobeniusGradient.2 w
  change fderiv ℝ (squaredMarkovLoss 1 0 0 (1 / 4 + Complex.I / 4))
    system.coordinates w.coordinates = _ at h
  rw [squaredMarkovLoss_fderiv_apply] at h
  simpa [KempfNess.frobenius, Fin.sum_univ_one, fittingMatrixTarget, fittingTarget] using h

theorem band_fitting_gradient (K : ℕ) (hK : 1 < K) :
    IsFrobeniusGradient (fun x => fittingLoss K (bandOperator 3 1 1 1 x)) system bandGradient := by
  simpa only [bandProjection_gradient] using
    bandProjection_isFrobeniusGradient 1 (fittingLoss K) system gradient system_banded
      (fitting_gradient K hK)

noncomputable def fittingQuotientLoss (K : ℕ) : TransferQuotient 3 1 1 → ℝ :=
  quotientMarkovFitLoss K fittingMatrixTarget

theorem fitting_gradient_projects (K : ℕ) (hK : 1 < K) :
    quotientDerivative (balancedToMinimal balancedSystem) gradient.coordinates =
      quotientGradient (fittingQuotientLoss K) (balancedProjection balancedSystem) :=
  ambientGradient_projects_to_quotientGradient (fittingLoss K) (fittingQuotientLoss K)
    balancedSystem (quotientMarkovFitLoss_pullback K fittingMatrixTarget)
    ((quotientMarkovFitLoss_contMDiff 3 1 1 K fittingMatrixTarget).mdifferentiableAt (by simp))
    gradient (fitting_gradient K hK)

theorem quotient_band_fitting_direction_not_collinear (K : ℕ) (hK : 1 < K) (a : ℝ) :
    quotientDerivative (balancedToMinimal balancedSystem) bandGradient.coordinates ≠
      a • quotientGradient (fittingQuotientLoss K) (balancedProjection balancedSystem) := by
  rw [← fitting_gradient_projects K hK, gradient_projects]
  exact quotient_band_direction_not_collinear a

noncomputable def packedSystem : PackedTridiagonal 2 :=
  ⟨0, ![Complex.I / 4, 1 / 4, 1 / 2], 0⟩

theorem packedSystem_realization : packedSystem.realization (fun _ => 1) (fun _ => 1) = system := by
  apply (coordinateEquiv 3 1 1).injective
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [PackedTridiagonal.realization, PackedTridiagonal.decode, packedSystem,
      system, coordinateEquiv, coordinates, Matrix.cons_val_two]

theorem reverse_halfGradient (K : ℕ) (hK : 1 < K) :
    reverseMarkovPass system (fun k => system.markov k - fittingMatrixTarget k) 0 K =
      gradient.smul (1 / 2) := by
  have he := (reverseMarkovPass_gradient system fittingMatrixTarget K).unique (fitting_gradient K hK)
  apply (coordinateEquiv 3 1 1).injective
  have hc := congrArg (fun v : KempfNess.Realization 3 1 1 => (1 / 2 : ℂ) • v.coordinates) he
  change (1 / 2 : ℂ) • ((2 : ℂ) •
    (reverseMarkovPass system (fun k => system.markov k - fittingMatrixTarget k) 0 K).coordinates) =
      (1 / 2 : ℂ) • gradient.coordinates at hc
  simpa only [smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using hc

noncomputable def sourceHalfGradient (K : ℕ) : PackedGradient 2 :=
  PackedGradient.lossHalfGradient packedSystem (fun _ => 1) (fun _ => 1) fittingTarget K

theorem sourceHalfGradient_eq (K : ℕ) (hK : 1 < K) :
    sourceHalfGradient K = PackedGradient.extract (gradient.smul (1 / 2)) := by
  unfold sourceHalfGradient PackedGradient.lossHalfGradient
  rw [PackedGradient.reverseLoop_eq_pass, PackedGradient.reversePass_eq_extract]
  have hr : (fun k (_ : Fin 1) (_ : Fin 1) =>
      (fun _ => (1 : ℂ)) ⬝ᵥ packedSystem.forward (fun _ => 1) k - fittingTarget k) =
      (fun k => system.markov k - fittingMatrixTarget k) := by
    funext k i j
    fin_cases i
    fin_cases j
    rw [PackedTridiagonal.forward_output, packedSystem_realization]
    rfl
  rw [hr, packedSystem_realization, reverse_halfGradient K hK]

noncomputable def sourceDirection (K : ℕ) : KempfNess.Realization 3 1 1 :=
  (sourceHalfGradient K).diagonals.realization
    (sourceHalfGradient K).input (sourceHalfGradient K).output

theorem sourceDirection_eq (K : ℕ) (hK : 1 < K) :
    sourceDirection K = bandGradient.smul (1 / 2) := by
  rw [sourceDirection, sourceHalfGradient_eq K hK]
  apply (coordinateEquiv 3 1 1).injective
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [PackedGradient.extract, PackedTridiagonal.realization, PackedTridiagonal.decode,
      gradient, bandGradient, Realization.smul, coordinateEquiv, coordinates,
      Fin.sum_univ_two, Matrix.single, Matrix.cons_val_two, Fin.ext_iff]

theorem sourceDirection_twice_coordinates (K : ℕ) (hK : 1 < K) :
    (2 : ℝ) • (sourceDirection K).coordinates = bandGradient.coordinates := by
  rw [sourceDirection_eq K hK]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Realization.smul, coordinates, bandGradient, Complex.real_smul,
      Matrix.cons_val_two] <;> ring

theorem sourceDirection_quotient_not_collinear (K : ℕ) (hK : 1 < K) (a : ℝ) :
    quotientDerivative (balancedToMinimal balancedSystem) (sourceDirection K).coordinates ≠
      a • quotientGradient (fittingQuotientLoss K) (balancedProjection balancedSystem) := by
  intro h
  have he := congrArg ((quotientDerivative (balancedToMinimal balancedSystem)).restrictScalars ℝ)
    (sourceDirection_twice_coordinates K hK)
  change (quotientDerivative (balancedToMinimal balancedSystem)).restrictScalars ℝ
      ((2 : ℝ) • (sourceDirection K).coordinates) = _ at he
  rw [map_smul] at he
  change (2 : ℝ) • quotientDerivative (balancedToMinimal balancedSystem)
      (sourceDirection K).coordinates = _ at he
  rw [h, smul_smul] at he
  exact quotient_band_fitting_direction_not_collinear K hK (2 * a) he.symm

theorem sourceDirection_momentVariation_entry (K : ℕ) (hK : 1 < K) :
    system.momentVariation (sourceDirection K) 0 2 = -Complex.I / 4 := by
  rw [sourceDirection_eq K hK]
  norm_num [momentVariation, orbitAdjoint, system, bandGradient, Realization.smul,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  ring

theorem source_banded_natural_gradient_counterexample :
    system.Minimal ∧ system.MomentZero ∧ IsBanded 1 system ∧
      IsFrobeniusGradient (fittingLoss 6) system gradient ∧
      system.momentVariation (sourceDirection 6) 0 2 = -Complex.I / 4 ∧
      ∀ a : ℝ, quotientDerivative (balancedToMinimal balancedSystem)
        (sourceDirection 6).coordinates ≠
          a • quotientGradient (fittingQuotientLoss 6) (balancedProjection balancedSystem) :=
  ⟨system_minimal, system_balanced, system_banded, fitting_gradient 6 (by norm_num),
    sourceDirection_momentVariation_entry 6 (by norm_num),
    fun a => sourceDirection_quotient_not_collinear 6 (by norm_num) a⟩

end KempfNess.BandedGradient
