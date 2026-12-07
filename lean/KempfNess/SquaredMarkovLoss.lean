import KempfNess.RealMarkovLoss

/-!
# Squared-error losses for actual Markov coefficients

These are nonnegative, globally smooth, gauge-invariant data-fit losses.
Their derivatives and their descent to the original quotient are explicit.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def complexMatrixEntryRealCLM {m p : ℕ} (i : Fin p) (j : Fin m) :
    Matrix (Fin p) (Fin m) ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj j : (Fin m → ℂ) →L[ℝ] ℂ).comp
    (ContinuousLinearMap.proj i : Matrix (Fin p) (Fin m) ℂ →L[ℝ] (Fin m → ℂ))

noncomputable def squaredMarkovLoss {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (target : ℂ) (x : Ambient n m p) : ℝ :=
  ‖((coordinateEquiv n m p).symm x).markov k i j - target‖ ^ 2

theorem squaredMarkovLoss_nonneg {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (target : ℂ) (x : Ambient n m p) : 0 ≤ squaredMarkovLoss k i j target x :=
  sq_nonneg _

theorem squaredMarkovLoss_contDiff (n m p k : ℕ) (i : Fin p) (j : Fin m) (target : ℂ) :
    ContDiff ℝ ⊤ (@squaredMarkovLoss n m p k i j target) :=
  (((complexMatrixEntryRealCLM i j).contDiff.comp
    ((complex_contDiff_markov_coordinates n m p k).restrict_scalars ℝ)).sub contDiff_const).norm_sq (𝕜 := ℂ)

theorem squaredMarkovLoss_gaugeInvariant {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (target : ℂ) : GaugeInvariant (@squaredMarkovLoss n m p k i j target) := by
  intro v g
  change ‖(gauge g v).markov k i j - target‖ ^ 2 = ‖v.markov k i j - target‖ ^ 2
  rw [markov_gauge]

theorem squaredMarkovLoss_fderiv_apply {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (target : ℂ) (v w : KempfNess.Realization n m p) :
    fderiv ℝ (squaredMarkovLoss k i j target) v.coordinates w.coordinates =
      2 * (star (v.markov k i j - target) * v.markovVariation w k i j).re := by
  have hd := (((complexMatrixEntryRealCLM i j).hasFDerivAt.comp v.coordinates
    ((markovCoordinates_hasFDerivAt v k).restrictScalars ℝ)).sub_const target).norm_sq
  have he : fderiv ℝ (squaredMarkovLoss k i j target) v.coordinates =
      2 • (innerSL ℝ (v.markov k i j - target)).comp
        ((complexMatrixEntryRealCLM i j).comp ((markovDerivative v k).restrictScalars ℝ)) := hd.fderiv
  rw [he]
  simp only [two_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, innerSL_apply]
  change inner ℝ (v.markov k i j - target) (markovDerivative v k w.coordinates i j) +
    inner ℝ (v.markov k i j - target) (markovDerivative v k w.coordinates i j) = _
  have hr (z u : ℂ) : inner ℝ z u = (star z * u).re := by
    rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply']
    rfl
  rw [markovDerivative_apply, hr]
  ring

noncomputable def quotientSquaredMarkovLoss {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (target : ℂ) (q : TransferQuotient n m p) : ℝ :=
  ‖quotientMarkov q k i j - target‖ ^ 2

theorem quotientSquaredMarkovLoss_contMDiff (n m p k : ℕ) (i : Fin p) (j : Fin m) (target : ℂ) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) ⊤
      (@quotientSquaredMarkovLoss n m p k i j target) := by
  have hf : ContDiff ℝ ⊤ (fun z : ℂ => ‖z - target‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℂ)
  exact hf.contMDiff.comp ((complexMatrixEntryRealCLM i j).contDiff.contMDiff.comp
    (contMDiff_complex_to_real (quotientMarkov_coefficient_contMDiff n m p k)))

theorem quotientSquaredMarkovLoss_pullback {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (target : ℂ) (v : MinimalLocus n m p) :
    quotientSquaredMarkovLoss k i j target (transferQuotientMk v) =
      squaredMarkovLoss k i j target v.val := by
  unfold quotientSquaredMarkovLoss
  rw [quotientMarkov_mk]
  rfl

end KempfNess.Realization
