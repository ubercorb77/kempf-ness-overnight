import KempfNess.LossGradients

/-!
# The open-locus gradient is the actual Euclidean gradient

The inherited minimal-locus chart uses ambient coordinates. Its local loss
expression has a real Frechet derivative, and the constructed gradient
represents exactly that derivative in the Frobenius pairing. This verifies
the Euclidean interpretation without assuming a global extension of a loss.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def minimalLossCoordinates {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : MinimalLocus n m p) (x : Ambient n m p) : ℝ :=
  E (transferQuotientMk ((chartAt (Ambient n m p) v).symm x))

theorem minimalLossCoordinates_agrees {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : MinimalLocus n m p) :
    (fun w : MinimalLocus n m p => minimalLossCoordinates E v w.val) =ᶠ[𝓝 v]
      (E ∘ transferQuotientMk) := by
  have he := (minimal_chartAt_symm_eventuallyEq v).comp_tendsto
    (continuous_subtype_val.continuousAt (x := v))
  filter_upwards [he] with w hw
  change (((chartAt (Ambient n m p) v).symm w.val).val) = w.val at hw
  exact congrArg (E ∘ transferQuotientMk) (Subtype.ext hw)

theorem minimalLossCoordinates_differentiableAt {n m p : ℕ}
    (E : TransferQuotient n m p → ℝ) (v : MinimalLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v)) :
    DifferentiableAt ℝ (minimalLossCoordinates E v) v.val := by
  have hd := hE.comp v ((transferQuotientMk_real_contMDiff n m p).mdifferentiableAt (by simp))
  have he := (mdifferentiableAt_iff_source_of_mem_source
    (I := 𝓘(ℝ, Ambient n m p)) (I' := 𝓘(ℝ)) (f := E ∘ transferQuotientMk)
    (mem_chart_source (Ambient n m p) v)).mp hd
  simpa only [mfld_simps, minimal_chartAt_apply, mdifferentiableWithinAt_univ,
    mdifferentiableAt_iff_differentiableAt, Function.comp_def, minimalLossCoordinates] using he

theorem minimalLossCoordinates_fderiv {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : MinimalLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v)) :
    fderiv ℝ (minimalLossCoordinates E v) v.val =
      mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ)) (E ∘ transferQuotientMk) v := by
  have hd := hE.comp v ((transferQuotientMk_real_contMDiff n m p).mdifferentiableAt (by simp))
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, minimal_chartAt_apply, fderivWithin_univ]
  rfl

theorem minimalLossGradient_isFrobeniusGradient {n m p : ℕ}
    (E : TransferQuotient n m p → ℝ) (v : MinimalLocus n m p)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk v)) :
    IsFrobeniusGradient (minimalLossCoordinates E v) (minimalRealization v) (minimalLossGradient E v) := by
  refine ⟨minimalLossCoordinates_differentiableAt E v hE, ?_⟩
  intro w
  change fderiv ℝ (minimalLossCoordinates E v) v.val w.coordinates = _
  rw [minimalLossCoordinates_fderiv E v hE]
  exact (minimalLossGradient_spec E v w).symm

end KempfNess.Realization
