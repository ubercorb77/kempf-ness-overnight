import KempfNess.LossGradients

/-!
# Smooth real losses from actual Markov coefficients

Taking the real part of a Markov entry gives a globally smooth,
gauge-invariant loss. Its actual real Frechet derivative is the real part
of the checked Markov variation. It is the pullback of a smooth loss on
the original quotient manifold.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def realMatrixEntryCLM {m p : ℕ} (i : Fin p) (j : Fin m) :
    Matrix (Fin p) (Fin m) ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((ContinuousLinearMap.proj j : (Fin m → ℂ) →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj i : Matrix (Fin p) (Fin m) ℂ →L[ℝ] (Fin m → ℂ)))

noncomputable def realMarkovLoss {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (x : Ambient n m p) : ℝ :=
  realMatrixEntryCLM i j (((coordinateEquiv n m p).symm x).markov k)

theorem realMarkovLoss_contDiff (n m p k : ℕ) (i : Fin p) (j : Fin m) :
    ContDiff ℝ ⊤ (@realMarkovLoss n m p k i j) :=
  (realMatrixEntryCLM i j).contDiff.comp
    ((complex_contDiff_markov_coordinates n m p k).restrict_scalars ℝ)

theorem realMarkovLoss_gaugeInvariant {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m) :
    GaugeInvariant (@realMarkovLoss n m p k i j) := by
  intro v g
  change realMatrixEntryCLM i j ((gauge g v).markov k) = realMatrixEntryCLM i j (v.markov k)
  rw [markov_gauge]

theorem realMarkovLoss_fderiv_apply {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (v w : KempfNess.Realization n m p) :
    fderiv ℝ (realMarkovLoss k i j) v.coordinates w.coordinates =
      (v.markovVariation w k i j).re := by
  have hd := (realMatrixEntryCLM i j).hasFDerivAt.comp v.coordinates
    ((markovCoordinates_hasFDerivAt v k).restrictScalars ℝ)
  have he : fderiv ℝ (realMarkovLoss k i j) v.coordinates =
      (realMatrixEntryCLM i j).comp ((markovDerivative v k).restrictScalars ℝ) := hd.fderiv
  rw [he]
  change (markovDerivative v k w.coordinates i j).re = _
  rw [markovDerivative_apply]

noncomputable def quotientRealMarkovLoss {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (q : TransferQuotient n m p) : ℝ := realMatrixEntryCLM i j (quotientMarkov q k)

theorem quotientRealMarkovLoss_contMDiff (n m p k : ℕ) (i : Fin p) (j : Fin m) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) ⊤ (@quotientRealMarkovLoss n m p k i j) :=
  (realMatrixEntryCLM i j).contDiff.contMDiff.comp
    (contMDiff_complex_to_real (quotientMarkov_coefficient_contMDiff n m p k))

theorem quotientRealMarkovLoss_pullback {n m p : ℕ} (k : ℕ) (i : Fin p) (j : Fin m)
    (v : MinimalLocus n m p) :
    quotientRealMarkovLoss k i j (transferQuotientMk v) = realMarkovLoss k i j v.val := by
  unfold quotientRealMarkovLoss
  rw [quotientMarkov_mk]
  rfl

end KempfNess.Realization
