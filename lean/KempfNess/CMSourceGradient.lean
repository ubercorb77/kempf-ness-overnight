import KempfNess.CMSource
import KempfNess.CMRealGradient

/-!
# The CM source gradient is the actual real loss derivative

This composes the checked symmetric source routine with the actual CM
builder and its Frechet derivative. The four real blocks use exactly the
source row/column sums, transposed matvecs, diagonal real/imaginary parts,
and the returned symmetric port half-gradient.
-/

namespace KempfNess.CMGradient

open Matrix Realization
open scoped Matrix.Norms.Elementwise

noncomputable def fitLoss (n K : ℕ) (target : ℕ → ℂ) (θ : Parameters n) : ℝ :=
  SymmetricGradient.fitLoss n K target (sourcePair θ)

theorem fitLoss_eq_sourceLoss {n : ℕ} (θ : Parameters n) (target : ℕ → ℂ) (K : ℕ) :
    fitLoss n K target θ = DenseMarkov.sourceLoss (SymmetricGradient.realization (sourcePair θ))
      target K := SymmetricGradient.fitLoss_eq_sourceLoss (sourcePair θ) target K

theorem fitLoss_eq_native {n : ℕ} (θ : Parameters n) (target : ℕ → ℂ) (K : ℕ) :
    fitLoss n K target θ =
      markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k) (parameterMap n θ) := by
  change markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k)
    (SymmetricGradient.realization (sourcePair θ)).coordinates = _
  rw [sourceRealization_eq]
  rfl

theorem fitLoss_contDiffAt {n : ℕ} (θ : Parameters n) (hx : Function.Injective θ.1)
    (target : ℕ → ℂ) (K : ℕ) : ContDiffAt ℝ ⊤ (fitLoss n K target) θ :=
  (SymmetricGradient.fitLoss_contDiff n K target).contDiffAt.comp θ (sourcePair_contDiffAt θ hx)

noncomputable def sourceHalfGradient {n : ℕ} (θ : Parameters n) (target : ℕ → ℂ) (K : ℕ) :
    SymmetricGradient.Parameters n :=
  SymmetricGradient.sourceGradient (sourcePair θ)
    (fun k => (SymmetricGradient.realization (sourcePair θ)).markov k 0 0 - target k) K

noncomputable def sourceGradient {n : ℕ} (θ : Parameters n) (target : ℕ → ℂ) (K : ℕ) :
    Parameters n :=
  adjointBlocks (sourceHalfGradient θ target K)
    (complexify (inverseGap θ.1)) (complexify (wedge θ.2.2.1 θ.2.2.2)) θ.2.2.1 θ.2.2.2

theorem fitLoss_fderiv_apply {n : ℕ} (θ δ : Parameters n) (hx : Function.Injective θ.1)
    (target : ℕ → ℂ) (K : ℕ) :
    fderiv ℝ (fitLoss n K target) θ δ = realPairing (sourceGradient θ target K) δ := by
  have hd := ((SymmetricGradient.fitLoss_contDiff n K target).differentiable (by simp)
    (sourcePair θ)).hasFDerivAt.comp θ
      ((sourcePair_contDiffAt θ hx).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (fitLoss n K target) _ θ at hd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, sourcePair_fderiv_apply θ δ hx,
    SymmetricGradient.fitLoss_fderiv_apply (sourcePair θ) (sourceVariation θ δ)
      (sourcePair_symmetric θ) target K]
  exact adjointBlocks_pairing (sourceHalfGradient θ target K)
    (complexify (inverseGap θ.1)) (complexify (wedge θ.2.2.1 θ.2.2.2)) θ.2.2.1 θ.2.2.2 δ

theorem sourceGradient_actual_derivative {n : ℕ} (θ : Parameters n)
    (hx : Function.Injective θ.1) (target : ℕ → ℂ) (K : ℕ) :
    DifferentiableAt ℝ (fitLoss n K target) θ ∧
      ∀ δ, fderiv ℝ (fitLoss n K target) θ δ = realPairing (sourceGradient θ target K) δ :=
  ⟨(fitLoss_contDiffAt θ hx target K).differentiableAt (by simp),
    fun δ => fitLoss_fderiv_apply θ δ hx target K⟩

end KempfNess.CMGradient
