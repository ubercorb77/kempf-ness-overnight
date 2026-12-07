import KempfNess.DenseGradientImplementation
import KempfNess.TransposeGradients

/-!
# The symmetric source parameterization and its metric

The independent parameters are `(A, B)`, with `C = Bᵀ`. The source's
gradient checks use the unweighted Frobenius pairing on these two blocks.
The ambient realization pairing instead pulls back with weight two on `B`.
This distinction explains the factor two in `loss_grad_sym`.
-/

namespace KempfNess.SymmetricGradient

open Matrix Realization DenseMarkov
open scoped Matrix.Norms.Elementwise

abbrev Parameters (n : ℕ) := Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin 1) ℂ

def realization {n : ℕ} (x : Parameters n) : KempfNess.Realization n 1 1 :=
  ⟨x.1, x.2, x.2ᵀ⟩

noncomputable def embeddingLinear (n : ℕ) : Parameters n →ₗ[ℂ] Ambient n 1 1 where
  toFun x := (realization x).coordinates
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def embedding (n : ℕ) : Parameters n →L[ℂ] Ambient n 1 1 :=
  (embeddingLinear n).toContinuousLinearMap

theorem embedding_apply {n : ℕ} (x : Parameters n) :
    embedding n x = (realization x).coordinates := rfl

noncomputable def pairing {n : ℕ} (x y : Parameters n) : ℂ :=
  KempfNess.frobenius x.1 y.1 + KempfNess.frobenius x.2 y.2

theorem ambient_pairing_pullback {n : ℕ} (x y : Parameters n) :
    (realization x).frobenius (realization y) =
      KempfNess.frobenius x.1 y.1 + 2 * KempfNess.frobenius x.2 y.2 := by
  simp only [Realization.frobenius, realization, KempfNess.frobenius_transpose]
  ring

theorem realization_fixed {n : ℕ} (x : Parameters n) (hx : x.1ᵀ = x.1) :
    (realization x).transpose = realization x := by
  apply (coordinateEquiv n 1 1).injective
  change (x.1ᵀ, x.2ᵀᵀ, x.2ᵀ) = (x.1, x.2, x.2ᵀ)
  rw [hx, Matrix.transpose_transpose]

theorem storedQ_eq_transpose_storedP {n K : ℕ} (x : Parameters n)
    (hx : x.1ᵀ = x.1) (k : Fin K) :
    storedQ (realization x) K k = (storedP (realization x) K k)ᵀ := by
  simp only [storedQ_eq, storedP_eq, realization, Matrix.transpose_mul, Matrix.transpose_pow, hx]

noncomputable def forwardPrefix {n K : ℕ} (x : Parameters n) (k : Fin K) :
    Matrix (Fin n) (Fin k.val) ℂ :=
  fun i j => star (storedP (realization x) K (prefixIndex k j) i 0)

theorem forwardPrefix_eq_backwardPrefix {n K : ℕ} (x : Parameters n)
    (hx : x.1ᵀ = x.1) (k : Fin K) :
    forwardPrefix x k = backwardPrefix (realization x) k := by
  ext i j
  simp only [forwardPrefix, backwardPrefix, storedQ_eq_transpose_storedP x hx,
    Matrix.transpose_apply]

noncomputable def convolutionAt {n : ℕ} (x : Parameters n) (r : ℕ → ℂ) (K k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  if hk : k < K then
    r k • (forwardPrefix x ⟨k, hk⟩ * forwardReversePrefix (realization x) ⟨k, hk⟩)
  else 0

theorem convolutionAt_eq {n : ℕ} (x : Parameters n) (hx : x.1ᵀ = x.1)
    (r : ℕ → ℂ) (K k : ℕ) :
    convolutionAt x r K k = arrayConvolutionAt (realization x) r K k := by
  simp only [convolutionAt, arrayConvolutionAt, arrayConvolution,
    forwardPrefix_eq_backwardPrefix x hx]

noncomputable def sourceSymmetrize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (2⁻¹ : ℂ) • ((2 : ℂ) • ((2⁻¹ : ℂ) • (M + Mᵀ)))

theorem sourceSymmetrize_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    sourceSymmetrize M = (2⁻¹ : ℂ) • (M + Mᵀ) := by
  simp only [sourceSymmetrize, smul_smul]
  norm_num

theorem sourceSymmetrize_fixed {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : Mᵀ = M) :
    sourceSymmetrize M = M := by
  rw [sourceSymmetrize_eq, hM, ← two_smul ℂ M, smul_smul]
  norm_num

theorem sourceSymmetrize_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (sourceSymmetrize M)ᵀ = sourceSymmetrize M := by
  rw [sourceSymmetrize_eq]
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

noncomputable def sourceGradient {n : ℕ} (x : Parameters n) (r : ℕ → ℂ) (K : ℕ) :
    Parameters n :=
  (sourceSymmetrize (skipZeroLoop (convolutionAt x r K) K),
    (2 : ℂ) • Matrix.of (fun i (_ : Fin 1) =>
      ∑ k : Fin K, r k.val * star (storedP (realization x) K k i 0)))

noncomputable def fitLoss (n K : ℕ) (target : ℕ → ℂ) (x : Parameters n) : ℝ :=
  markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k) (embedding n x)

theorem fitLoss_eq_sourceLoss {n : ℕ} (x : Parameters n) (target : ℕ → ℂ) (K : ℕ) :
    fitLoss n K target x = sourceLoss (realization x) target K :=
  (sourceLoss_eq (realization x) target K).symm

theorem fitLoss_contDiff (n K : ℕ) (target : ℕ → ℂ) : ContDiff ℝ ⊤ (fitLoss n K target) :=
  (markovFitLoss_contDiff n 1 1 K (fun k (_ : Fin 1) (_ : Fin 1) => target k)).comp
    ((embedding n).contDiff.restrict_scalars ℝ)

theorem dense_halfGradient_fixed {n : ℕ} (x : Parameters n) (hx : x.1ᵀ = x.1)
    (target : ℕ → ℂ) (K : ℕ) :
    (DenseMarkov.sourceGradient (realization x)
      (fun k => (realization x).markov k 0 0 - target k) K).transpose =
    DenseMarkov.sourceGradient (realization x)
      (fun k => (realization x).markov k 0 0 - target k) K := by
  let G := DenseMarkov.sourceGradient (realization x)
    (fun k => (realization x).markov k 0 0 - target k) K
  have hG := transpose_fixed_gradient (markovFitLoss_transposeInvariant n K
    (fun k _ _ => target k)) (realization_fixed x hx)
      (sourceGradient_is_halfGradient (realization x) target K)
  change (G.smul 2).transpose = G.smul 2 at hG
  apply (coordinateEquiv n 1 1).injective
  ext i j
  · have h := congrArg (fun v : KempfNess.Realization n 1 1 => v.A i j) hG
    change (2 : ℂ) * G.A j i = 2 * G.A i j at h
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h
  · have h := congrArg (fun v : KempfNess.Realization n 1 1 => v.B i j) hG
    change (2 : ℂ) * G.C j i = 2 * G.B i j at h
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h
  · have h := congrArg (fun v : KempfNess.Realization n 1 1 => v.C i j) hG
    change (2 : ℂ) * G.B j i = 2 * G.C i j at h
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h

theorem sourceGradient_eq_dense {n : ℕ} (x : Parameters n) (hx : x.1ᵀ = x.1)
    (target : ℕ → ℂ) (K : ℕ) :
    sourceGradient x (fun k => (realization x).markov k 0 0 - target k) K =
      let G := DenseMarkov.sourceGradient (realization x)
        (fun k => (realization x).markov k 0 0 - target k) K
      (G.A, (2 : ℂ) • G.B) := by
  let G := DenseMarkov.sourceGradient (realization x)
    (fun k => (realization x).markov k 0 0 - target k) K
  have hg := dense_halfGradient_fixed x hx target K
  have hA : G.Aᵀ = G.A := congrArg KempfNess.Realization.A hg
  have hB : G.Cᵀ = G.B := congrArg KempfNess.Realization.B hg
  apply Prod.ext
  · change sourceSymmetrize (skipZeroLoop
      (convolutionAt x (fun k => (realization x).markov k 0 0 - target k) K) K) = G.A
    rw [show convolutionAt x (fun k => (realization x).markov k 0 0 - target k) K =
        arrayConvolutionAt (realization x) (fun k => (realization x).markov k 0 0 - target k) K
      from funext (convolutionAt_eq x hx _ K)]
    exact sourceSymmetrize_fixed G.A hA
  · change (2 : ℂ) • G.Cᵀ = (2 : ℂ) • G.B
    rw [hB]

theorem fitLoss_fderiv_apply {n : ℕ} (x y : Parameters n) (hx : x.1ᵀ = x.1)
    (target : ℕ → ℂ) (K : ℕ) :
    fderiv ℝ (fitLoss n K target) x y =
      2 * (pairing (sourceGradient x (fun k => (realization x).markov k 0 0 - target k) K) y).re := by
  let G := DenseMarkov.sourceGradient (realization x)
    (fun k => (realization x).markov k 0 0 - target k) K
  have hG := sourceGradient_is_halfGradient (realization x) target K
  have hd := hG.1.hasFDerivAt.comp x ((embedding n).restrictScalars ℝ).hasFDerivAt
  change HasFDerivAt (fitLoss n K target) _ x at hd
  rw [hd.fderiv]
  change fderiv ℝ (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k))
    (realization x).coordinates (realization y).coordinates = _
  rw [hG.2, Realization.frobenius_smul_left, sourceGradient_eq_dense x hx]
  have hC : G.Bᵀ = G.C := congrArg KempfNess.Realization.C (dense_halfGradient_fixed x hx target K)
  change (star (2 : ℂ) * G.frobenius (realization y)).re =
    2 * (pairing (G.A, (2 : ℂ) • G.B) y).re
  simp only [Realization.frobenius, realization, ← hC, KempfNess.frobenius_transpose,
    pairing, KempfNess.frobenius_smul_left]
  norm_num [Complex.mul_re, Complex.add_re]
  ring

theorem fitLoss_fderiv_induced_metric {n : ℕ} (x y : Parameters n) (hx : x.1ᵀ = x.1)
    (target : ℕ → ℂ) (K : ℕ) :
    let G := DenseMarkov.sourceGradient (realization x)
      (fun k => (realization x).markov k 0 0 - target k) K
    fderiv ℝ (fitLoss n K target) x y =
      2 * ((realization (G.A, G.B)).frobenius (realization y)).re := by
  dsimp only
  rw [fitLoss_fderiv_apply x y hx, sourceGradient_eq_dense x hx, ambient_pairing_pullback]
  simp only [pairing, KempfNess.frobenius_smul_left]
  norm_num

theorem source_euler_symmetric {n : ℕ} (x : Parameters n) (hx : x.1ᵀ = x.1)
    (r : ℕ → ℂ) (K : ℕ) (η : ℝ) :
    (realization (x - (η : ℂ) • sourceGradient x r K)).transpose =
      realization (x - (η : ℂ) • sourceGradient x r K) := by
  apply realization_fixed
  change (x.1 - (η : ℂ) • (sourceGradient x r K).1)ᵀ =
    x.1 - (η : ℂ) • (sourceGradient x r K).1
  rw [Matrix.transpose_sub, Matrix.transpose_smul, hx]
  exact congrArg (fun M => x.1 - (η : ℂ) • M) (sourceSymmetrize_transpose _)

end KempfNess.SymmetricGradient
