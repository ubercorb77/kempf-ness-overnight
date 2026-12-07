import KempfNess.EntropyHessianSource

/-! Actual Gram velocities, orbit-operator pairing and positivity of source curve derivatives. -/

namespace KempfNess.EntropyHessian

open Matrix Realization SISOGram ReducedEnergy GramNormal
open scoped Matrix.Norms.Elementwise

theorem left_half_gauge_hasDerivAt_entry {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ =>
      (exponentialGauge (halfGenerator X) t * g : (Matrix (Fin n) (Fin n) ℂ)ˣ).val i j)
      ((halfGenerator X * g.val) i j) 0 := by
  simpa only [Units.val_mul, exponentialGauge_zero, Units.val_one,
    Matrix.mul_zero, add_zero] using
    KempfNess.hasDerivAt_matrix_mul
      (fun t => (exponentialGauge (halfGenerator X) t).val) (fun _ => g.val)
      (halfGenerator X) 0 0 (exponentialGauge_hasDerivAt_entry _)
      (fun a b => hasDerivAt_const _ _) i j

theorem left_half_gram_hasDerivAt_entry {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ = -X) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => frameGram (exponentialGauge (halfGenerator X) t * g) i j)
      ((g.valᴴ * SkewExponential.generator X * g.val) i j) 0 := by
  have hd := left_half_gauge_hasDerivAt_entry g X
  have hh (a b : Fin n) : HasDerivAt (fun t : ℝ =>
      ((exponentialGauge (halfGenerator X) t * g).val)ᴴ a b)
      ((halfGenerator X * g.val)ᴴ a b) 0 := (hd b a).star
  have he := KempfNess.hasDerivAt_matrix_mul
    (fun t => ((exponentialGauge (halfGenerator X) t * g).val)ᴴ)
    (fun t => (exponentialGauge (halfGenerator X) t * g).val)
    (halfGenerator X * g.val)ᴴ (halfGenerator X * g.val) 0 hh hd i j
  have hform : (halfGenerator X * g.val)ᴴ * g.val +
      g.valᴴ * (halfGenerator X * g.val) =
      g.valᴴ * SkewExponential.generator X * g.val := by
    rw [Matrix.conjTranspose_mul, halfGenerator_hermitian X hX]
    simp only [halfGenerator, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← add_smul]
    norm_num
  simpa only [frameGram, exponentialGauge_zero, one_mul, hform] using he

theorem source_reduced_mixed_operator {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
      ReducedEnergy.value l psi (sourceParameterCurve g X Y s t)) 0) 0 =
      (KempfNess.frobenius (X.map Complex.ofReal)
        ((symmetricSpectralFamily g l psi).orbitOperator (Y.map Complex.ofReal))).re := by
  rw [source_reduced_mixed_derivative g hg l r psi hp hroot X Y hX hY, orbitAdjoint_pairing]
  rfl

theorem source_reduced_mixed_positive {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hl : Function.Injective l) (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = -X) (hne : X ≠ 0) :
    0 < deriv (fun t : ℝ => deriv (fun s : ℝ =>
      ReducedEnergy.value l psi (sourceParameterCurve g X X s t)) 0) 0 := by
  rw [source_reduced_mixed_derivative g hg l r psi hp hroot X X hX hX]
  apply gram_self_re_pos _ (symmetricSpectralFamily_minimal g l psi hl hp).1
  intro hz
  apply hne
  ext i j
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).re) hz
  simpa only [Matrix.map_apply, Complex.ofReal_re, Matrix.zero_apply, Complex.zero_re] using he

end KempfNess.EntropyHessian
