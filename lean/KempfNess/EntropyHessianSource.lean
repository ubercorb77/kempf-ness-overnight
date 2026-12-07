import KempfNess.EntropyHessian
import KempfNess.MetricSpectralCalculus

/-! The literal reduced source energy on actual complex-orthogonal gauge curves. -/

namespace KempfNess.EntropyHessian

open Matrix Realization SISOGram ReducedEnergy GramNormal NormedSpace
open scoped Matrix.Norms.Operator ComplexOrder

theorem symmetricFamily_eq_canonical_gauge {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i) :
    symmetricSpectralFamily g l psi = gauge (g * diagonalUnit psi hp) (canonical l r) := by
  have hd : gauge (diagonalUnit psi hp) (canonical l r) =
      (⟨Matrix.diagonal l, (fun i _ => psi i), (fun _ i => psi i)⟩ : KempfNess.Realization n 1 1) := by
    simp only [Realization.gauge, Realization.conjugate, diagonalUnit, canonical,
      KempfNess.Realization.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · change Matrix.diagonal psi * Matrix.diagonal l *
        Matrix.diagonal (fun i => (psi i)⁻¹) = Matrix.diagonal l
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext i
      field_simp [hp i] <;> ring
    · ext i j
      simp [Matrix.diagonal_mul]
    · change Matrix.of (fun (_ : Fin 1) i => r i) * Matrix.diagonal (fun i => (psi i)⁻¹) =
        Matrix.of (fun (_ : Fin 1) i => psi i)
      ext i j
      simp only [Matrix.mul_diagonal]
      change r j * (psi j)⁻¹ = psi j
      rw [← hroot j, pow_two, mul_assoc, mul_inv_cancel₀ (hp j), mul_one]
  rw [gauge_mul, hd]
  rfl

theorem source_expression_at_orthogonal_gram {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ * (g : Matrix (Fin n) (Fin n) ℂ) = 1)
    (l r psi : Fin n → ℂ) (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i) :
    ((symmetricSpectralFamily g l psi).energy : ℂ) = expression l psi (frameGram g) := by
  rw [symmetricFamily_eq_canonical_gauge g l r psi hp hroot, Shear.gramEnergy_gauge]
  change ((Shear.gramEnergy (canonical l r) (frameGram (g * diagonalUnit psi hp)) : ℝ) : ℂ) = _
  rw [frameGram_right_congruence]
  simp only [diagonalUnit, Master.diagonal_conjTranspose_function]
  exact gramEnergy_complex_expression l r psi hp hroot (frameGram g)
    (gauge_gram_posDef g).isHermitian (orthogonal_frameGram_orthogonal g hg)

theorem source_value_at_orthogonal_gram {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ * (g : Matrix (Fin n) (Fin n) ℂ) = 1)
    (l r psi : Fin n → ℂ) (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i) :
    (expression l psi (frameGram g)).re = (symmetricSpectralFamily g l psi).energy := by
  rw [← source_expression_at_orthogonal_gram g hg l r psi hp hroot]
  rfl

theorem orthogonal_units_mul {n : ℕ} (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ * (g : Matrix (Fin n) (Fin n) ℂ) = 1)
    (hh : (h : Matrix (Fin n) (Fin n) ℂ)ᵀ * (h : Matrix (Fin n) (Fin n) ℂ) = 1) :
    (g*h : (Matrix (Fin n) (Fin n) ℂ)ˣ).valᵀ * (g*h).val = 1 := by
  calc
    _ = h.valᵀ * (g.valᵀ*g.val) * h.val := by
      simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hg, Matrix.mul_one, hh]

theorem halfGenerator_exponential_orthogonal {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = -X) (t : ℝ) :
    (exponentialGauge (halfGenerator X) t).valᵀ *
      (exponentialGauge (halfGenerator X) t).val = 1 := by
  have hs : ((t:ℂ) • halfGenerator X)ᵀ = -((t:ℂ) • halfGenerator X) := by
    simp only [halfGenerator, Matrix.transpose_smul, SkewExponential.generator_transpose X hX,
      smul_neg]
  rw [exponentialGauge_val, ← Matrix.exp_transpose, hs, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp ℂ _))

noncomputable def sourceCurveGauge {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  exponentialGauge (halfGenerator X) s * exponentialGauge (halfGenerator Y) t * g

theorem sourceCurveGauge_zero {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) : sourceCurveGauge g X Y 0 0 = g := by
  simp [sourceCurveGauge, exponentialGauge_zero]

theorem sourceCurveGauge_orthogonal {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (s t : ℝ) :
    (sourceCurveGauge g X Y s t).valᵀ * (sourceCurveGauge g X Y s t).val = 1 :=
  orthogonal_units_mul _ _ (orthogonal_units_mul _ _
    (halfGenerator_exponential_orthogonal X hX s)
    (halfGenerator_exponential_orthogonal Y hY t)) hg

noncomputable def logParameter {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℝ := (CFC.log E).map Complex.im

theorem logParameter_skew {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.PosDef) (ho : E*Eᵀ = 1) : (logParameter E)ᵀ = -logParameter E :=
  OrthogonalLog.imaginaryPart_skew _ (OrthogonalLog.positive_orthogonal_log_skew E hE ho)

theorem exp_logParameter {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.PosDef) (ho : E*Eᵀ = 1) : exp ℂ (SkewExponential.generator (logParameter E)) = E := by
  have hs := OrthogonalLog.positive_orthogonal_log_skew E hE ho
  have he := OrthogonalLog.hermitian_skew_eq_i_imaginaryPart (CFC.log E)
    (OrthogonalLog.positive_log_hermitian E) hs
  change exp ℂ (Complex.I • ((CFC.log E).map Complex.im).map Complex.ofReal) = E
  rw [← he, OrthogonalLog.positive_exp_log E hE]

theorem logParameter_exp_generator {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ = -X) : logParameter (exp ℂ (SkewExponential.generator X)) = X := by
  unfold logParameter
  rw [NormedSpace.exp_eq_exp ℂ ℝ, CFC.log_exp _ (SkewExponential.generator_hermitian X hX)]
  ext i j
  simp [SkewExponential.generator]

noncomputable def sourceParameterCurve {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  logParameter (frameGram (sourceCurveGauge g X Y s t))

theorem sourceParameterCurve_skew {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (s t : ℝ) :
    (sourceParameterCurve g X Y s t)ᵀ = -sourceParameterCurve g X Y s t :=
  logParameter_skew _ (gauge_gram_posDef _)
    (orthogonal_frameGram_orthogonal _ (sourceCurveGauge_orthogonal g hg X Y hX hY s t))

theorem sourceParameterCurve_zero {n : ℕ} (K X Y : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = -K) :
    sourceParameterCurve (SkewExponential.halfGauge (SkewExponential.generator K)) X Y 0 0 = K := by
  rw [sourceParameterCurve, sourceCurveGauge_zero, SkewExponential.halfGauge_gram _
    (SkewExponential.generator_hermitian K hK), logParameter_exp_generator K hK]

theorem source_reduced_curve_energy {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (s t : ℝ) :
    ReducedEnergy.value l psi (sourceParameterCurve g X Y s t) =
      (gauge (exponentialGauge (halfGenerator X) s)
        (gauge (exponentialGauge (halfGenerator Y) t) (symmetricSpectralFamily g l psi))).energy := by
  have ho := sourceCurveGauge_orthogonal g hg X Y hX hY s t
  rw [ReducedEnergy.value, sourceParameterCurve,
    exp_logParameter (frameGram (sourceCurveGauge g X Y s t))
      (gauge_gram_posDef _) (orthogonal_frameGram_orthogonal _ ho),
    source_value_at_orthogonal_gram _ ho l r psi hp hroot]
  simp only [symmetricSpectralFamily, sourceCurveGauge, gauge_mul]

theorem source_reduced_mixed_derivative {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
      ReducedEnergy.value l psi (sourceParameterCurve g X Y s t)) 0) 0 =
      (((symmetricSpectralFamily g l psi).orbitTangent (X.map Complex.ofReal)).frobenius
        ((symmetricSpectralFamily g l psi).orbitTangent (Y.map Complex.ofReal))).re := by
  simp only [source_reduced_curve_energy g hg l r psi hp hroot X Y hX hY]
  exact mixed_half_generator_gram _ X Y hX

end KempfNess.EntropyHessian
