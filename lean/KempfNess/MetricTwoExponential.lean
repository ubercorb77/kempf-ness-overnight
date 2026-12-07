import KempfNess.MetricTwo
import KempfNess.SkewExponential

/-! Native matrix exponentials and half-exponential gauges are the literal two-state hyperbolic matrices. -/

namespace KempfNess.MetricTwo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

noncomputable def diagonalizer : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![Complex.I, -Complex.I; 1, 1]
  inv := !![-Complex.I / 2, 1 / 2; Complex.I / 2, 1 / 2]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_sq] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_sq] <;>
      ring_nf <;> norm_num [Complex.I_sq]

theorem diagonalization (t : ℂ) :
    (diagonalizer : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![t, -t] *
      (↑diagonalizer⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (Complex.I * t) • generator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalizer, generator, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.vecHead, Matrix.vecTail] <;> ring_nf

theorem exp_generator (t : ℂ) :
    exp ℂ ((Complex.I * t) • generator) =
      !![Complex.cosh t, Complex.I * Complex.sinh t;
        -Complex.I * Complex.sinh t, Complex.cosh t] := by
  rw [← diagonalization t, Matrix.exp_units_conj, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalizer, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal,
      Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.cosh, Complex.sinh,
      Matrix.vecHead, Matrix.vecTail] <;> ring_nf <;> norm_num [Complex.I_sq]

noncomputable def hyperbolicMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cosh a : ℂ), Complex.I * (Real.sinh a : ℂ);
    -Complex.I * (Real.sinh a : ℂ), (Real.cosh a : ℂ)]

theorem exp_real_generator (a : ℝ) :
    exp ℂ ((Complex.I * (a : ℂ)) • generator) = hyperbolicMatrix a := by
  rw [exp_generator]
  simp only [hyperbolicMatrix, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]

theorem real_skew_generator (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K) :
    SkewExponential.generator K = (Complex.I * (K 0 1 : ℂ)) • generator := by
  exact skew_eq_generator _ (SkewExponential.generator_transpose K hK)

theorem exp_skew_hyperbolic (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K) :
    exp ℂ (SkewExponential.generator K) = hyperbolicMatrix (K 0 1) := by
  rw [real_skew_generator K hK, exp_real_generator]

theorem halfGauge_hyperbolic (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K) :
    (SkewExponential.halfGauge (SkewExponential.generator K) :
      Matrix (Fin 2) (Fin 2) ℂ) = hyperbolicMatrix (K 0 1 / 2) := by
  rw [SkewExponential.halfGauge_val, real_skew_generator K hK, smul_smul]
  have he : (1 / 2 : ℂ) * (Complex.I * (K 0 1 : ℂ)) =
      Complex.I * ((K 0 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [he, exp_real_generator]

theorem halfGauge_gram_hyperbolic (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K) :
    GramNormal.frameGram (SkewExponential.halfGauge (SkewExponential.generator K)) =
      hyperbolicMatrix (K 0 1) := by
  rw [SkewExponential.halfGauge_gram _ (SkewExponential.generator_hermitian K hK),
    exp_skew_hyperbolic K hK]

end KempfNess.MetricTwo
