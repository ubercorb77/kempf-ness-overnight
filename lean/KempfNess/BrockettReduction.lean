import KempfNess.ReducedMinimum
import KempfNess.SpectralResidues
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! The actual realization energy as a Brockett polynomial, native special orthogonality and complex derivative. -/

namespace KempfNess.Brockett
open Matrix Realization NormedSpace
open scoped Matrix.Norms.Operator ComplexOrder

noncomputable def value {n : ℕ} (u v : Fin n → ℂ)
    (b E : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace (Matrix.diagonal u * E * Matrix.diagonal v * Eᵀ) +
    Matrix.trace (bᵀ * E)

theorem quadratic_trace {n : ℕ} (u v : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Matrix.diagonal u * E * Matrix.diagonal v * Eᵀ) =
      ∑ i, ∑ j, u i * v j * E i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem linear_trace {n : ℕ} (b E : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (bᵀ * E) = ∑ i, ∑ j, b i j * E i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem value_entries {n : ℕ} (u v : Fin n → ℂ) (b E : Matrix (Fin n) (Fin n) ℂ) :
    value u v b E = ∑ i, ∑ j, (u i * v j * E i j ^ 2 + b i j * E i j) := by
  rw [value, quadratic_trace, linear_trace]
  simp only [Finset.sum_add_distrib]

noncomputable def sourceLinear {n : ℕ} (psi : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec (fun i => 2 * star (psi i)) psi

theorem sourceLinear_rank_le_one {n : ℕ} (psi : Fin n → ℂ) : (sourceLinear psi).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le _ _

theorem sourceLinear_rank_one {n : ℕ} (psi : Fin n → ℂ) (i : Fin n) (hi : psi i ≠ 0) :
    (sourceLinear psi).rank = 1 := by
  apply vecMulVec_rank_one_of_nonzero_entry _ _ i i
  · exact mul_ne_zero (by norm_num) (by simpa using hi)
  · exact hi

theorem quadratic_weights_rank_le_one {n : ℕ} (u v : Fin n → ℂ) :
    (Matrix.vecMulVec u v).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _

theorem quadratic_weights_rank_one {n : ℕ} (u v : Fin n → ℂ)
    (i j : Fin n) (hu : u i ≠ 0) (hv : v j ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := vecMulVec_rank_one_of_nonzero_entry u v i j hu hv

theorem source_linear_trace {n : ℕ} (psi : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace ((sourceLinear psi)ᵀ * E) = 2 * (star psi ⬝ᵥ (E *ᵥ psi)) := by
  rw [linear_trace]
  simp only [sourceLinear, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem source_quadratic_trace {n : ℕ} (l : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Matrix.diagonal (star l) * E * Matrix.diagonal l * Eᵀ) =
      star l ⬝ᵥ ((E ⊙ E) *ᵥ l) := by
  rw [quadratic_trace]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Matrix.hadamard_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem reduced_expression {n : ℕ} (l psi : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    ReducedEnergy.expression l psi E = value (star l) l (sourceLinear psi) E := by
  rw [ReducedEnergy.expression_eq_pairings, value, source_quadratic_trace, source_linear_trace]

theorem script_reduced_energy {n : ℕ} (l psi : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    star l ⬝ᵥ ((E ⊙ E - 1) *ᵥ l) + 2 * (star psi ⬝ᵥ (E *ᵥ psi)) =
      value (star l) l (sourceLinear psi) E - ((∑ i, ‖l i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← reduced_expression, ReducedEnergy.expression]
  ring

theorem source_gauge_energy {n : ℕ} (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hr : ∀ i, psi i ^ 2 = r i)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (((gauge (ReducedEnergy.sourceGauge psi hp K) (SISOGram.canonical l r)).energy : ℝ) : ℂ) =
      value (star l) l (sourceLinear psi) (exp ℂ (SkewExponential.generator K)) := by
  rw [ReducedEnergy.sourceGauge_energy_complex l r psi hp hr K hK, reduced_expression]

theorem exp_skew_orthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᵀ = -H) :
    exp ℂ H * (exp ℂ H)ᵀ = 1 := by
  rw [← Matrix.exp_transpose, hH, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp ℂ H))

theorem exp_half_square {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    exp ℂ H = exp ℂ ((1/2 : ℂ) • H) * exp ℂ ((1/2 : ℂ) • H) := by
  have he : (1/2 : ℂ) • H + (1/2 : ℂ) • H = H := by rw [← add_smul]; norm_num
  rw [← Matrix.exp_add_of_commute ℂ _ _ (Commute.refl _), he]

theorem exp_skew_det_one {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᵀ = -H) :
    (exp ℂ H).det = 1 := by
  have hh : ((1/2 : ℂ) • H)ᵀ = -((1/2 : ℂ) • H) := by
    rw [Matrix.transpose_smul, hH, smul_neg]
  have hd := congrArg Matrix.det (exp_skew_orthogonal ((1/2 : ℂ) • H) hh)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  rw [exp_half_square, Matrix.det_mul]
  exact hd

theorem exp_skew_mem_specialOrthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : Hᵀ = -H) : exp ℂ H ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mpr (exp_skew_orthogonal H hH), exp_skew_det_one H hH⟩

theorem source_exp_mem_specialOrthogonal {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = -K) : exp ℂ (SkewExponential.generator K) ∈
      Matrix.specialOrthogonalGroup (Fin n) ℂ :=
  exp_skew_mem_specialOrthogonal _ (SkewExponential.generator_transpose K hK)

theorem actual_brockett_reduction {n : ℕ} (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hr : ∀ i, psi i ^ 2 = r i)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    ∃ E : Matrix (Fin n) (Fin n) ℂ,
      E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      E = exp ℂ (SkewExponential.generator K) ∧
      (((gauge (ReducedEnergy.sourceGauge psi hp K) (SISOGram.canonical l r)).energy : ℝ) : ℂ) =
        value (star l) l (sourceLinear psi) E :=
  ⟨exp ℂ (SkewExponential.generator K), source_exp_mem_specialOrthogonal K hK,
    rfl, source_gauge_energy l r psi hp hr K hK⟩

theorem value_contDiff {n : ℕ} (u v : Fin n → ℂ) (b : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℂ ⊤ (value u v b) := by
  simp only [funext (value_entries u v b)]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  let e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun E => E i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : ContDiff ℂ ⊤ (fun E : Matrix (Fin n) (Fin n) ℂ => E i j) :=
    e.toContinuousLinearMap.contDiff
  exact (contDiff_const.mul (he.pow 2)).add (contDiff_const.mul he)

noncomputable def gradient {n : ℕ} (u v : Fin n → ℂ)
    (b E : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ) • (Matrix.diagonal u * E * Matrix.diagonal v) + b

theorem gradient_entry {n : ℕ} (u v : Fin n → ℂ)
    (b E : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    gradient u v b E i j = 2 * u i * v j * E i j + b i j := by
  simp only [gradient, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

theorem value_hasDerivAt {n : ℕ} (u v : Fin n → ℂ) (b : Matrix (Fin n) (Fin n) ℂ)
    (E : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hE : ∀ i j, HasDerivAt (fun s => E s i j) (D i j) t) :
    HasDerivAt (fun s => value u v b (E s)) (Matrix.trace ((gradient u v b (E t))ᵀ * D)) t := by
  rw [linear_trace]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (((hE i j).fun_pow 2).const_mul (u i * v j)).add ((hE i j).const_mul (b i j))))
  simp only [value_entries]
  convert hd using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [gradient_entry]
  ring

end KempfNess.Brockett

