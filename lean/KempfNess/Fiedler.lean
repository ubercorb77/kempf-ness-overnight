import KempfNess.Schur
import Mathlib.Data.Matrix.Hadamard
import Mathlib.Tactic

/-!
Exact Hadamard pole energy, its native Schur bridge, positive semidefiniteness and zero row sums.
-/

namespace KempfNess.Fiedler
open Matrix Realization GramNormal
open scoped ComplexOrder

noncomputable def interaction {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := G ⊙ G⁻¹ᵀ

noncomputable def excess {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := interaction G - 1

theorem trace_pole_pairing {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ) :
    Matrix.trace (G⁻¹ * (Matrix.diagonal l)ᴴ * G * Matrix.diagonal l) =
      star l ⬝ᵥ (interaction G *ᵥ l) := by
  have he (i : Fin n) :
      (G⁻¹ * (Matrix.diagonal l)ᴴ * G * Matrix.diagonal l) i i =
        (∑ j, G⁻¹ i j * star (l j) * G j i) * l i := by
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Master.diagonal_conjTranspose_function]
    simp only [Matrix.mul_diagonal]
  change (∑ i, (G⁻¹ * (Matrix.diagonal l)ᴴ * G * Matrix.diagonal l) i i) = _
  simp only [he, interaction, Matrix.hadamard_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem self_pairing {n : ℕ} (l : Fin n → ℂ) :
    star l ⬝ᵥ l = ((∑ i, Complex.normSq (l i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rfl

theorem trace_pole_excess {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ) :
    Matrix.trace (G⁻¹ * (Matrix.diagonal l)ᴴ * G * Matrix.diagonal l) -
      ((∑ i, ‖l i‖ ^ 2 : ℝ) : ℂ) = star l ⬝ᵥ (excess G *ᵥ l) := by
  rw [excess, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, self_pairing,
    trace_pole_pairing]
  simp only [Complex.normSq_eq_norm_sq]

theorem frobenius_conjugate_trace {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    KempfNess.frobenius (conjugate g X) (conjugate g X) =
      Matrix.trace ((frameGram g)⁻¹ * Xᴴ * frameGram g * X) := by
  rw [frameGram, inverse_gauge_gram]
  calc
    _ = Matrix.trace ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (Xᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          (g : Matrix (Fin n) (Fin n) ℂ)) * X) *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := by
      simp only [KempfNess.frobenius_eq_trace, conjugate, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]

theorem frobenius_self_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    KempfNess.frobenius M M = ((KempfNess.frobenius M M).re : ℂ) := by
  rw [KempfNess.frobenius_self_re]
  simp only [Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, KempfNess.frobenius]
  rfl

theorem positive_quadratic_native {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) (l : Fin n → ℂ) :
    star l ⬝ᵥ (excess G *ᵥ l) =
      (((KempfNess.frobenius (conjugate (Schur.positiveSqrtGauge G hG) (Matrix.diagonal l))
        (conjugate (Schur.positiveSqrtGauge G hG) (Matrix.diagonal l))).re -
          ∑ i, Complex.normSq (l i) : ℝ) : ℂ) := by
  have he := frobenius_conjugate_trace (Schur.positiveSqrtGauge G hG) (Matrix.diagonal l)
  rw [Schur.positiveSqrtGauge_gram] at he
  rw [← trace_pole_excess, ← he, frobenius_self_real]
  simp only [Complex.ofReal_sub, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem excess_isHermitian {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) : (excess G).IsHermitian := by
  apply Matrix.IsHermitian.sub _ Matrix.isHermitian_one
  change (interaction G)ᴴ = interaction G
  have hg (i j : Fin n) : star (G j i) = G i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hG.isHermitian.eq
  have hi (i j : Fin n) : star (G⁻¹ j i) = G⁻¹ i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hG.inv.isHermitian.eq
  ext i j
  simp only [Matrix.conjTranspose_apply, interaction, Matrix.hadamard_apply,
    Matrix.transpose_apply, StarMul.star_mul, hg, hi, mul_comm]

theorem excess_posSemidef {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) : (excess G).PosSemidef := by
  refine ⟨excess_isHermitian G hG, ?_⟩
  intro l
  rw [positive_quadratic_native G hG]
  apply RCLike.nonneg_iff.mpr
  constructor
  · exact sub_nonneg.mpr
      (Schur.conjugate_diagonal_frobenius_lower_bound l (Schur.positiveSqrtGauge G hG))
  · rfl

theorem excess_row_sum {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : IsUnit G.det) (i : Fin n) : (∑ j, excess G i j) = 0 := by
  have hi : (G * G⁻¹) i i = 1 := by
    simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i)
      (Matrix.mul_nonsing_inv G hG)
  have he : (∑ j, excess G i j) = (G * G⁻¹) i i - 1 := by
    simp only [excess, interaction, Matrix.sub_apply, Matrix.hadamard_apply,
      Matrix.transpose_apply, Finset.sum_sub_distrib, Matrix.mul_apply]
    simp [Matrix.one_apply]
  rw [he, hi]
  simp

theorem excess_constant_kernel {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : IsUnit G.det) : excess G *ᵥ (fun _ => 1) = 0 := by
  funext i
  simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using excess_row_sum G hG i

theorem positive_excess_row_sum {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) (i : Fin n) : (∑ j, excess G i j) = 0 :=
  excess_row_sum G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit) i

end KempfNess.Fiedler
