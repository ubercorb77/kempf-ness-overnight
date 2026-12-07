import KempfNess.EscapePowers
import Mathlib.LinearAlgebra.Lagrange

/-! Explicit Lagrange projections and row outer products give the source critical interpolation estimate. -/

namespace KempfNess.Escape
open Matrix
open scoped Topology Matrix.Norms.Operator

theorem lagrange_diagonal_projection {n : ℕ} (u : Fin n → ℂ)
    (hu : Function.Injective u) (i : Fin n) :
    Matrix.diagonal (Pi.single i (1 : ℂ)) =
      ∑ k ∈ Finset.range n, (Lagrange.basis Finset.univ u i).coeff k •
        Matrix.diagonal (fun j => u j ^ k) := by
  have hdegree : (Lagrange.basis Finset.univ u i).natDegree < n := by
    rw [Lagrange.natDegree_basis hu.injOn (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    have hi := i.isLt
    omega
  ext a b
  by_cases hab : a = b
  · subst b
    simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Polynomial.eval_eq_sum_range' hdegree (u a)]
    by_cases hia : i = a
    · subst a
      simp [Lagrange.eval_basis_self hu.injOn (Finset.mem_univ i)]
    · simp [Ne.symm hia,
        Lagrange.eval_basis_of_ne hia (Finset.mem_univ a)]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hab]

theorem row_outer_projection {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    Matrix.vecMulVec (E i) (E i) = Eᵀ * Matrix.diagonal (Pi.single i (1 : ℂ)) * E := by
  ext a b
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Matrix.transpose_apply,
    Pi.single_apply, Matrix.vecMulVec_apply, mul_ite, ite_mul]

theorem row_lagrange_formula {n : ℕ} (u : Fin n → ℂ) (hu : Function.Injective u)
    (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (i : Fin n) :
    Matrix.vecMulVec (E i) (E i) =
      ∑ k ∈ Finset.range n, (Lagrange.basis Finset.univ u i).coeff k •
        (Eᵀ * Matrix.diagonal u * E) ^ k := by
  rw [row_outer_projection, lagrange_diagonal_projection u hu i,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_smul, Matrix.smul_mul, diagonal_moment_pow u E hE k]

theorem row_lagrange_norm_bound {n : ℕ} (u : Fin n → ℂ) (hu : Function.Injective u)
    (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (i : Fin n) :
    ‖Matrix.vecMulVec (E i) (E i)‖ ≤
      (∑ k ∈ Finset.range n, ‖(Lagrange.basis Finset.univ u i).coeff k‖) *
        (max 1 ‖Eᵀ * Matrix.diagonal u * E‖) ^ (n - 1) := by
  rw [row_lagrange_formula u hu E hE i, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖(Eᵀ * Matrix.diagonal u * E) ^ k‖ ≤ ‖Eᵀ * Matrix.diagonal u * E‖ ^ k :=
      native_matrix_pow_norm_le _ k
    _ ≤ (max 1 ‖Eᵀ * Matrix.diagonal u * E‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k
    _ ≤ (max 1 ‖Eᵀ * Matrix.diagonal u * E‖) ^ (n - 1) :=
      pow_le_pow_right₀ (le_max_left _ _) (by have := Finset.mem_range.mp hk; omega)

end KempfNess.Escape


namespace KempfNess.Escape
open Matrix
open scoped Topology Matrix.Norms.Operator

theorem entry_norm_le_operator_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : ‖A i j‖ ≤ ‖A‖ := by
  let x : Fin n → ℂ := Pi.single j 1
  have he : (A *ᵥ x) i = A i j := by simp [x]
  calc
    ‖A i j‖ = ‖(A *ᵥ x) i‖ := by rw [he]
    _ ≤ ‖A *ᵥ x‖ := norm_le_pi_norm _ i
    _ ≤ ‖A‖ * ‖x‖ := Matrix.linfty_opNorm_mulVec A x
    _ = ‖A‖ := by simp [x, Pi.norm_single]

theorem operator_norm_le_of_entries {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i j, ‖E i j‖ ≤ r) : ‖E‖ ≤ (n : ℝ) * r := by
  change ‖fun i : Fin n => WithLp.toLp 1 (E i)‖ ≤ (n : ℝ) * r
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [PiLp.norm_eq_of_L1]
  change (∑ j, ‖E i j‖) ≤ (n : ℝ) * r
  calc
    ∑ j, ‖E i j‖ ≤ ∑ _j : Fin n, r := Finset.sum_le_sum (fun j _ => h i j)
    _ = (n : ℝ) * r := by simp

theorem operator_norm_sq_le_row_bound {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ i, ‖Matrix.vecMulVec (E i) (E i)‖ ≤ B) :
    ‖E‖ ^ 2 ≤ (n : ℝ) ^ 2 * B := by
  have hentry : ∀ i j, ‖E i j‖ ≤ Real.sqrt B := by
    intro i j
    have hs : ‖E i j‖ ^ 2 ≤ B := by
      calc
        ‖E i j‖ ^ 2 = ‖Matrix.vecMulVec (E i) (E i) j j‖ := by
          simp [Matrix.vecMulVec_apply, pow_two]
        _ ≤ ‖Matrix.vecMulVec (E i) (E i)‖ := entry_norm_le_operator_norm _ j j
        _ ≤ B := hb i
    nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg B, norm_nonneg (E i j)]
  calc
    ‖E‖ ^ 2 ≤ ((n : ℝ) * Real.sqrt B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (operator_norm_le_of_entries E _ (Real.sqrt_nonneg _) hentry) 2
    _ = (n : ℝ) ^ 2 * B := by rw [mul_pow, Real.sq_sqrt hB]

theorem interpolation_norm_bound {n : ℕ} (u : Fin n → ℂ) (hu : Function.Injective u) :
    ∃ A : ℝ, 0 < A ∧ ∀ E : Matrix (Fin n) (Fin n) ℂ,
      E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ →
      ‖E‖ ^ 2 ≤ A * (max 1 ‖Eᵀ * Matrix.diagonal u * E‖) ^ (n - 1) := by
  let c : Fin n → ℝ := fun i => ∑ k ∈ Finset.range n, ‖(Lagrange.basis Finset.univ u i).coeff k‖
  let S : ℝ := ∑ i, c i
  have hc : ∀ i, 0 ≤ c i := fun i => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hc i)
  refine ⟨(n : ℝ) ^ 2 * S + 1, by positivity, ?_⟩
  intro E hE
  let T : ℝ := (max 1 ‖Eᵀ * Matrix.diagonal u * E‖) ^ (n - 1)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hr : ∀ i, ‖Matrix.vecMulVec (E i) (E i)‖ ≤ S * T := by
    intro i
    calc
      ‖Matrix.vecMulVec (E i) (E i)‖ ≤ c i * T := row_lagrange_norm_bound u hu E hE i
      _ ≤ S * T := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)) hT
  have he := operator_norm_sq_le_row_bound E (S * T) (mul_nonneg hS hT) hr
  change ‖E‖ ^ 2 ≤ ((n : ℝ) ^ 2 * S + 1) * T
  nlinarith

theorem critical_interpolation_bound {n : ℕ} (u v : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (epsilon : ℂ) (E : Matrix (Fin n) (Fin n) ℂ),
      E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ →
      Brockett.IsCritical u v (epsilon • b) E →
      ‖E‖ ^ 2 ≤ C * (‖epsilon‖ * ‖E‖ + 1) ^ (n - 1) := by
  obtain ⟨A,hA,ha⟩ := interpolation_norm_bound u hu
  obtain ⟨B,hB,hb⟩ := critical_spectral_bound u v hv b
  let D : ℝ := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  refine ⟨A * D ^ (n - 1), mul_pos hA (pow_pos hDpos _), ?_⟩
  intro epsilon E hE hc
  have hx : 1 ≤ ‖epsilon‖ * ‖E‖ + 1 :=
    le_add_of_nonneg_left (mul_nonneg (norm_nonneg epsilon) (norm_nonneg E))
  have hm : max 1 ‖Eᵀ * Matrix.diagonal u * E‖ ≤ D * (‖epsilon‖ * ‖E‖ + 1) := by
    apply max_le
    · nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hx)]
    · exact (hb epsilon E hE hc).trans (mul_le_mul_of_nonneg_right
        (le_max_right 1 B) (by positivity))
  calc
    ‖E‖ ^ 2 ≤ A * (max 1 ‖Eᵀ * Matrix.diagonal u * E‖) ^ (n - 1) := ha E hE
    _ ≤ A * (D * (‖epsilon‖ * ‖E‖ + 1)) ^ (n - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) hA.le
    _ = (A * D ^ (n - 1)) * (‖epsilon‖ * ‖E‖ + 1) ^ (n - 1) := by rw [mul_pow, mul_assoc]

end KempfNess.Escape

