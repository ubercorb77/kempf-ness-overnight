import KempfNess.BrockettTangent

/-! Native curve criticality is equivalent to both source symmetry equations and the epsilon commutator. -/

namespace KempfNess.Brockett

open Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator

theorem isCritical_iff_trace_skew_zero {n : ℕ}
    (u v : Fin n → ℂ) (b E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    IsCritical u v b E ↔ ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᵀ = -X →
      Matrix.trace ((gradient u v b E)ᵀ * (E * X)) = 0 := by
  constructor
  · intro h X hX
    have h0 : E * exp ℂ ((0 : ℂ) • X) = E := by simp
    have hzero := h (fun z => E * exp ℂ (z • X)) (E * X) h0
      (Filter.Eventually.of_forall (right_exp_curve_mem E X hE hX))
      (right_exp_curve_hasDerivAt_entry E X)
    have hd := value_hasDerivAt u v b (fun z => E * exp ℂ (z • X)) (E * X) 0
      (right_exp_curve_hasDerivAt_entry E X)
    simpa only [h0] using hd.unique hzero
  · intro h c D h0 hc hD
    have hx := curve_generator_skew c D E h0 hc hD
    have hz := h (Eᵀ * D) hx
    rw [curve_velocity_eq_generator E D hE] at hz
    have hd := value_hasDerivAt u v b c D 0 hD
    simpa only [h0, hz] using hd

theorem isCritical_iff_right_symmetric {n : ℕ}
    (u v : Fin n → ℂ) (b E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    IsCritical u v b E ↔ (Eᵀ * gradient u v b E)ᵀ = Eᵀ * gradient u v b E := by
  rw [isCritical_iff_trace_skew_zero u v b E hE, symmetric_iff_trace_skew_zero]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem right_symmetric_iff_left_symmetric {n : ℕ}
    (E G : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    (Eᵀ * G)ᵀ = Eᵀ * G ↔ (G * Eᵀ)ᵀ = G * Eᵀ := by
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  constructor
  · intro h
    calc
      E * Gᵀ = E * (Gᵀ * E) * Eᵀ := by
        simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = E * (Eᵀ * G) * Eᵀ := by rw [h]
      _ = G * Eᵀ := by rw [← Matrix.mul_assoc E Eᵀ G, h1, Matrix.one_mul]
  · intro h
    calc
      Gᵀ * E = Eᵀ * (E * Gᵀ) * E := by
        rw [← Matrix.mul_assoc Eᵀ E Gᵀ, h2, Matrix.one_mul]
      _ = Eᵀ * (G * Eᵀ) * E := by rw [h]
      _ = Eᵀ * G := by simp only [Matrix.mul_assoc, h2, Matrix.mul_one]

theorem isCritical_iff_left_symmetric {n : ℕ}
    (u v : Fin n → ℂ) (b E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    IsCritical u v b E ↔ (gradient u v b E * Eᵀ)ᵀ = gradient u v b E * Eᵀ := by
  rw [isCritical_iff_right_symmetric u v b E hE,
    right_symmetric_iff_left_symmetric E _ hE]

theorem diagonal_sandwich_symmetric {n : ℕ}
    (u : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ) :
    (Eᵀ * Matrix.diagonal u * E)ᵀ = Eᵀ * Matrix.diagonal u * E := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem right_gradient_formula {n : ℕ}
    (u v : Fin n → ℂ) (b E : Matrix (Fin n) (Fin n) ℂ) (epsilon : ℂ) :
    Eᵀ * gradient u v (epsilon • b) E =
      (2 : ℂ) • ((Eᵀ * Matrix.diagonal u * E) * Matrix.diagonal v) +
        epsilon • (Eᵀ * b) := by
  simp only [gradient, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]

theorem right_symmetric_iff_commutator {n : ℕ}
    (u v : Fin n → ℂ) (b E : Matrix (Fin n) (Fin n) ℂ) (epsilon : ℂ) :
    (Eᵀ * gradient u v (epsilon • b) E)ᵀ = Eᵀ * gradient u v (epsilon • b) E ↔
      (Eᵀ * Matrix.diagonal u * E) * Matrix.diagonal v -
          Matrix.diagonal v * (Eᵀ * Matrix.diagonal u * E) =
        -(epsilon / 2) • (Eᵀ * b - bᵀ * E) := by
  rw [right_gradient_formula]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose]
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      ← Matrix.mul_assoc] at hij ⊢
    linear_combination -(1 / 2 : ℂ) * hij
  · intro h
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      ← Matrix.mul_assoc] at hij ⊢
    linear_combination -(2 : ℂ) * hij

theorem isCritical_iff_commutator {n : ℕ}
    (u v : Fin n → ℂ) (b E : Matrix (Fin n) (Fin n) ℂ) (epsilon : ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    IsCritical u v (epsilon • b) E ↔
      (Eᵀ * Matrix.diagonal u * E) * Matrix.diagonal v -
          Matrix.diagonal v * (Eᵀ * Matrix.diagonal u * E) =
        -(epsilon / 2) • (Eᵀ * b - bᵀ * E) := by
  rw [isCritical_iff_right_symmetric u v (epsilon • b) E hE,
    right_symmetric_iff_commutator]

end KempfNess.Brockett

