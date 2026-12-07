import KempfNess.EscapeCritical

/-! Actual orthogonal conjugation, diagonal powers and both natural-power norm bounds. -/

namespace KempfNess.Escape
open Matrix
open scoped Topology Matrix.Norms.Operator

theorem orthogonal_conjugate_pow {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (k : ℕ) :
    Eᵀ * A ^ k * E = (Eᵀ * A * E) ^ k := by
  let g : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨Eᵀ, E, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1⟩
  exact Realization.conjugate_pow g A k

theorem diagonal_moment_pow {n : ℕ} (u : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (k : ℕ) :
    Eᵀ * Matrix.diagonal (fun i => u i ^ k) * E =
      (Eᵀ * Matrix.diagonal u * E) ^ k := by
  change Eᵀ * Matrix.diagonal (u ^ k) * E = _
  rw [← Matrix.diagonal_pow]
  exact orthogonal_conjugate_pow E (Matrix.diagonal u) hE k

theorem native_matrix_pow_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  by_cases hn : n = 0
  · subst n
    have hzero : A ^ k = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  · haveI : NeZero n := ⟨hn⟩
    exact norm_pow_le A k

theorem all_moment_norm_bounds {n : ℕ} (u v : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (epsilon : ℂ) (E : Matrix (Fin n) (Fin n) ℂ),
      E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ →
      Brockett.IsCritical u v (epsilon • b) E → ∀ k : ℕ,
      ‖Eᵀ * Matrix.diagonal (fun i => u i ^ k) * E‖ ≤
        (C * (‖epsilon‖ * ‖E‖ + 1)) ^ k ∧
      ‖E * Matrix.diagonal (fun i => v i ^ k) * Eᵀ‖ ≤
        (C * (‖epsilon‖ * ‖E‖ + 1)) ^ k := by
  obtain ⟨C,hC,hb⟩ := both_critical_spectral_bounds u v hu hv b
  refine ⟨C,hC,?_⟩
  intro epsilon E hE hc k
  have h := hb epsilon E hE hc
  constructor
  · rw [diagonal_moment_pow u E hE k]
    exact (native_matrix_pow_norm_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _) h.1 k)
  · have he := diagonal_moment_pow v Eᵀ (transpose_mem_specialOrthogonal E hE) k
    rw [Matrix.transpose_transpose] at he
    rw [he]
    exact (native_matrix_pow_norm_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _) h.2 k)

end KempfNess.Escape

