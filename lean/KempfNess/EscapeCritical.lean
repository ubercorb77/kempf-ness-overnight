import KempfNess.EscapeSpectrum

/-! Native critical equations give both source spectral estimates in every finite dimension. -/

namespace KempfNess.Escape
open Matrix
open scoped Topology Matrix.Norms.Operator

theorem hasSpectrum_orthogonal_conjugate {n : ℕ} (u : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    HasSpectrum (Eᵀ * Matrix.diagonal u * E) u := by
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp hE).2
  have hmul := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1
  intro z
  have he : z • (1 : Matrix (Fin n) (Fin n) ℂ) - Eᵀ * Matrix.diagonal u * E =
      Eᵀ * (z • 1 - Matrix.diagonal u) * E := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hmul]
  have hd : z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal u =
      Matrix.diagonal (fun i => z - u i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, one_mul,
    mul_one, hd, Matrix.det_diagonal]

noncomputable def gapResponse {n : ℕ} (v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun E := fun i j => if i = j then 0 else (Eᵀ * b - bᵀ * E) i j / (v j - v i)
  map_add' A B := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, if_false, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_apply, Matrix.add_apply]
      ring
  map_smul' c A := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, if_false, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

theorem critical_offDiagonal_formula {n : ℕ} (u v : Fin n → ℂ)
    (hv : Function.Injective v) (b E : Matrix (Fin n) (Fin n) ℂ) (epsilon : ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ)
    (hc : Brockett.IsCritical u v (epsilon • b) E) :
    offDiagonal (Eᵀ * Matrix.diagonal u * E) =
      -(epsilon / 2) • gapResponse v b E := by
  have h := (Brockett.isCritical_iff_commutator u v b E epsilon hE).mp hc
  ext i j
  rw [offDiagonal_apply]
  by_cases hij : i = j
  · simp [hij, gapResponse]
  · simp only [hij, if_false, Matrix.smul_apply, smul_eq_mul]
    simp only [gapResponse, LinearMap.coe_mk, AddHom.coe_mk, hij, if_false]
    change (Eᵀ * Matrix.diagonal u * E) i j =
      -(epsilon / 2) * ((Eᵀ * b - bᵀ * E) i j / (v j - v i))
    have hgap : v j - v i ≠ 0 := sub_ne_zero.mpr (hv.ne (Ne.symm hij))
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul] at he
    rw [← mul_div_assoc]
    apply (eq_div_iff hgap).mpr
    simp only [Matrix.sub_apply]
    linear_combination he

theorem critical_offDiagonal_norm {n : ℕ} (u v : Fin n → ℂ)
    (hv : Function.Injective v) (b E : Matrix (Fin n) (Fin n) ℂ) (epsilon : ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ)
    (hc : Brockett.IsCritical u v (epsilon • b) E) :
    ‖offDiagonal (Eᵀ * Matrix.diagonal u * E)‖ ≤
      (‖(gapResponse v b).toContinuousLinearMap‖ / 2) * ‖epsilon‖ * ‖E‖ := by
  rw [critical_offDiagonal_formula u v hv b E epsilon hE hc, norm_smul, norm_neg, norm_div]
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  calc
    ‖epsilon‖ / 2 * ‖gapResponse v b E‖ ≤
        ‖epsilon‖ / 2 * (‖(gapResponse v b).toContinuousLinearMap‖ * ‖E‖) := by
      exact mul_le_mul_of_nonneg_left
        ((gapResponse v b).toContinuousLinearMap.le_opNorm E) (by positivity)
    _ = _ := by ring

theorem critical_spectral_bound {n : ℕ} (u v : Fin n → ℂ)
    (hv : Function.Injective v) (b : Matrix (Fin n) (Fin n) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (epsilon : ℂ) (E : Matrix (Fin n) (Fin n) ℂ),
      E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ →
      Brockett.IsCritical u v (epsilon • b) E →
      ‖Eᵀ * Matrix.diagonal u * E‖ ≤ C * (‖epsilon‖ * ‖E‖ + 1) := by
  obtain ⟨k, hk, hb⟩ := spectral_norm_bound n
  let a : ℝ := ‖(gapResponse v b).toContinuousLinearMap‖ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨k * (a + ‖u‖ + 1), mul_pos hk (by positivity), ?_⟩
  intro epsilon E hE hc
  calc
    ‖Eᵀ * Matrix.diagonal u * E‖ ≤
        k * (‖offDiagonal (Eᵀ * Matrix.diagonal u * E)‖ + ‖u‖) :=
      hb _ u (hasSpectrum_orthogonal_conjugate u E hE)
    _ ≤ k * (a * ‖epsilon‖ * ‖E‖ + ‖u‖) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (critical_offDiagonal_norm u v hv b E epsilon hE hc) _) hk.le
    _ ≤ (k * (a + ‖u‖ + 1)) * (‖epsilon‖ * ‖E‖ + 1) := by
      rw [mul_assoc k]
      apply mul_le_mul_of_nonneg_left _ hk.le
      nlinarith [mul_nonneg (norm_nonneg epsilon) (norm_nonneg E),
        mul_nonneg (norm_nonneg u) (mul_nonneg (norm_nonneg epsilon) (norm_nonneg E))]

end KempfNess.Escape


namespace KempfNess.Escape
open Matrix
open scoped Topology Matrix.Norms.Operator

theorem transpose_mem_specialOrthogonal {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    Eᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ := by
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mpr
    simpa only [Matrix.transpose_transpose] using
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp
        (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1
  · simpa only [Matrix.det_transpose] using (Matrix.mem_specialOrthogonalGroup_iff.mp hE).2

theorem critical_transpose {n : ℕ} (u v : Fin n → ℂ)
    (b E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ)
    (hc : Brockett.IsCritical u v b E) : Brockett.IsCritical v u bᵀ Eᵀ := by
  have hg : Brockett.gradient v u bᵀ Eᵀ = (Brockett.gradient u v b E)ᵀ := by
    simp only [Brockett.gradient, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hs := (Brockett.isCritical_iff_left_symmetric u v b E hE).mp hc
  rw [Brockett.isCritical_iff_right_symmetric v u bᵀ Eᵀ
    (transpose_mem_specialOrthogonal E hE), hg]
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hs.symm

theorem both_critical_spectral_bounds {n : ℕ} (u v : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (epsilon : ℂ) (E : Matrix (Fin n) (Fin n) ℂ),
      E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ →
      Brockett.IsCritical u v (epsilon • b) E →
      ‖Eᵀ * Matrix.diagonal u * E‖ ≤ C * (‖epsilon‖ * ‖E‖ + 1) ∧
      ‖E * Matrix.diagonal v * Eᵀ‖ ≤ C * (‖epsilon‖ * ‖E‖ + 1) := by
  obtain ⟨C₁,hC₁,h₁⟩ := critical_spectral_bound u v hv b
  obtain ⟨C₂,hC₂,h₂⟩ := critical_spectral_bound v u hu bᵀ
  let T := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).toLinearMap.toContinuousLinearMap
  let a : ℝ := ‖T‖ + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [norm_nonneg T]
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine ⟨C₁ + C₂ * a, add_pos hC₁ (mul_pos hC₂ ha0), ?_⟩
  intro epsilon E hE hc
  have hnonneg : 0 ≤ ‖epsilon‖ * ‖E‖ + 1 := by positivity
  constructor
  · exact (h₁ epsilon E hE hc).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hC₂.le ha0.le)) hnonneg)
  · have ht := critical_transpose u v (epsilon • b) E hE hc
    rw [Matrix.transpose_smul] at ht
    have hz := h₂ epsilon Eᵀ (transpose_mem_specialOrthogonal E hE) ht
    rw [Matrix.transpose_transpose] at hz
    have htranspose : ‖Eᵀ‖ ≤ a * ‖E‖ := by
      calc
        ‖Eᵀ‖ ≤ ‖T‖ * ‖E‖ := T.le_opNorm E
        _ ≤ a * ‖E‖ := mul_le_mul_of_nonneg_right
          (by dsimp [a]; linarith) (norm_nonneg E)
    calc
      ‖E * Matrix.diagonal v * Eᵀ‖ ≤ C₂ * (‖epsilon‖ * ‖Eᵀ‖ + 1) := hz
      _ ≤ C₂ * (a * (‖epsilon‖ * ‖E‖ + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hC₂.le
        have hm := mul_le_mul_of_nonneg_left htranspose (norm_nonneg epsilon)
        nlinarith
      _ ≤ (C₁ + C₂ * a) * (‖epsilon‖ * ‖E‖ + 1) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hnonneg

end KempfNess.Escape

