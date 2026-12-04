import KempfNess.SymmetricUnitary

/-!
# Takagi factorization in the symmetric unitary case

Only the case needed for reciprocal balanced realizations is asserted:
`G = qᵀ q` with `q` unitary. Scalar square roots are supplied by algebraic
closedness of the complex numbers, and their unit norm is proved.
-/

namespace KempfNess

open Matrix

theorem symmetric_unitary_factorization {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (hs : Gᵀ = G) (hu : Gᴴ * G = 1) :
    ∃ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (q : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑q⁻¹ ∧
      (q : Matrix (Fin n) (Fin n) ℂ)ᵀ * (q : Matrix (Fin n) (Fin n) ℂ) = G := by
  classical
  obtain ⟨O, z, hG⟩ := symmetric_unitary_orthogonal_diagonalization G hs hu
  have hOO : complexify O.valᵀ * complexify O.val = 1 := by
    rw [← complexify_mul, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp O.property,
      complexify_one]
  let Q : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨complexify O.val, Matrix.mem_unitaryGroup_iff'.mpr
      (by change (complexify O.val)ᴴ * complexify O.val = 1
          rw [complexify_conjTranspose]; exact hOO)⟩
  let U : Matrix.unitaryGroup (Fin n) ℂ := ⟨G, Matrix.mem_unitaryGroup_iff'.mpr hu⟩
  have hQi : (Q⁻¹).val = complexify O.valᵀ := complexify_conjTranspose O.val
  have hD : (Q⁻¹ * U * Q).val = Matrix.diagonal z := by
    change (Q⁻¹).val * G * complexify O.val = Matrix.diagonal z
    rw [hQi, hG]
    calc
      _ = (complexify O.valᵀ * complexify O.val) * Matrix.diagonal z *
          (complexify O.valᵀ * complexify O.val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hOO, Matrix.one_mul, Matrix.mul_one]
  have hdunit : (Matrix.diagonal z)ᴴ * Matrix.diagonal z = 1 := by
    rw [← hD]
    exact Matrix.mem_unitaryGroup_iff'.mp (Q⁻¹ * U * Q).property
  have hz : ∀ i, Complex.normSq (z i) = 1 := by
    intro i
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self]
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hdunit
    simpa [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] using h
  choose r hr using (fun i => IsAlgClosed.exists_eq_mul_self (z i))
  have hrnorm : ∀ i, Complex.normSq (r i) = 1 := by
    intro i
    have h : Complex.normSq (r i) * Complex.normSq (r i) = 1 := by
      rw [← map_mul, ← hr i]
      exact hz i
    nlinarith [Complex.normSq_nonneg (r i)]
  have hrstar : ∀ i, star (r i) * r i = 1 := by
    intro i
    change starRingEnd ℂ (r i) * r i = 1
    rw [← Complex.normSq_eq_conj_mul_self, hrnorm i]
    rfl
  let R : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.diagonal r, Matrix.mem_unitaryGroup_iff'.mpr (by
      change (Matrix.diagonal r)ᴴ * Matrix.diagonal r = 1
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext hrstar))⟩
  have hrr : Matrix.diagonal r * Matrix.diagonal r = Matrix.diagonal z := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext (fun i => (hr i).symm))
  have hq : (R * Q⁻¹).val = Matrix.diagonal r * complexify O.valᵀ := by
    change Matrix.diagonal r * (Q⁻¹).val = _
    rw [hQi]
  refine ⟨unitary.toUnits (R * Q⁻¹), rfl, ?_⟩
  change (R * Q⁻¹).valᵀ * (R * Q⁻¹).val = G
  rw [hq, Matrix.transpose_mul, Matrix.diagonal_transpose,
    complexify_transpose, Matrix.transpose_transpose]
  calc
    _ = complexify O.val * (Matrix.diagonal r * Matrix.diagonal r) *
        complexify O.valᵀ := by simp only [Matrix.mul_assoc]
    _ = G := by rw [hrr, ← hG]

end KempfNess
