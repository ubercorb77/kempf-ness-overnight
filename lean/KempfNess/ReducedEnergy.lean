import KempfNess.SISOGramExponential
import KempfNess.Fiedler
import KempfNess.ProfileStationarity

/-!
Exact complex source reduced energy and its native Gram-energy identification.
-/

namespace KempfNess.ReducedEnergy
open Matrix Realization GramNormal SISOGram NormedSpace
open scoped ComplexOrder Matrix.Norms.Operator

noncomputable def sourceGram {n : ℕ} (psi : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => star (psi i)) * E * Matrix.diagonal psi

theorem sourceGram_entry {n : ℕ} (psi : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : sourceGram psi E i j = star (psi i) * E i j * psi j := by
  simp only [sourceGram, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem diagonal_inverse {n : ℕ} (psi : Fin n → ℂ) (hpsi : ∀ i, psi i ≠ 0) :
    (Matrix.diagonal psi)⁻¹ = Matrix.diagonal (fun i => (psi i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  simp [Matrix.diagonal_mul_diagonal, hpsi]

theorem sourceGram_inverse {n : ℕ} (psi : Fin n → ℂ) (hpsi : ∀ i, psi i ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    (sourceGram psi E)⁻¹ = Matrix.diagonal (fun i => (psi i)⁻¹) * E⁻¹ *
      Matrix.diagonal (fun i => (star (psi i))⁻¹) := by
  have hs (i : Fin n) : star (psi i) ≠ 0 := by simpa using hpsi i
  simp only [sourceGram, Matrix.mul_inv_rev, diagonal_inverse psi hpsi,
    diagonal_inverse (fun i => star (psi i)) hs, Matrix.mul_assoc]

theorem sourceGram_inverse_entry {n : ℕ} (psi : Fin n → ℂ) (hpsi : ∀ i, psi i ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (sourceGram psi E)⁻¹ i j = (psi i)⁻¹ * E⁻¹ i j * (star (psi j))⁻¹ := by
  rw [sourceGram_inverse psi hpsi]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem sourceGram_interaction {n : ℕ} (psi : Fin n → ℂ) (hpsi : ∀ i, psi i ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    Fiedler.interaction (sourceGram psi E) = Fiedler.interaction E := by
  ext i j
  simp only [Fiedler.interaction, Matrix.hadamard_apply, Matrix.transpose_apply,
    sourceGram_entry, sourceGram_inverse_entry psi hpsi]
  have hi : star (psi i) ≠ 0 := by simpa using hpsi i
  calc
    _ = E i j * E⁻¹ j i * (psi j * (psi j)⁻¹) *
        (star (psi i) * (star (psi i))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hpsi j), mul_inv_cancel₀ hi]; simp

theorem sourceGram_hermitian {n : ℕ} (psi : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.IsHermitian) : (sourceGram psi E).IsHermitian := by
  simpa only [sourceGram, Master.diagonal_conjTranspose_function] using
    Matrix.isHermitian_conjTranspose_mul_mul (Matrix.diagonal psi) hE

theorem canonical_input_contraction {n : ℕ} (l r psi : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (sourceGram psi E * ((canonical l r).B * (canonical l r).Bᴴ)) =
      star psi ⬝ᵥ (E *ᵥ psi) := by
  have hb : (canonical l r).B * (canonical l r).Bᴴ =
      (fun _ _ => 1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp [canonical, Matrix.mul_apply]
  rw [hb]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sourceGram_entry,
    mul_one, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem canonical_output_contraction {n : ℕ} (l r psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (E : Matrix (Fin n) (Fin n) ℂ) (ho : E * Eᵀ = 1) :
    Matrix.trace ((sourceGram psi E)⁻¹ * ((canonical l r).Cᴴ * (canonical l r).C)) =
      star psi ⬝ᵥ (E *ᵥ psi) := by
  have hc : (canonical l r).Cᴴ * (canonical l r).C =
      (fun i j => star (r i) * r j : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp [canonical, Matrix.mul_apply]
  have hi : E⁻¹ = Eᵀ := Matrix.inv_eq_right_inv ho
  have ht (i j : Fin n) : (sourceGram psi E)⁻¹ j i * (star (r i) * r j) =
      star (psi i) * (E i j * psi j) := by
    rw [sourceGram_inverse_entry psi hpsi, hi, Matrix.transpose_apply,
      ← hroot i, ← hroot j]
    have hs : star (psi i) ≠ 0 := by simpa using hpsi i
    simp only [star_pow]
    calc
      _ = star (psi i) * (E i j * psi j) *
          (star (psi i) * (star (psi i))⁻¹) * (psi j * (psi j)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hs, mul_inv_cancel₀ (hpsi j)]; simp
  rw [hc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [ht, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]

theorem canonical_pole_contraction {n : ℕ} (l psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (E : Matrix (Fin n) (Fin n) ℂ) (ho : E * Eᵀ = 1) :
    Matrix.trace ((sourceGram psi E)⁻¹ * (Matrix.diagonal l)ᴴ * sourceGram psi E *
      Matrix.diagonal l) = star l ⬝ᵥ ((E ⊙ E) *ᵥ l) := by
  rw [Fiedler.trace_pole_pairing, sourceGram_interaction psi hpsi, Fiedler.interaction,
    Matrix.inv_eq_right_inv ho, Matrix.transpose_transpose]

noncomputable def expression {n : ℕ} (l psi : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ((∑ i, ‖l i‖ ^ 2 : ℝ) : ℂ) + star l ⬝ᵥ ((E ⊙ E - 1) *ᵥ l) +
    2 * (star psi ⬝ᵥ (E *ᵥ psi))

theorem expression_eq_pairings {n : ℕ} (l psi : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    expression l psi E = star l ⬝ᵥ ((E ⊙ E) *ᵥ l) + 2 * (star psi ⬝ᵥ (E *ᵥ psi)) := by
  simp only [expression, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    Fiedler.self_pairing, Complex.normSq_eq_norm_sq]
  ring

theorem gramEnergy_complex_expression {n : ℕ} (l r psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : E.IsHermitian) (ho : E * Eᵀ = 1) :
    ((Shear.gramEnergy (canonical l r) (sourceGram psi E) : ℝ) : ℂ) =
      expression l psi E := by
  rw [Master.gramEnergy_complex_value _ _ (sourceGram_hermitian psi E hE),
    canonical_input_contraction, canonical_output_contraction l r psi hpsi hroot E ho,
    expression_eq_pairings]
  change Matrix.trace ((sourceGram psi E)⁻¹ * (Matrix.diagonal l)ᴴ * sourceGram psi E *
      Matrix.diagonal l) + _ + _ = _
  rw [canonical_pole_contraction l psi hpsi E ho]
  ring

end KempfNess.ReducedEnergy
