import KempfNess.MetricSpectralParity
import KempfNess.Fiedler

/-! The Gram matrix of the actual source pole/residue lifts has the stated two diagonal blocks. -/

namespace KempfNess.Realization

open Matrix GramNormal

theorem conjugate_frobenius_pairing {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    KempfNess.frobenius (conjugate g X) (conjugate g Y) =
      Matrix.trace ((frameGram g)⁻¹ * Xᴴ * frameGram g * Y) := by
  rw [frameGram, inverse_gauge_gram]
  calc
    _ = Matrix.trace ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (Xᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          (g : Matrix (Fin n) (Fin n) ℂ)) * Y) *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := by
      simp only [KempfNess.frobenius_eq_trace, conjugate, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]

theorem trace_pole_bilinear {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (l k : Fin n → ℂ) :
    Matrix.trace (G⁻¹ * (Matrix.diagonal l)ᴴ * G * Matrix.diagonal k) =
      star l ⬝ᵥ (Fiedler.interaction G *ᵥ k) := by
  have he (i : Fin n) :
      (G⁻¹ * (Matrix.diagonal l)ᴴ * G * Matrix.diagonal k) i i =
        (∑ j, G⁻¹ i j * star (l j) * G j i) * k i := by
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Master.diagonal_conjTranspose_function]
    simp only [Matrix.mul_diagonal]
  change (∑ i, (G⁻¹ * (Matrix.diagonal l)ᴴ * G * Matrix.diagonal k) i i) = _
  simp only [he, Fiedler.interaction, Matrix.hadamard_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem conjugate_diagonal_pairing {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l k : Fin n → ℂ) :
    KempfNess.frobenius (conjugate g (Matrix.diagonal l))
      (conjugate g (Matrix.diagonal k)) =
    star l ⬝ᵥ (Fiedler.interaction (frameGram g) *ᵥ k) := by
  rw [conjugate_frobenius_pairing, trace_pole_bilinear]

theorem column_gauge_pairing {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (psi phi : Fin n → ℂ) :
    KempfNess.frobenius
      ((g : Matrix (Fin n) (Fin n) ℂ) * (Matrix.of (fun i (_ : Fin 1) => psi i)))
      ((g : Matrix (Fin n) (Fin n) ℂ) * (Matrix.of (fun i (_ : Fin 1) => phi i))) =
    star psi ⬝ᵥ (frameGram g *ᵥ phi) := by
  rw [KempfNess.frobenius_mul_left, ← Matrix.mul_assoc]
  simp [KempfNess.frobenius, frameGram, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem row_gauge_pairing {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (psi phi : Fin n → ℂ) :
    KempfNess.frobenius
      ((Matrix.of (fun (_ : Fin 1) i => psi i)) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
      ((Matrix.of (fun (_ : Fin 1) i => phi i)) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) =
    star psi ⬝ᵥ ((frameGram g)⁻¹ᵀ *ᵥ phi) := by
  rw [KempfNess.frobenius_mul_right, Matrix.mul_assoc, ← inverse_gauge_gram]
  simp [KempfNess.frobenius, frameGram, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    mul_comm]

theorem symmetricSpectralFamily_pairing {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l k psi phi : Fin n → ℂ) :
    (symmetricSpectralFamily g l psi).frobenius (symmetricSpectralFamily g k phi) =
      star l ⬝ᵥ (Fiedler.interaction (frameGram g) *ᵥ k) +
      star psi ⬝ᵥ ((frameGram g + (frameGram g)⁻¹ᵀ) *ᵥ phi) := by
  change KempfNess.frobenius (conjugate g (Matrix.diagonal l))
    (conjugate g (Matrix.diagonal k)) +
    KempfNess.frobenius
      ((g : Matrix (Fin n) (Fin n) ℂ) * (Matrix.of (fun i (_ : Fin 1) => psi i)))
      ((g : Matrix (Fin n) (Fin n) ℂ) * (Matrix.of (fun i (_ : Fin 1) => phi i))) +
    KempfNess.frobenius
      ((Matrix.of (fun (_ : Fin 1) i => psi i)) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
      ((Matrix.of (fun (_ : Fin 1) i => phi i)) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) = _
  rw [conjugate_diagonal_pairing, column_gauge_pairing, row_gauge_pairing,
    Matrix.add_mulVec, dotProduct_add, add_assoc]

noncomputable def spectralCoordinateLift {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (psi : Fin n → ℂ) :
    Fin n ⊕ Fin n → KempfNess.Realization n 1 1
  | Sum.inl i => symmetricSpectralFamily g (Pi.single i 1) 0
  | Sum.inr i => symmetricSpectralFamily g 0 (Pi.single i ((2 * psi i)⁻¹))

noncomputable def spectralLiftGram {n : ℕ} (psi : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (E ⊙ E⁻¹ᵀ) 0 0
    (fun i j => (E i j + E⁻¹ j i) / (4 * star (psi i) * psi j))

theorem spectralCoordinateLift_gram {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (i j : Fin n ⊕ Fin n) :
    (spectralCoordinateLift g psi i).frobenius (spectralCoordinateLift g psi j) =
      spectralLiftGram psi (frameGram g) i j := by
  classical
  rcases i with i | i <;> rcases j with j | j <;>
    simp [spectralCoordinateLift, symmetricSpectralFamily_pairing, spectralLiftGram,
      Fiedler.interaction, dotProduct, Matrix.mulVec, Pi.single_apply, apply_ite]
  have hi : star (psi i) ≠ 0 := by simpa using hpsi i
  field_simp [hi, hpsi j]
  ring

theorem spectralCoordinateLift_transpose {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (psi : Fin n → ℂ) (i : Fin n ⊕ Fin n) :
    (spectralCoordinateLift g psi i).transpose = spectralCoordinateLift g psi i := by
  cases i <;> exact symmetricSpectralFamily_transpose g hg _ _

end KempfNess.Realization
