import KempfNess.SISOGramFactor

/-!
Coninvolution of the actual balanced SISO Gram matrix in the input-one gauge.
-/

namespace KempfNess.SISOGram
open Matrix Realization GramNormal
open scoped ComplexOrder

theorem inverse_transposeGram {n : ℕ} (s : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (↑s⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (↑s⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s : Matrix (Fin n) (Fin n) ℂ)
    (↑s⁻¹ : Matrix (Fin n) (Fin n) ℂ), Units.mul_inv, Matrix.one_mul,
    ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

theorem entriesConjugate_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    (M * N).map star = M.map star * N.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

theorem entriesConjugate_adjoint {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Mᴴ.map star = Mᵀ := by
  ext i j
  simp

theorem entriesConjugate_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Mᵀ.map star = Mᴴ := rfl

theorem transposeGram_coninvolution {n : ℕ} (s : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    let J := frameGram s *
      ((s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ))⁻¹
    J * J.map star = 1 := by
  dsimp only
  have hj : frameGram s *
      ((s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (s : Matrix (Fin n) (Fin n) ℂ)ᴴ * (↑s⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
    rw [inverse_transposeGram]
    simp only [frameGram, Matrix.mul_assoc,
      ← Matrix.mul_assoc (s : Matrix (Fin n) (Fin n) ℂ)
        (↑s⁻¹ : Matrix (Fin n) (Fin n) ℂ), Units.mul_inv, Matrix.one_mul]
  rw [hj, entriesConjugate_mul, entriesConjugate_adjoint, entriesConjugate_transpose]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (↑s⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ
    (s : Matrix (Fin n) (Fin n) ℂ)ᵀ, ← Matrix.transpose_mul, Units.mul_inv,
    Matrix.transpose_one, Matrix.one_mul, ← Matrix.conjTranspose_mul,
    Units.inv_mul, Matrix.conjTranspose_one]

theorem balanced_modal_coninvolution {n : ℕ} (v : Realization n 1 1)
    (hv : v.Minimal) (l r : Fin n → ℂ) (hl : Function.Injective l)
    (hA : v.A = Matrix.diagonal l) (hB : v.B = fun _ _ => 1)
    (hC : v.C = fun _ i => r i)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero) :
    let J := frameGram g * (Matrix.diagonal r)⁻¹
    J * J.map star = 1 := by
  obtain ⟨s, hsg, hs⟩ := balanced_modal_exists_factor v hv l r hl hA hB hC g hmu
  simpa only [hsg, hs] using transposeGram_coninvolution s

end KempfNess.SISOGram
