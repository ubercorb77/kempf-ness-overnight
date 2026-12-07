import KempfNess.SISOGramSource
import KempfNess.OrthogonalLog
import KempfNess.QuarticRadicals

/-!
The balanced Gram exponential formula for every consistent choice of residue square roots.
-/

namespace KempfNess.SISOGram
open Matrix Realization GramNormal NormedSpace
open scoped ComplexOrder Matrix.Norms.Operator

noncomputable def diagonalUnit {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := Matrix.diagonal d
  inv := Matrix.diagonal (fun i => (d i)⁻¹)
  val_inv := by simp [Matrix.diagonal_mul_diagonal, hd]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, hd]

theorem roots_ne_zero {n : ℕ} (r psi : Fin n → ℂ)
    (hr : ∀ i, r i ≠ 0) (hs : ∀ i, psi i ^ 2 = r i) : ∀ i, psi i ≠ 0 := by
  intro i hi
  apply hr i
  rw [← hs i, hi, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem diagonalUnit_transposeGram {n : ℕ} (r psi : Fin n → ℂ)
    (hpsi : ∀ i, psi i ≠ 0) (hs : ∀ i, psi i ^ 2 = r i) :
    (diagonalUnit psi hpsi : Matrix (Fin n) (Fin n) ℂ)ᵀ *
      (diagonalUnit psi hpsi : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal r := by
  change (Matrix.diagonal psi)ᵀ * Matrix.diagonal psi = Matrix.diagonal r
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  simp only [← sq, hs]

theorem orthogonal_quotient {n : ℕ} (s d : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hsd : (s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ) =
      (d : Matrix (Fin n) (Fin n) ℂ)ᵀ * (d : Matrix (Fin n) (Fin n) ℂ)) :
    (s * d⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).valᵀ *
      (s * d⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val = 1 := by
  calc
    _ = (↑d⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ *
        ((s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ)) *
        (↑d⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hsd, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
        ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

theorem orthogonal_frameGram_orthogonal {n : ℕ} (o : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (ho : (o : Matrix (Fin n) (Fin n) ℂ)ᵀ * (o : Matrix (Fin n) (Fin n) ℂ) = 1) :
    frameGram o * (frameGram o)ᵀ = 1 := by
  have hi : (o : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑o⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.coe_units_inv]
    exact (Matrix.inv_eq_left_inv ho).symm
  have hc := congrArg Matrix.conjTranspose ho
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at hc
  simp only [frameGram, Matrix.transpose_mul, hi, Matrix.mul_assoc,
    ← Matrix.mul_assoc (o : Matrix (Fin n) (Fin n) ℂ)
      (↑o⁻¹ : Matrix (Fin n) (Fin n) ℂ), Units.mul_inv, Matrix.one_mul]
  simpa only [Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose] using hc

theorem frameGram_right_congruence {n : ℕ} (s d : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    frameGram (s * d) = (d : Matrix (Fin n) (Fin n) ℂ)ᴴ * frameGram s *
      (d : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [frameGram, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem factor_exists_real_skew_exp {n : ℕ} (s : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (r psi : Fin n → ℂ) (hpsi : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (hs : (s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal r) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, Kᵀ = -K ∧
      frameGram s = Matrix.diagonal (fun i => star (psi i)) *
        exp ℂ (Complex.I • K.map Complex.ofReal) * Matrix.diagonal psi := by
  let d := diagonalUnit psi hpsi
  let o := s * d⁻¹
  have ho : (o : Matrix (Fin n) (Fin n) ℂ)ᵀ * (o : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    apply orthogonal_quotient s d
    exact hs.trans (diagonalUnit_transposeGram r psi hpsi hroot).symm
  obtain ⟨K, hK, he⟩ := OrthogonalLog.positive_orthogonal_exists_real_skew_exp
    (frameGram o) (gauge_gram_posDef o) (orthogonal_frameGram_orthogonal o ho)
  refine ⟨K, hK, ?_⟩
  have hod : o * d = s := by simp only [o, mul_assoc, inv_mul_cancel, mul_one]
  have hg := frameGram_right_congruence o d
  rw [hod] at hg
  rw [he]
  simpa only [d, diagonalUnit, Master.diagonal_conjTranspose_function] using hg

theorem balanced_modal_exists_real_skew_exp {n : ℕ} (v : Realization n 1 1)
    (hv : v.Minimal) (l r psi : Fin n → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (hA : v.A = Matrix.diagonal l) (hB : v.B = fun _ _ => 1)
    (hC : v.C = fun _ i => r i)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, Kᵀ = -K ∧
      frameGram g = Matrix.diagonal (fun i => star (psi i)) *
        exp ℂ (Complex.I • K.map Complex.ofReal) * Matrix.diagonal psi := by
  obtain ⟨s, hsg, hs⟩ := balanced_modal_exists_factor v hv l r hl hA hB hC g hmu
  rw [← hsg]
  exact factor_exists_real_skew_exp s r psi (roots_ne_zero r psi hr hroot) hroot hs

theorem canonical_balancedGram_exponential {n : ℕ} (l r psi : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i ^ 2 = r i)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsBalancedGram (canonical l r) G) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, Kᵀ = -K ∧
      G = Matrix.diagonal (fun i => star (psi i)) *
        exp ℂ (Complex.I • K.map Complex.ofReal) * Matrix.diagonal psi := by
  obtain ⟨g, rfl, hg⟩ := hG
  exact balanced_modal_exists_real_skew_exp (canonical l r) (canonical_minimal l r hl hr)
    l r psi hl hr hroot rfl rfl rfl g hg

theorem canonical_balancedGram_squareRoot_exp {n : ℕ} (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsBalancedGram (canonical l r) G) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, Kᵀ = -K ∧
      G = Matrix.diagonal (fun i => star (Radicals.squareRoot (r i))) *
        exp ℂ (Complex.I • K.map Complex.ofReal) *
          Matrix.diagonal (fun i => Radicals.squareRoot (r i)) :=
  canonical_balancedGram_exponential l r (fun i => Radicals.squareRoot (r i)) hl hr
    (fun i => Radicals.squareRoot_sq (r i)) G hG

end KempfNess.SISOGram
