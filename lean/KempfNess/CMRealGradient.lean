import KempfNess.CMCalculus
import KempfNess.CMAdjoint

/-!
# The four real gradient blocks in the CM source

The numerator array is the entrywise product of the conjugated state
half-gradient and inverse gaps. Row/column sums and the two transposed matvecs
are exactly the source formulas. Their real pairing is derived from the
complex variation adjoint, retaining the factor two from squared loss.
-/

namespace KempfNess.CMGradient

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable def sourceNumerator {n : ℕ} (G D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => star (G i j) * D i j)

theorem numerator_row_sum {n : ℕ} (G D : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℝ) (i : Fin n) :
    (∑ j, CMAdjoint.numeratorCoefficient G D i j * (w j : ℂ)) =
      Complex.I * ((sourceNumerator G D).mulVec (fun j => (w j : ℂ))) i := by
  simp only [CMAdjoint.numeratorCoefficient, sourceNumerator, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem numerator_column_sum {n : ℕ} (G D : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℝ) (i : Fin n) :
    (∑ j, CMAdjoint.numeratorCoefficient G D j i * (w j : ℂ)) =
      Complex.I * ((sourceNumerator G D)ᵀ.mulVec (fun j => (w j : ℂ))) i := by
  simp only [CMAdjoint.numeratorCoefficient, sourceNumerator, Matrix.of_apply,
    Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def adjointBlocks {n : ℕ} (G : SymmetricGradient.Parameters n)
    (D W : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℝ) : Parameters n :=
  let M := CMAdjoint.denominatorCoefficient G.1 D W
  let N := sourceNumerator G.1 D
  (fun i => 2 * (G.1 i i).re + 2 * ((∑ j, M i j) - ∑ j, M j i).re,
    (fun i => 2 * (G.1 i i).im),
    (fun i => 2 * (Complex.I * ((Nᵀ.mulVec (fun j => (v j : ℂ))) i -
      (N.mulVec (fun j => (v j : ℂ))) i)).re + 2 * (G.2 i 0).re),
    fun i => 2 * (Complex.I * ((N.mulVec (fun j => (u j : ℂ))) i -
      (Nᵀ.mulVec (fun j => (u j : ℂ))) i)).re + 2 * (G.2 i 0).im)

noncomputable def realPairing {n : ℕ} (g δ : Parameters n) : ℝ :=
  ∑ i : Fin n, (g.1 i * δ.1 i + g.2.1 i * δ.2.1 i +
    g.2.2.1 i * δ.2.2.1 i + g.2.2.2 i * δ.2.2.2 i)

theorem real_gradient_pairing_scalar (g b row col U V : ℂ) (dx dy du dv : ℝ) :
    2 * ((star g + row - col) * (dx : ℂ) + (Complex.I * star g) * (dy : ℂ) +
      (Complex.I * U + star b) * (du : ℂ) +
      (Complex.I * V + Complex.I * star b) * (dv : ℂ)).re =
    (2 * g.re + 2 * (row - col).re) * dx + (2 * g.im) * dy +
      (2 * (Complex.I * U).re + 2 * b.re) * du +
      (2 * (Complex.I * V).re + 2 * b.im) * dv := by
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero, zero_sub]
  ring

theorem adjointBlocks_pairing {n : ℕ} (G : SymmetricGradient.Parameters n)
    (D W : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℝ) (δ : Parameters n) :
    2 * (SymmetricGradient.pairing G
      (CMAdjoint.stateVariation D W (fun i => (u i : ℂ)) (fun i => (v i : ℂ))
        (fun i => (δ.1 i : ℂ)) (fun i => (δ.2.1 i : ℂ))
        (fun i => (δ.2.2.1 i : ℂ)) (fun i => (δ.2.2.2 i : ℂ)),
       Matrix.of (fun i (_ : Fin 1) => (δ.2.2.1 i : ℂ) + Complex.I * (δ.2.2.2 i : ℂ)))).re =
      realPairing (adjointBlocks G D W u v) δ := by
  have hb : KempfNess.frobenius G.2
      (Matrix.of (fun i (_ : Fin 1) => (δ.2.2.1 i : ℂ) + Complex.I * (δ.2.2.2 i : ℂ))) =
      ∑ i, star (G.2 i 0) * ((δ.2.2.1 i : ℂ) + Complex.I * (δ.2.2.2 i : ℂ)) := by
    simp only [KempfNess.frobenius, Matrix.of_apply, Fin.sum_univ_one]
  rw [SymmetricGradient.pairing, hb, CMAdjoint.state_and_port_adjoint]
  simp only [Complex.re_sum, Finset.mul_sum]
  unfold realPairing
  apply Finset.sum_congr rfl
  intro i _
  rw [numerator_column_sum, numerator_row_sum, numerator_row_sum, numerator_column_sum]
  simp only [← mul_sub]
  exact real_gradient_pairing_scalar (G.1 i i) (G.2 i 0)
    (∑ j, CMAdjoint.denominatorCoefficient G.1 D W i j)
    (∑ j, CMAdjoint.denominatorCoefficient G.1 D W j i)
    (((sourceNumerator G.1 D)ᵀ.mulVec (fun j => (v j : ℂ))) i -
      ((sourceNumerator G.1 D).mulVec (fun j => (v j : ℂ))) i)
    (((sourceNumerator G.1 D).mulVec (fun j => (u j : ℂ))) i -
      ((sourceNumerator G.1 D)ᵀ.mulVec (fun j => (u j : ℂ))) i)
    (δ.1 i) (δ.2.1 i) (δ.2.2.1 i) (δ.2.2.2 i)

end KempfNess.CMGradient
