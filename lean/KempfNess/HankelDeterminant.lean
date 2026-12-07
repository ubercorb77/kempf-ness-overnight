import KempfNess.HankelSpectral
import KempfNess.SISOGramSource
import Mathlib.LinearAlgebra.Vandermonde

/-!
The actual n-by-n SISO Markov Hankel determinant, with rational-transfer and Vandermonde conventions explicit.
-/

namespace KempfNess.SpectralHankel
open Matrix Realization

theorem canonical_markov {n : ℕ} (l r : Fin n → ℂ) (k : ℕ) :
    (SISOGram.canonical l r).markov k 0 0 = ∑ s, r s * l s ^ k := by
  rw [diagonal_markov (SISOGram.canonical l r) l rfl]
  simp only [SISOGram.canonical_residue, mul_comm]

noncomputable def square {n : ℕ} (v : Realization n 1 1) :
    Matrix (Fin n) (Fin n) ℂ := fun a b => block v a.val b.val 0 0

theorem square_gauge {n : ℕ} (v : Realization n 1 1)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : square (gauge g v) = square v := by
  ext a b
  exact congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (block_gauge v g a.val b.val)

theorem canonical_square_factor {n : ℕ} (l r : Fin n → ℂ) :
    square (SISOGram.canonical l r) =
      (Matrix.vandermonde l)ᵀ * Matrix.diagonal r * Matrix.vandermonde l := by
  ext a b
  change (SISOGram.canonical l r).markov (a.val+b.val) 0 0 = _
  rw [canonical_markov, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
    Matrix.vandermonde_apply, pow_add]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem canonical_square_det {n : ℕ} (l r : Fin n → ℂ) :
    (square (SISOGram.canonical l r)).det =
      (∏ s, r s) * (Matrix.vandermonde l).det ^ 2 := by
  rw [canonical_square_factor, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  ring

theorem canonical_square_det_products {n : ℕ} (l r : Fin n → ℂ) :
    (square (SISOGram.canonical l r)).det =
      (∏ s, r s) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (l j - l i)) ^ 2 := by
  rw [canonical_square_det, Matrix.det_vandermonde]

theorem canonical_square_det_norm {n : ℕ} (l r : Fin n → ℂ) :
    ‖(square (SISOGram.canonical l r)).det‖ =
      (∏ s, ‖r s‖) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖l j - l i‖ ^ 2) := by
  rw [canonical_square_det_products]
  simp only [norm_mul, norm_prod, norm_pow, Finset.prod_pow]

theorem canonical_square_det_ne_zero {n : ℕ} (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    (square (SISOGram.canonical l r)).det ≠ 0 := by
  rw [canonical_square_det]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i))
    (pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr hl))

theorem square_eq_of_rationalTransfer_eq {n : ℕ} (v w : Realization n 1 1)
    (h : v.rationalTransfer = w.rationalTransfer) : square v = square w := by
  ext a b
  exact congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
    ((rationalTransfer_eq_iff_markov_eq v w).mp h (a.val+b.val))

theorem transfer_eq_canonical {n : ℕ} (v : Realization n 1 1) (l r : Fin n → ℂ)
    (h : v.rationalTransfer 0 0 = ∑ s, RatFunc.C (r s) / (RatFunc.X - RatFunc.C (l s))) :
    v.rationalTransfer = (SISOGram.canonical l r).rationalTransfer := by
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst a
  subst b
  rw [SISOGram.canonical_transfer]
  exact h

theorem source_hankel_determinant {n : ℕ} (v : Realization n 1 1) (l r : Fin n → ℂ)
    (h : v.rationalTransfer 0 0 = ∑ s, RatFunc.C (r s) / (RatFunc.X - RatFunc.C (l s))) :
    (square v).det = (∏ s, r s) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (l j - l i)) ^ 2 := by
  rw [square_eq_of_rationalTransfer_eq v _ (transfer_eq_canonical v l r h)]
  exact canonical_square_det_products l r

theorem source_hankel_determinant_norm {n : ℕ} (v : Realization n 1 1) (l r : Fin n → ℂ)
    (h : v.rationalTransfer 0 0 = ∑ s, RatFunc.C (r s) / (RatFunc.X - RatFunc.C (l s))) :
    ‖(square v).det‖ = (∏ s, ‖r s‖) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖l j - l i‖ ^ 2) := by
  rw [square_eq_of_rationalTransfer_eq v _ (transfer_eq_canonical v l r h)]
  exact canonical_square_det_norm l r

end KempfNess.SpectralHankel
