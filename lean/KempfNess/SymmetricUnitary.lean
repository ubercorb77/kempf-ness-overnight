import KempfNess.OrthogonalGauge
import KempfNess.JointSpectrum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Factorization of symmetric unitary matrices

The real and imaginary parts commute and have a common real orthonormal
eigenbasis. Scalar square roots on the unit circle then give a unitary
factorization. No matrix factorization theorem is assumed.
-/

namespace KempfNess

open Matrix

theorem matrix_complex_parts {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℂ) :
    G = complexify (G.map Complex.re) + Complex.I • complexify (G.map Complex.im) := by
  ext i j
  change G i j = ((G i j).re : ℂ) + Complex.I * ((G i j).im : ℂ)
  exact (Complex.re_add_im (G i j)).symm.trans (by ring)

theorem symmetric_unitary_parts_commute {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (hs : Gᵀ = G) (hu : Gᴴ * G = 1) :
    G.map Complex.re * G.map Complex.im = G.map Complex.im * G.map Complex.re := by
  have hsym : ∀ i j, G j i = G i j := fun i j =>
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hs
  ext i j
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).im) hu
  have h1 : ((1 : Matrix (Fin n) (Fin n) ℂ) i j).im = 0 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    neg_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib, h1] at h
  simp_rw [hsym i] at h
  exact sub_eq_zero.mp h

@[simp] theorem complexify_diagonal {n : ℕ} (x : Fin n → ℝ) :
    complexify (Matrix.diagonal x) = Matrix.diagonal (fun i => (x i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [complexify, h]

theorem symmetric_unitary_orthogonal_diagonalization {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (hs : Gᵀ = G) (hu : Gᴴ * G = 1) :
    ∃ O : Matrix.orthogonalGroup (Fin n) ℝ, ∃ z : Fin n → ℂ,
      G = complexify O.val * Matrix.diagonal z * complexify O.valᵀ := by
  have hX : (G.map Complex.re)ᵀ = G.map Complex.re :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map Complex.re) hs
  have hY : (G.map Complex.im)ᵀ = G.map Complex.im :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map Complex.im) hs
  obtain ⟨O, x, y, hx, hy⟩ := commuting_symmetric_orthogonal_diagonalization
    (G.map Complex.re) (G.map Complex.im) hX hY (symmetric_unitary_parts_commute G hs hu)
  let z := fun i => (x i : ℂ) + Complex.I * (y i : ℂ)
  have hd : complexify (Matrix.diagonal x) + Complex.I • complexify (Matrix.diagonal y) =
      Matrix.diagonal z := by
    ext i j
    by_cases hij : i = j <;>
      simp [hij, z]
  refine ⟨O, z, ?_⟩
  calc
    G = complexify (G.map Complex.re) + Complex.I • complexify (G.map Complex.im) :=
      matrix_complex_parts G
    _ = complexify O.val *
        (complexify (Matrix.diagonal x) + Complex.I • complexify (Matrix.diagonal y)) *
          complexify O.valᵀ := by
      rw [hx, hy]
      simp only [complexify_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    _ = _ := by rw [hd]

end KempfNess
