import KempfNess.SISOFrame

/-! The canonical frame has squared determinant equal to the Vandermonde norm fourth power. -/

namespace KempfNess.SISOFrame

open Matrix Realization

theorem stateDiagonal_norm_factor {n : ℕ} (l : Fin n → ℂ) (i j : Fin n) :
    ‖stateDiagonal l (i,j)‖ =
      (if i < j then ‖l j - l i‖ else 1) *
      (if j < i then ‖l i - l j‖ else 1) := by
  rcases lt_trichotomy i j with h | h | h
  · simp [stateDiagonal, ne_of_lt h, h, not_lt_of_ge h.le]
  · subst j
    simp [stateDiagonal]
  · simp [stateDiagonal, (ne_of_lt h).symm, h, not_lt_of_ge h.le, norm_sub_rev]

theorem upper_norm_product {n : ℕ} (l : Fin n → ℂ) (i : Fin n) :
    (∏ j : Fin n, if i < j then ‖l j - l i‖ else 1) =
      ∏ j ∈ Finset.Ioi i, ‖l j - l i‖ := by
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem stateDiagonal_product_norm {n : ℕ} (l : Fin n → ℂ) :
    ‖∏ x, stateDiagonal l x‖ = ‖(Matrix.vandermonde l).det‖ ^ 2 := by
  rw [norm_prod, Fintype.prod_prod_type]
  simp_rw [stateDiagonal_norm_factor, Finset.prod_mul_distrib]
  have he : (∏ i : Fin n, ∏ j : Fin n, if j < i then ‖l i - l j‖ else 1) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then ‖l j - l i‖ else 1 := by
    rw [Finset.prod_comm]
  rw [he, ← pow_two]
  congr 1
  rw [Matrix.det_vandermonde]
  simp only [norm_prod, upper_norm_product]

end KempfNess.SISOFrame

namespace KempfNess.SISOFrame

open Matrix Realization

theorem frame_det_norm {n : ℕ} (l r : Fin n → ℂ) :
    ‖(frame l r).det‖ = ‖(Matrix.vandermonde l).det‖ ^ 2 := by
  have hs : ‖((frame l r).submatrix id (swapEquiv n)).det‖ = ‖(frame l r).det‖ := by
    rw [Matrix.det_permute', norm_mul]
    have hn : ‖((Equiv.Perm.sign (swapEquiv n) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (swapEquiv n)) with h | h <;> simp [h]
    rw [hn, one_mul]
  rw [← hs, frame_swapped_det, stateDiagonal_product_norm]

theorem frame_gram {n : ℕ} (l r : Fin n → ℂ) :
    (frame l r)ᴴ * frame l r =
      (Matrix.fromCols (SISOGram.canonical l r).orbitMatrix (liftMatrix lifts))ᴴ *
        Matrix.fromCols (SISOGram.canonical l r).orbitMatrix (liftMatrix lifts) := by
  simp only [frame, Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul_equiv]
  rfl

theorem native_frame_gram_det {n : ℕ} (l r : Fin n → ℂ) :
    ((Matrix.fromCols (SISOGram.canonical l r).orbitMatrix (liftMatrix lifts))ᴴ *
      Matrix.fromCols (SISOGram.canonical l r).orbitMatrix (liftMatrix lifts)).det =
      ((‖(Matrix.vandermonde l).det‖ ^ 4 : ℝ) : ℂ) := by
  rw [← frame_gram, Matrix.det_mul, Matrix.det_conjTranspose,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    frame_det_norm]
  norm_num [← pow_mul]

theorem canonical_horizontal_determinant {n : ℕ} (l r : Fin n → ℂ)
    (hc : (SISOGram.canonical l r).Controllable) :
    ((SISOGram.canonical l r).orbitMatrixᴴ * (SISOGram.canonical l r).orbitMatrix).det *
      ((liftMatrix (fun i => (SISOGram.canonical l r).horizontalProjection hc (lifts i)))ᴴ *
        liftMatrix (fun i => (SISOGram.canonical l r).horizontalProjection hc (lifts i))).det =
      ((‖(Matrix.vandermonde l).det‖ ^ 4 : ℝ) : ℂ) := by
  rw [← FrameDeterminant.realization_frame_gram_det]
  exact native_frame_gram_det l r

end KempfNess.SISOFrame
