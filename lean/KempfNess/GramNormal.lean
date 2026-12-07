import KempfNess.GramTorus

/-!
# Normality and the dual frame in eigenvector Gram coordinates

Source: reference notes, printed page 4, section 3.1 and Proposition 3.1.
-/

namespace KempfNess.GramNormal

open Matrix Realization
open scoped ComplexOrder

noncomputable def frameGram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)

theorem conjugate_comp {n : ℕ} (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    conjugate g (conjugate h X) = conjugate (g * h) X := by
  simp [conjugate, Matrix.mul_assoc]

theorem conjugate_inverse_cancel {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) : conjugate g⁻¹ (conjugate g X) = X := by
  rw [conjugate_comp]
  simp [conjugate]

theorem conjugate_cancel_inverse {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) : conjugate g (conjugate g⁻¹ X) = X := by
  rw [conjugate_comp]
  simp [conjugate]

theorem simple_diagonal_commutant {n : ℕ} (l : Fin n → ℂ)
    (hl : Function.Injective l) (X : Matrix (Fin n) (Fin n) ℂ)
    (h : Matrix.diagonal l * X = X * Matrix.diagonal l) :
    X = Matrix.diagonal (fun i => X i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hn : l i - l j ≠ 0 := sub_ne_zero.mpr (fun heq => hij (hl heq))
    have hz : (l i - l j) * X i j = 0 := by
      calc
        _ = l i * X i j - X i j * l j := by ring
        _ = 0 := sub_eq_zero.mpr he
    have hx := (mul_eq_zero.mp hz).resolve_left hn
    simp [Matrix.diagonal, hij, hx]

theorem adjoint_intertwining {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (L : Matrix (Fin n) (Fin n) ℂ) :
    Lᴴ * frameGram g = frameGram g * conjugate g⁻¹ (conjugate g L)ᴴ := by
  have hg : (conjugate g L) * (g : Matrix (Fin n) (Fin n) ℂ) =
      (g : Matrix (Fin n) (Fin n) ℂ) * L := by
    simp only [conjugate, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hh := congrArg Matrix.conjTranspose hg
  simp only [Matrix.conjTranspose_mul] at hh
  calc
    _ = (Lᴴ * (g : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
        (g : Matrix (Fin n) (Fin n) ℂ) := by simp only [frameGram, Matrix.mul_assoc]
    _ = ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (conjugate g L)ᴴ) *
        (g : Matrix (Fin n) (Fin n) ℂ) := by rw [hh]
    _ = _ := by
      simp only [frameGram, conjugate, inv_inv, Matrix.mul_assoc,
        ← Matrix.mul_assoc (g : Matrix (Fin n) (Fin n) ℂ)
          (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ), Units.mul_inv, Matrix.one_mul]

theorem frameGram_diagonal_ne_zero {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (i : Fin n) : frameGram g i i ≠ 0 := by
  have hp := GramTorus.posDef_diagonal_re_pos (frameGram g) (gauge_gram_posDef g) i
  intro h
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl 0 hp

theorem normal_implies_diagonal_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : Fin n → ℂ) (hl : Function.Injective l)
    (hn : conjugate g (Matrix.diagonal l) * (conjugate g (Matrix.diagonal l))ᴴ =
      (conjugate g (Matrix.diagonal l))ᴴ * conjugate g (Matrix.diagonal l)) :
    frameGram g = Matrix.diagonal (fun i => frameGram g i i) := by
  let T := conjugate g⁻¹ (conjugate g (Matrix.diagonal l))ᴴ
  have hT : Matrix.diagonal l * T = T * Matrix.diagonal l := by
    have he := congrArg (conjugate g⁻¹) hn
    simpa only [← conjugate_mul, conjugate_inverse_cancel] using he
  have hdiag := simple_diagonal_commutant l hl T hT
  have hkey := adjoint_intertwining g (Matrix.diagonal l)
  change (Matrix.diagonal l)ᴴ * frameGram g = frameGram g * T at hkey
  have hentry (i j : Fin n) : star (l i) * frameGram g i j =
      frameGram g i j * T j j := by
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hkey
    rw [hdiag] at he
    simpa only [Master.diagonal_conjTranspose_function, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_apply_eq] using he
  have hvalues (i : Fin n) : T i i = star (l i) := by
    apply (mul_left_cancel₀ (frameGram_diagonal_ne_zero g i))
    simpa only [mul_comm] using (hentry i i).symm
  have hcomm : Matrix.diagonal (fun i => star (l i)) * frameGram g =
      frameGram g * Matrix.diagonal (fun i => star (l i)) := by
    ext i j
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, hvalues] using hentry i j
  apply simple_diagonal_commutant _ _ _ hcomm
  intro i j he
  exact hl (star_injective he)

theorem adjoint_conjugate_of_diagonal_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : Fin n → ℂ)
    (hd : frameGram g = Matrix.diagonal (fun i => frameGram g i i)) :
    (conjugate g (Matrix.diagonal l))ᴴ = conjugate g (Matrix.diagonal l)ᴴ := by
  let T := conjugate g⁻¹ (conjugate g (Matrix.diagonal l))ᴴ
  have hkey := adjoint_intertwining g (Matrix.diagonal l)
  change (Matrix.diagonal l)ᴴ * frameGram g = frameGram g * T at hkey
  have hcomm : (Matrix.diagonal l)ᴴ * frameGram g =
      frameGram g * (Matrix.diagonal l)ᴴ := by
    rw [hd, Master.diagonal_conjTranspose_function]
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  have hT : T = (Matrix.diagonal l)ᴴ := by
    have he : frameGram g * T = frameGram g * (Matrix.diagonal l)ᴴ := hkey.symm.trans hcomm
    obtain ⟨u, hu⟩ := (gauge_gram_posDef g).isUnit
    change (u : Matrix (Fin n) (Fin n) ℂ) = frameGram g at hu
    have hc := congrArg (fun M => (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * M) he
    rw [← hu] at hc
    simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using hc
  have he := congrArg (conjugate g) hT
  simpa only [T, conjugate_cancel_inverse] using he

theorem diagonal_gram_implies_normal {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : Fin n → ℂ)
    (hd : frameGram g = Matrix.diagonal (fun i => frameGram g i i)) :
    conjugate g (Matrix.diagonal l) * (conjugate g (Matrix.diagonal l))ᴴ =
      (conjugate g (Matrix.diagonal l))ᴴ * conjugate g (Matrix.diagonal l) := by
  rw [adjoint_conjugate_of_diagonal_gram g l hd, conjugate_mul, conjugate_mul,
    Master.diagonal_conjTranspose_function]
  simp only [Matrix.diagonal_mul_diagonal, mul_comm]

theorem normal_iff_diagonal_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : Fin n → ℂ) (hl : Function.Injective l) :
    (conjugate g (Matrix.diagonal l) * (conjugate g (Matrix.diagonal l))ᴴ =
      (conjugate g (Matrix.diagonal l))ᴴ * conjugate g (Matrix.diagonal l)) ↔
      frameGram g = Matrix.diagonal (fun i => frameGram g i i) :=
  ⟨normal_implies_diagonal_gram g l hl, diagonal_gram_implies_normal g l⟩

theorem normal_iff_exists_diagonal_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : Fin n → ℂ) (hl : Function.Injective l) :
    (conjugate g (Matrix.diagonal l) * (conjugate g (Matrix.diagonal l))ᴴ =
      (conjugate g (Matrix.diagonal l))ᴴ * conjugate g (Matrix.diagonal l)) ↔
      ∃ d : Fin n → ℂ, frameGram g = Matrix.diagonal d := by
  rw [normal_iff_diagonal_gram g l hl]
  constructor
  · intro h
    exact ⟨_, h⟩
  · rintro ⟨d, hd⟩
    simp only [hd, Matrix.diagonal_apply_eq]

theorem dual_frame_from_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (g : Matrix (Fin n) (Fin n) ℂ) * (frameGram g)⁻¹ =
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  rw [frameGram, inverse_gauge_gram, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem dual_frame_biorthogonal {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((g : Matrix (Fin n) (Fin n) ℂ) * (frameGram g)⁻¹)ᴴ *
      (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [dual_frame_from_gram, Matrix.conjTranspose_conjTranspose, Units.inv_mul]

theorem dual_frame_left_eigenvectors {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : Fin n → ℂ) :
    ((g : Matrix (Fin n) (Fin n) ℂ) * (frameGram g)⁻¹)ᴴ *
      conjugate g (Matrix.diagonal l) = Matrix.diagonal l *
        ((g : Matrix (Fin n) (Fin n) ℂ) * (frameGram g)⁻¹)ᴴ := by
  rw [dual_frame_from_gram, Matrix.conjTranspose_conjTranspose]
  simp only [conjugate, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem dual_frame_entry {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (i j : Fin n) : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ i j =
      ∑ k, (g : Matrix (Fin n) (Fin n) ℂ) i k * (frameGram g)⁻¹ k j := by
  rw [← dual_frame_from_gram, Matrix.mul_apply]

end KempfNess.GramNormal
