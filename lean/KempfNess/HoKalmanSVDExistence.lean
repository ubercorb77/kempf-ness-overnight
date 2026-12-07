import KempfNess.HoKalmanSVD
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Existence of thin SVD at native matrix rank from Hermitian spectral theory. -/

namespace KempfNess.HoKalman

open Matrix ComplexOrder

theorem inverseRootDiagonal_conjTranspose {n : ℕ} (s : Fin n → ℝ) :
    (inverseRootDiagonal s)ᴴ = inverseRootDiagonal s := by
  simp [inverseRootDiagonal, Matrix.diagonal_conjTranspose]

theorem rootDiagonal_conjTranspose {n : ℕ} (s : Fin n → ℝ) :
    (rootDiagonal s)ᴴ = rootDiagonal s := by
  simp [rootDiagonal, Matrix.diagonal_conjTranspose]

theorem thinSVD_of_gram_eigenvectors {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (H : Matrix a b ℂ) {n : ℕ}
    (V : Matrix b (Fin n) ℂ) (l : Fin n → ℝ)
    (hl : ∀ i, 0 < l i) (hV : Vᴴ * V = 1)
    (heig : (Hᴴ * H) * V = V * Matrix.diagonal (fun i => (l i : ℂ)))
    (hrank : H.rank = n) : Nonempty (ThinSVD H n) := by
  let U := H * V * inverseRootDiagonal l
  have hleft : Uᴴ * H = rootDiagonal l * Vᴴ := by
    have heigt : Vᴴ * (Hᴴ * H) = Matrix.diagonal (fun i => (l i : ℂ)) * Vᴴ := by
      have hstar : star (fun i => (l i : ℂ)) = fun i => (l i : ℂ) := by
        funext i
        simp
      simpa [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hstar] using
        congrArg Matrix.conjTranspose heig
    calc
      Uᴴ * H = inverseRootDiagonal l * (Vᴴ * (Hᴴ * H)) := by
        simp [U, Matrix.conjTranspose_mul, inverseRootDiagonal_conjTranspose, Matrix.mul_assoc]
      _ = inverseRootDiagonal l * (Matrix.diagonal (fun i => (l i : ℂ)) * Vᴴ) := by rw [heigt]
      _ = rootDiagonal l * Vᴴ := by
        rw [← rootDiagonal_square l (fun i => le_of_lt (hl i))]
        simp only [← Matrix.mul_assoc, inverseRootDiagonal_mul l hl, Matrix.one_mul]
  have hU : Uᴴ * U = 1 := by
    calc
      Uᴴ * U = (Uᴴ * H) * V * inverseRootDiagonal l := by
        simp only [U, Matrix.mul_assoc]
      _ = 1 := by
        rw [hleft, Matrix.mul_assoc (rootDiagonal l) Vᴴ V, hV, Matrix.mul_one,
          rootDiagonal_mul_inverse l hl]
  have hUrank : U.rank = n := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_width U
    · have h := Matrix.rank_mul_le_right Uᴴ U
      simpa only [hU, Matrix.rank_one, Fintype.card_fin] using h
  have hrange : LinearMap.range U.mulVecLin = LinearMap.range H.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      obtain ⟨y, hy⟩ := hx
      refine ⟨(V * inverseRootDiagonal l) *ᵥ y, ?_⟩
      change H *ᵥ ((V * inverseRootDiagonal l) *ᵥ y) = x
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      exact hy
    · exact hUrank.trans hrank.symm
  have hprojection : U * Uᴴ * H = H := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hx : H *ᵥ Pi.single j 1 ∈ LinearMap.range U.mulVecLin := by
      rw [hrange]
      exact ⟨Pi.single j 1, rfl⟩
    obtain ⟨x, hx⟩ := hx
    change U *ᵥ x = H *ᵥ Pi.single j 1 at hx
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hx,
      Matrix.mulVec_mulVec x Uᴴ U, hU, Matrix.one_mulVec]
  refine ⟨⟨U, V, (fun i => Real.sqrt (l i)),
    (fun i => Real.sqrt_pos.mpr (hl i)), hU, hV, ?_⟩⟩
  change H = U * rootDiagonal l * Vᴴ
  rw [Matrix.mul_assoc, ← hleft, ← Matrix.mul_assoc, hprojection]

theorem exists_thinSVD {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (H : Matrix a b ℂ) {n : ℕ}
    (hrank : H.rank = n) : Nonempty (ThinSVD H n) := by
  classical
  let hG := Matrix.isHermitian_transpose_mul_self H
  let l := hG.eigenvalues
  let W : Matrix b b ℂ := hG.eigenvectorUnitary
  have hl : ∀ i, 0 ≤ l i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg H
  have hcard : Fintype.card {i : b // l i ≠ 0} = n := by
    rw [← hG.rank_eq_card_non_zero_eigs, Matrix.rank_conjTranspose_mul_self, hrank]
  let e : Fin n ≃ {i : b // l i ≠ 0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let f : Fin n → b := fun i => (e i).val
  let V := W.submatrix id f
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.property
  have hV : Vᴴ * V = 1 := by
    change (W.submatrix id f)ᴴ * W.submatrix id f = 1
    rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul Wᴴ W f id f Function.bijective_id, hW,
      Matrix.submatrix_one f hf]
  have heig : (Hᴴ * H) * V = V * Matrix.diagonal (fun i => (l (f i) : ℂ)) := by
    ext i j
    change ((Hᴴ * H) *ᵥ (W.col (f j))) i = _
    have hc : W.col (f j) = ⇑(hG.eigenvectorBasis (f j)) :=
      hG.eigenvectorUnitary_col_eq (f j)
    rw [hc, hG.mulVec_eigenvectorBasis]
    simp only [Matrix.mul_diagonal, Pi.smul_apply, RCLike.real_smul_eq_coe_mul]
    change (l (f j) : ℂ) * W i (f j) = W i (f j) * (l (f j) : ℂ)
    exact mul_comm _ _
  exact thinSVD_of_gram_eigenvectors H V (fun i => l (f i))
    (fun i => lt_of_le_of_ne (hl (f i)) (e i).property.symm) hV heig hrank

end KempfNess.HoKalman
