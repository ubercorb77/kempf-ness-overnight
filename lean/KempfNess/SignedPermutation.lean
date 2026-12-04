import KempfNess.OrthogonalGauge

/-!
# The orthogonal freedom between simple diagonal state matrices

An orthogonal matrix conjugating one simple real diagonal matrix to another
is a signed permutation matrix. The permutation and signs are constructed
from its nonzero row entries.
-/

namespace KempfNess

open Matrix

def signedPermutationMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => if σ i = j then ε i else 0

theorem signedPermutationMatrix_mul_apply {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    (signedPermutationMatrix σ ε * M) i j = ε i * M (σ i) j := by
  simp [signedPermutationMatrix, Matrix.mul_apply, ite_mul]

theorem mul_signedPermutationMatrix_transpose_apply {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (M * (signedPermutationMatrix σ ε)ᵀ) i j = M i (σ j) * ε j := by
  simp [signedPermutationMatrix, Matrix.mul_apply, mul_ite]

theorem signedPermutationMatrix_conjugate_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (signedPermutationMatrix σ ε * M * (signedPermutationMatrix σ ε)ᵀ) i j =
      ε i * M (σ i) (σ j) * ε j := by
  rw [mul_signedPermutationMatrix_transpose_apply, signedPermutationMatrix_mul_apply]

theorem signedPermutationMatrix_orthogonal {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    signedPermutationMatrix σ ε ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
  ext i j
  rw [signedPermutationMatrix_mul_apply]
  by_cases hij : i = j
  · subst j
    simpa [signedPermutationMatrix, pow_two] using hε i
  · have hs : σ j ≠ σ i := fun h => hij (σ.injective h).symm
    simp [signedPermutationMatrix, hs, hij]

noncomputable def signedPermutationOrthogonal {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨signedPermutationMatrix σ ε, signedPermutationMatrix_orthogonal σ ε hε⟩

theorem orthogonal_simple_diagonal_signed_permutation {n : ℕ}
    (O : Matrix.orthogonalGroup (Fin n) ℝ) (x x' : Fin n → ℝ)
    (hx : Function.Injective x) (hx' : Function.Injective x')
    (hd : O.val * Matrix.diagonal x * O.valᵀ = Matrix.diagonal x') :
    ∃ σ : Equiv.Perm (Fin n), ∃ ε : Fin n → ℝ,
      (∀ i, ε i ^ 2 = 1) ∧ O.val = signedPermutationMatrix σ ε ∧
        ∀ i, x' i = x (σ i) := by
  classical
  have hOO := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.property
  have hOTO := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp O.property
  have hc : O.val * Matrix.diagonal x = Matrix.diagonal x' * O.val := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M * O.val) hd
    simpa only [Matrix.mul_assoc, hOTO, Matrix.mul_one] using h
  have he : ∀ i j, O.val i j * x j = x' i * O.val i j := by
    intro i j
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hc
  have hrow : ∀ i, ∃ j, O.val i j ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hOO
    simp [Matrix.mul_apply, h] at hh
  choose f hf using hrow
  have hxf : ∀ i, x' i = x (f i) := by
    intro i
    apply mul_right_cancel₀ (hf i)
    exact (he i (f i)).symm.trans (mul_comm _ _)
  have hfi : Function.Injective f := by
    intro i j hij
    apply hx'
    rw [hxf i, hxf j, hij]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ⟨hfi, Finite.surjective_of_injective hfi⟩
  let ε := fun i => O.val i (σ i)
  have hzero : ∀ i j, j ≠ σ i → O.val i j = 0 := by
    intro i j hij
    by_contra hn
    have hxx : x j = x' i := by
      apply mul_left_cancel₀ hn
      exact (he i j).trans (mul_comm _ _)
    exact hij (hx (hxx.trans (hxf i)))
  have hmat : O.val = signedPermutationMatrix σ ε := by
    ext i j
    by_cases hij : σ i = j
    · subst j
      rw [signedPermutationMatrix, if_pos rfl]
    · rw [hzero i j (Ne.symm hij)]
      simp [signedPermutationMatrix, hij]
  have hε : ∀ i, ε i ^ 2 = 1 := by
    intro i
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hOO
    change (O.val * O.valᵀ) i i = (1 : Matrix (Fin n) (Fin n) ℝ) i i at h
    rw [hmat, signedPermutationMatrix_mul_apply] at h
    simpa [signedPermutationMatrix, pow_two] using h
  exact ⟨σ, ε, hε, hmat, hxf⟩

theorem square_one_iff_sign (e : ℝ) : e ^ 2 = 1 ↔ e = 1 ∨ e = -1 := by
  constructor
  · intro h
    have hp : (e - 1) * (e + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp | hp
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

end KempfNess
