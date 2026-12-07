import KempfNess.BrockettCritical
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic

/-! Exact zero-linear-term critical-locus classification with complex signs and determinant-one orientation. -/

namespace KempfNess.Brockett
open Matrix
open scoped Matrix.Norms.Operator

def complexSignedPermutation {n : ℕ} (sigma : Equiv.Perm (Fin n)) (s : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => if sigma i = j then s i else 0

theorem complexSignedPermutation_mul_apply {n m : ℕ} (sigma : Equiv.Perm (Fin n))
    (s : Fin n → ℂ) (M : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) (j : Fin m) :
    (complexSignedPermutation sigma s * M) i j = s i * M (sigma i) j := by
  simp [complexSignedPermutation, Matrix.mul_apply, ite_mul]

theorem mul_complexSignedPermutation_transpose_apply {n m : ℕ} (sigma : Equiv.Perm (Fin n))
    (s : Fin n → ℂ) (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    (M * (complexSignedPermutation sigma s)ᵀ) i j = M i (sigma j) * s j := by
  simp [complexSignedPermutation, Matrix.mul_apply, mul_ite]

theorem complexSignedPermutation_diagonal_conjugate {n : ℕ}
    (sigma : Equiv.Perm (Fin n)) (s u : Fin n → ℂ) (hs : ∀ i, s i ^ 2 = 1) :
    complexSignedPermutation sigma s * Matrix.diagonal u *
        (complexSignedPermutation sigma s)ᵀ = Matrix.diagonal (u ∘ sigma) := by
  ext i j
  rw [mul_complexSignedPermutation_transpose_apply, complexSignedPermutation_mul_apply]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    calc
      s i * u (sigma i) * s i = s i ^ 2 * u (sigma i) := by ring
      _ = u (sigma i) := by rw [hs i, one_mul]
  · simp [hij, sigma.injective.ne hij]

theorem complexSignedPermutation_transpose {n : ℕ}
    (sigma : Equiv.Perm (Fin n)) (s : Fin n → ℂ) :
    (complexSignedPermutation sigma s)ᵀ =
      complexSignedPermutation sigma.symm (s ∘ sigma.symm) := by
  ext i j
  change (if sigma j = i then s j else 0) =
    (if sigma.symm i = j then s (sigma.symm i) else 0)
  by_cases h : sigma j = i
  · subst i
    simp
  · have hn : sigma.symm i ≠ j := by
      intro hh
      have he := congrArg sigma hh
      simp only [Equiv.apply_symm_apply] at he
      exact h he.symm
    simp [h, hn]

theorem isDiag_of_commute_diagonal {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hv : Function.Injective v)
    (h : M * Matrix.diagonal v = Matrix.diagonal v * M) : M.IsDiag := by
  intro i j hij
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hz : M i j * (v j - v i) = 0 := by linear_combination he
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hv.ne hij.symm))

theorem complex_orthogonal_diagonal_signedPermutation {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℂ) (u d : Fin n → ℂ)
    (hE : E ∈ Matrix.orthogonalGroup (Fin n) ℂ) (hu : Function.Injective u)
    (hd : E * Matrix.diagonal u * Eᵀ = Matrix.diagonal d) :
    ∃ sigma : Equiv.Perm (Fin n), ∃ s : Fin n → ℂ,
      (∀ i, s i ^ 2 = 1) ∧ E = complexSignedPermutation sigma s ∧
        ∀ i, d i = u (sigma i) := by
  classical
  have hEE := (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mp hE
  have hETE := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp hE
  have hc : E * Matrix.diagonal u = Matrix.diagonal d * E := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M * E) hd
    simpa only [Matrix.mul_assoc, hETE, Matrix.mul_one] using h
  have he : ∀ i j, E i j * u j = d i * E i j := by
    intro i j
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hc
  have hrow : ∀ i, ∃ j, E i j ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hEE
    simp [Matrix.mul_apply, h] at hh
  choose f hf using hrow
  have huf : ∀ i, d i = u (f i) := by
    intro i
    apply mul_right_cancel₀ (hf i)
    exact (he i (f i)).symm.trans (mul_comm _ _)
  have hzero : ∀ i j, j ≠ f i → E i j = 0 := by
    intro i j hij
    by_contra hn
    have hju : u j = d i := by
      apply mul_left_cancel₀ hn
      exact (he i j).trans (mul_comm _ _)
    exact hij (hu (hju.trans (huf i)))
  have hprod : ∀ i j, (E * Eᵀ) i j = E i (f i) * E j (f i) := by
    intro i j
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single (f i)
    · intro k _ hk
      rw [hzero i k hk, zero_mul]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hEE
    change (E * Eᵀ) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j at hh
    rw [hprod, Matrix.one_apply_ne hn] at hh
    have hj : E j (f i) ≠ 0 := by rw [hij]; exact hf j
    exact (mul_ne_zero (hf i) hj) hh
  let sigma : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ⟨hfi, Finite.surjective_of_injective hfi⟩
  let s := fun i => E i (sigma i)
  have hmat : E = complexSignedPermutation sigma s := by
    ext i j
    by_cases hij : sigma i = j
    · subst j
      rw [complexSignedPermutation, if_pos rfl]
    · rw [hzero i j (Ne.symm hij)]
      simp [complexSignedPermutation, hij]
  have hs : ∀ i, s i ^ 2 = 1 := by
    intro i
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hEE
    change (E * Eᵀ) i i = (1 : Matrix (Fin n) (Fin n) ℂ) i i at h
    rw [hmat, complexSignedPermutation_mul_apply] at h
    simpa [complexSignedPermutation, pow_two] using h
  exact ⟨sigma, s, hs, hmat, huf⟩

theorem critical_zero_iff_signedPermutation {n : ℕ}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    IsCritical u v 0 E ↔
      ∃ sigma : Equiv.Perm (Fin n), ∃ s : Fin n → ℂ,
        (∀ i, s i ^ 2 = 1) ∧ E = complexSignedPermutation sigma s := by
  have hcrit : IsCritical u v 0 E ↔
      (Eᵀ * Matrix.diagonal u * E) * Matrix.diagonal v =
        Matrix.diagonal v * (Eᵀ * Matrix.diagonal u * E) := by
    simpa only [zero_smul, zero_div, neg_zero, sub_eq_zero] using
      isCritical_iff_commutator u v (0 : Matrix (Fin n) (Fin n) ℂ) E 0 hE
  rw [hcrit]
  constructor
  · intro h
    have hd := isDiag_of_commute_diagonal _ v hv h
    have ht : Eᵀ ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
      apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mpr
      simpa only [Matrix.transpose_transpose] using
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1
    obtain ⟨sigma,s,hs,he,_⟩ := complex_orthogonal_diagonal_signedPermutation Eᵀ u
      (Matrix.diag (Eᵀ * Matrix.diagonal u * E)) ht hu
      (by simpa only [Matrix.transpose_transpose] using hd.diagonal_diag.symm)
    refine ⟨sigma.symm,s ∘ sigma.symm,fun i => hs (sigma.symm i),?_⟩
    have hh := congrArg Matrix.transpose he
    simpa only [Matrix.transpose_transpose, complexSignedPermutation_transpose] using hh
  · rintro ⟨sigma,s,hs,rfl⟩
    have ht := complexSignedPermutation_diagonal_conjugate sigma.symm (s ∘ sigma.symm) u
      (fun i => hs (sigma.symm i))
    rw [← complexSignedPermutation_transpose, Matrix.transpose_transpose] at ht
    rw [ht]
    exact (Matrix.commute_diagonal _ _).eq

theorem critical_zero_entries_are_signs {n : ℕ}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (hc : IsCritical u v 0 E) :
    ∀ i j, E i j = 0 ∨ E i j = 1 ∨ E i j = -1 := by
  obtain ⟨sigma,s,hs,rfl⟩ := (critical_zero_iff_signedPermutation u v hu hv E hE).mp hc
  intro i j
  by_cases hij : sigma i = j
  · rw [complexSignedPermutation, if_pos hij]
    exact Or.inr (sq_eq_one_iff.mp (hs i))
  · simp [complexSignedPermutation, hij]

theorem complexSignedPermutation_orthogonal {n : ℕ}
    (sigma : Equiv.Perm (Fin n)) (s : Fin n → ℂ) (hs : ∀ i, s i ^ 2 = 1) :
    complexSignedPermutation sigma s ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mpr
  ext i j
  rw [complexSignedPermutation_mul_apply]
  by_cases hij : i = j
  · subst j
    simpa [complexSignedPermutation, pow_two] using hs i
  · have hn : sigma j ≠ sigma i := fun h => hij (sigma.injective h).symm
    simp [complexSignedPermutation, hn, hij]

theorem complexSignedPermutation_det {n : ℕ}
    (sigma : Equiv.Perm (Fin n)) (s : Fin n → ℂ) :
    (complexSignedPermutation sigma s).det =
      (Equiv.Perm.sign sigma : ℂ) * ∏ i, s i := by
  have he : complexSignedPermutation sigma s =
      Matrix.diagonal s * ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix sigma id) := by
    ext i j
    simp [complexSignedPermutation, Matrix.diagonal_mul, Matrix.submatrix_apply,
      Matrix.one_apply, mul_ite]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute,
    Matrix.det_one, mul_one, mul_comm]

theorem complexSignedPermutation_special_iff {n : ℕ}
    (sigma : Equiv.Perm (Fin n)) (s : Fin n → ℂ) (hs : ∀ i, s i ^ 2 = 1) :
    complexSignedPermutation sigma s ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ↔
      (Equiv.Perm.sign sigma : ℂ) * ∏ i, s i = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, complexSignedPermutation_det]
  exact and_iff_right (complexSignedPermutation_orthogonal sigma s hs)

theorem critical_zero_classification {n : ℕ}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (E : Matrix (Fin n) (Fin n) ℂ) :
    (E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧ IsCritical u v 0 E) ↔
      ∃ sigma : Equiv.Perm (Fin n), ∃ s : Fin n → ℂ,
        (∀ i, s i ^ 2 = 1) ∧
        (Equiv.Perm.sign sigma : ℂ) * ∏ i, s i = 1 ∧
        E = complexSignedPermutation sigma s := by
  constructor
  · rintro ⟨hE,hc⟩
    obtain ⟨sigma,s,hs,he⟩ := (critical_zero_iff_signedPermutation u v hu hv E hE).mp hc
    refine ⟨sigma,s,hs,?_,he⟩
    exact (complexSignedPermutation_special_iff sigma s hs).mp (he ▸ hE)
  · rintro ⟨sigma,s,hs,hdet,rfl⟩
    have hE := (complexSignedPermutation_special_iff sigma s hs).mpr hdet
    exact ⟨hE,(critical_zero_iff_signedPermutation u v hu hv _ hE).mpr ⟨sigma,s,hs,rfl⟩⟩

end KempfNess.Brockett

