import KempfNess.SymmetricFrame

/-! Complex bilinear pairings, symmetric coordinates and their Frobenius weights. -/

namespace KempfNess.SymmetricFrame

open Matrix Realization

def entryEquiv (n : ℕ) : (Fin n × Fin n) ≃ Fin n ⊕ (Cayley.Coordinate n ⊕ Cayley.Coordinate n) where
  toFun a := if h : a.1 < a.2 then .inr (.inl ⟨a,h⟩)
    else if h : a.2 < a.1 then .inr (.inr ⟨(a.2,a.1),h⟩) else .inl a.1
  invFun a := match a with
    | .inl i => (i,i)
    | .inr (.inl a) => a.val
    | .inr (.inr a) => (a.val.2,a.val.1)
  left_inv a := by
    rcases a with ⟨i,j⟩
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst j
      simp
    · simp [h, not_lt_of_ge h.le]
  right_inv a := by
    rcases a with i | (a | a)
    · simp
    · simp [a.property]
    · simp [a.property, not_lt_of_ge a.property.le]

theorem sum_entries {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + ∑ a : Cayley.Coordinate n, (f a.val.1 a.val.2 + f a.val.2 a.val.1) := by
  let g : Fin n ⊕ (Cayley.Coordinate n ⊕ Cayley.Coordinate n) → ℂ
    | .inl i => f i i
    | .inr (.inl a) => f a.val.1 a.val.2
    | .inr (.inr a) => f a.val.2 a.val.1
  have he := Fintype.sum_equiv (entryEquiv n) (fun a => f a.1 a.2) g (by
    intro a
    rcases a with ⟨i,j⟩
    rcases lt_trichotomy i j with h | h | h
    · simp [entryEquiv, h, g]
    · subst j
      simp [entryEquiv, g]
    · simp [entryEquiv, h, not_lt_of_ge h.le, g])
  simpa only [Fintype.sum_prod_type, Fintype.sum_sum_type, g, Finset.sum_add_distrib] using he

noncomputable def bilinearPairing {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ i, ∑ j, X i j * Y i j

theorem bilinearPairing_trace {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    bilinearPairing X Y = Matrix.trace (Xᵀ * Y) := by
  simp only [bilinearPairing, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

theorem conjugate_transpose_orthogonal {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (X : Matrix (Fin n) (Fin n) ℂ) : (conjugate g X)ᵀ = conjugate g Xᵀ := by
  have hi : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ = ↑g := by
    rw [← hg, Matrix.transpose_transpose]
  simp only [conjugate, Matrix.transpose_mul, hg, hi, Matrix.mul_assoc]

theorem bilinearPairing_conjugate {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    bilinearPairing (conjugate g X) (conjugate g Y) = bilinearPairing X Y := by
  rw [bilinearPairing_trace, conjugate_transpose_orthogonal g hg,
    conjugate_mul, bilinearPairing_trace]
  exact Matrix.trace_units_conj g (Xᵀ * Y)

def domainWeight {n : ℕ} : Index n → ℂ
  | .inl _ => 2
  | .inr _ => 1

theorem bilinearPairing_symmetricEntries {n : ℕ} (x y : Index n → ℂ) :
    bilinearPairing (symmetricEntries x) (symmetricEntries y) =
      ∑ a, domainWeight a * x a * y a := by
  rw [bilinearPairing, sum_entries, Fintype.sum_sum_type]
  simp only [symmetricEntries, lt_self_iff_false, ↓reduceDIte, domainWeight, one_mul]
  have he (a : Cayley.Coordinate n) :
      (if h : a.val.1 < a.val.2 then x (.inl ⟨a.val,h⟩)
        else if h : a.val.2 < a.val.1 then x (.inl ⟨(a.val.2,a.val.1),h⟩) else x (.inr a.val.1)) *
      (if h : a.val.1 < a.val.2 then y (.inl ⟨a.val,h⟩)
        else if h : a.val.2 < a.val.1 then y (.inl ⟨(a.val.2,a.val.1),h⟩) else y (.inr a.val.1)) +
      (if h : a.val.2 < a.val.1 then x (.inl ⟨(a.val.2,a.val.1),h⟩)
        else if h : a.val.1 < a.val.2 then x (.inl ⟨a.val,h⟩) else x (.inr a.val.2)) *
      (if h : a.val.2 < a.val.1 then y (.inl ⟨(a.val.2,a.val.1),h⟩)
        else if h : a.val.1 < a.val.2 then y (.inl ⟨a.val,h⟩) else y (.inr a.val.2)) =
      2 * x (.inl a) * y (.inl a) := by
    simp [a.property, not_lt_of_ge a.property.le]
    ring
  simp_rw [he]
  exact add_comm _ _

theorem bilinearPairing_skewEntries {n : ℕ} (x y : Cayley.Coordinate n → ℂ) :
    bilinearPairing (Cayley.skewEntries x) (Cayley.skewEntries y) =
      2 * ∑ a, x a * y a := by
  rw [bilinearPairing, sum_entries]
  have hd (i : Fin n) : Cayley.skewEntries x i i * Cayley.skewEntries y i i = 0 := by
    simp [Cayley.skewEntries]
  simp only [hd, Finset.sum_const_zero, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [Cayley.skewEntries, a.property, not_lt_of_ge a.property.le]
  ring

theorem upper_product_vandermonde {n : ℕ} (l : Fin n → ℂ) :
    (∏ a : Cayley.Coordinate n, (l a.val.2 - l a.val.1)) = (Matrix.vandermonde l).det := by
  have he : (∏ a : Cayley.Coordinate n, (l a.val.2 - l a.val.1)) =
      ∏ a : Fin n × Fin n, if a.1 < a.2 then l a.2 - l a.1 else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by intro a; simp) (fun a : Fin n × Fin n => l a.2 - l a.1)).symm
  rw [he, Fintype.prod_prod_type, Matrix.det_vandermonde]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem squareMatrix_diagonal_det_vandermonde {n : ℕ} (l psi : Fin n → ℂ) :
    (squareMatrix (diagonalSystem l psi)).det =
      (Matrix.vandermonde l).det * ∏ i, psi i := by
  rw [squareMatrix_diagonal_det, upper_product_vandermonde]

end KempfNess.SymmetricFrame
