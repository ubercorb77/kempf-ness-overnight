import KempfNess.MetricSpectralParity
import KempfNess.CayleyCoordinates
import KempfNess.SkewComplexification

/-! The full complex symmetric space and the square orbit map in exact coordinates. -/

namespace KempfNess.SymmetricFrame

open Matrix Realization

abbrev Index (n : ℕ) := Cayley.Coordinate n ⊕ Fin n

def symmetricEntries {n : ℕ} (x : Index n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if h : i < j then x (.inl ⟨(i,j),h⟩)
  else if h : j < i then x (.inl ⟨(j,i),h⟩) else x (.inr i)

def symmetricVector {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Index n → ℂ
  | .inl a => X a.val.1 a.val.2
  | .inr i => X i i

theorem symmetricEntries_transpose {n : ℕ} (x : Index n → ℂ) :
    (symmetricEntries x)ᵀ = symmetricEntries x := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [symmetricEntries, h, not_lt_of_ge h.le]
  · subst j
    rfl
  · simp [symmetricEntries, h, not_lt_of_ge h.le]

theorem symmetricVector_entries {n : ℕ} (x : Index n → ℂ) :
    symmetricVector (symmetricEntries x) = x := by
  funext a
  rcases a with a | i
  · simp [symmetricVector, symmetricEntries, a.property]
  · simp [symmetricVector, symmetricEntries]

theorem symmetricEntries_vector {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = X) : symmetricEntries (symmetricVector X) = X := by
  ext i j
  have hs : X j i = X i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hX
  rcases lt_trichotomy i j with h | h | h
  · simp [symmetricEntries, symmetricVector, h]
  · subst j
    simp [symmetricEntries, symmetricVector]
  · simp [symmetricEntries, symmetricVector, h, not_lt_of_ge h.le, hs]

noncomputable def symmetricLinear (n : ℕ) :
    (Index n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := symmetricEntries
  map_add' x y := by
    ext i j
    simp only [symmetricEntries, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> rfl
  map_smul' a x := by
    ext i j
    simp only [symmetricEntries, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> rfl

def symmetricSpace (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᵀ = X}
  zero_mem' := Matrix.transpose_zero
  add_mem' hX hY := by simp only [Set.mem_setOf_eq] at *; rw [Matrix.transpose_add, hX, hY]
  smul_mem' a X hX := by simp only [Set.mem_setOf_eq] at *; rw [Matrix.transpose_smul, hX]

noncomputable def symmetricEquiv (n : ℕ) :
    (Index n → ℂ) ≃ₗ[ℂ] symmetricSpace n where
  toFun x := ⟨symmetricEntries x, symmetricEntries_transpose x⟩
  invFun X := symmetricVector X.val
  left_inv := symmetricVector_entries
  right_inv X := Subtype.ext (symmetricEntries_vector X.val X.property)
  map_add' x y := Subtype.ext ((symmetricLinear n).map_add x y)
  map_smul' a x := Subtype.ext ((symmetricLinear n).map_smul a x)

theorem symmetricSpace_finrank (n : ℕ) :
    Module.finrank ℂ (symmetricSpace n) = Fintype.card (Cayley.Coordinate n) + n := by
  rw [← (symmetricEquiv n).finrank_eq]
  simp [Index, Module.finrank_pi_fintype]

noncomputable def squareLinear {n : ℕ} (v : KempfNess.Realization n 1 1) :
    (Index n → ℂ) →ₗ[ℂ] (Index n → ℂ) where
  toFun x a := match a with
    | .inl a => (v.orbitTangent (symmetricEntries x)).A a.val.1 a.val.2
    | .inr i => (v.orbitTangent (symmetricEntries x)).B i 0
  map_add' x y := by
    have he := (symmetricLinear n).map_add x y
    change symmetricEntries (x+y) = symmetricEntries x + symmetricEntries y at he
    funext a
    rcases a with a | i <;> simp only [he, orbitTangent_add, Realization.add, Pi.add_apply, Matrix.add_apply]
  map_smul' z x := by
    have he := (symmetricLinear n).map_smul z x
    change symmetricEntries (z • x) = z • symmetricEntries x at he
    funext a
    rcases a with a | i <;> simp only [he, orbitTangent_smul, Realization.smul, Pi.smul_apply,
      Matrix.smul_apply, RingHom.id_apply]

noncomputable def squareMatrix {n : ℕ} (v : KempfNess.Realization n 1 1) :
    Matrix (Index n) (Index n) ℂ := LinearMap.toMatrix' (squareLinear v)

theorem squareMatrix_mulVec {n : ℕ} (v : KempfNess.Realization n 1 1) (x : Index n → ℂ) :
    squareMatrix v *ᵥ x = squareLinear v x := LinearMap.toMatrix'_mulVec _ x

def diagonalSystem {n : ℕ} (l psi : Fin n → ℂ) : KempfNess.Realization n 1 1 :=
  ⟨Matrix.diagonal l, (fun i _ => psi i), (fun _ i => psi i)⟩

theorem diagonalSystem_transpose {n : ℕ} (l psi : Fin n → ℂ) :
    (diagonalSystem l psi).transpose = diagonalSystem l psi := by
  simp [diagonalSystem, Realization.transpose]
  exact ⟨rfl, rfl⟩

theorem squareLinear_diagonal_upper {n : ℕ} (l psi : Fin n → ℂ)
    (x : Index n → ℂ) (a : Cayley.Coordinate n) :
    squareLinear (diagonalSystem l psi) x (.inl a) =
      (l a.val.2 - l a.val.1) * x (.inl a) := by
  simp [squareLinear, orbitTangent, diagonalSystem, Matrix.mul_diagonal,
    Matrix.diagonal_mul, symmetricEntries, a.property]
  ring

theorem squareMatrix_diagonal_upper {n : ℕ} (l psi : Fin n → ℂ)
    (a : Cayley.Coordinate n) (b : Index n) :
    squareMatrix (diagonalSystem l psi) (.inl a) b =
      (l a.val.2 - l a.val.1) * (if .inl a = b then 1 else 0) := by
  rw [squareMatrix, LinearMap.toMatrix'_apply, squareLinear_diagonal_upper]

theorem squareMatrix_diagonal_lower {n : ℕ} (l psi : Fin n → ℂ) (i j : Fin n) :
    squareMatrix (diagonalSystem l psi) (.inr i) (.inr j) =
      (Matrix.diagonal psi) i j := by
  rw [squareMatrix, LinearMap.toMatrix'_apply]
  rw [show (fun k : Index n => if k = Sum.inr j then (1 : ℂ) else 0) =
      Pi.single (.inr j) 1 by funext k; simp [Pi.single_apply, eq_comm]]
  change (symmetricEntries (Pi.single (.inr j) 1) * (diagonalSystem l psi).B) i 0 = _
  have he : symmetricEntries (Pi.single (.inr j) (1 : ℂ)) =
      Matrix.diagonal (Pi.single j 1) := by
    ext a b
    rcases lt_trichotomy a b with h | h | h
    · simp [symmetricEntries, h, Pi.single_apply, Matrix.diagonal_apply, ne_of_lt h]
    · subst b
      simp [symmetricEntries, Pi.single_apply, Matrix.diagonal_apply]
    · simp [symmetricEntries, h, not_lt_of_ge h.le, Pi.single_apply,
        Matrix.diagonal_apply, (ne_of_lt h).symm]
  rw [he, Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    simp [diagonalSystem]
  · simp [Pi.single_apply, h, Matrix.diagonal_apply]

theorem squareMatrix_diagonal_blocks {n : ℕ} (l psi : Fin n → ℂ) :
    squareMatrix (diagonalSystem l psi) = Matrix.fromBlocks
      (Matrix.diagonal (fun a : Cayley.Coordinate n => l a.val.2 - l a.val.1)) 0
      (fun i a => squareMatrix (diagonalSystem l psi) (.inr i) (.inl a))
      (Matrix.diagonal psi) := by
  ext a b
  rcases a with a | i <;> rcases b with b | j
  · rw [squareMatrix_diagonal_upper]
    simp [Matrix.diagonal_apply, mul_ite]
  · rw [squareMatrix_diagonal_upper]
    simp
  · rfl
  · exact squareMatrix_diagonal_lower l psi i j

theorem squareMatrix_diagonal_det {n : ℕ} (l psi : Fin n → ℂ) :
    (squareMatrix (diagonalSystem l psi)).det =
      (∏ a : Cayley.Coordinate n, (l a.val.2 - l a.val.1)) * ∏ i, psi i := by
  rw [squareMatrix_diagonal_blocks, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal, Matrix.det_diagonal]

end KempfNess.SymmetricFrame
