import KempfNess.FrameDeterminant
import KempfNess.HankelDeterminant

/-! The canonical normalized SISO orbit and pole/residue lifts form an explicit triangular frame in every state dimension. -/

namespace KempfNess.SISOFrame

open Matrix Realization

abbrev Index (n : ℕ) := StateIndex n ⊕ (Fin n ⊕ Fin n)

def rowEquiv (n : ℕ) : RealizationIndex n 1 1 ≃ Index n where
  toFun
    | Sum.inl x => Sum.inl x
    | Sum.inr (Sum.inl (i, _)) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inr (_, j)) => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl x => Sum.inl x
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (i, 0))
    | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr (0, j))
  left_inv x := by
    rcases x with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩)
    · rfl
    · fin_cases j; rfl
    · fin_cases i; rfl
  right_inv x := by
    rcases x with x | (i | j) <;> rfl

def swapDiagonal {n : ℕ} : Index n → Index n
  | Sum.inl (i,j) => if i = j then Sum.inr (Sum.inl i) else Sum.inl (i,j)
  | Sum.inr (Sum.inl i) => Sum.inl (i,i)
  | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)

theorem swapDiagonal_involutive {n : ℕ} : Function.Involutive (@swapDiagonal n) := by
  intro x
  rcases x with ⟨i,j⟩ | (i | j)
  · by_cases h : i = j
    · subst j
      simp [swapDiagonal]
    · simp [swapDiagonal, h]
  · simp [swapDiagonal]
  · rfl

def swapEquiv (n : ℕ) : Index n ≃ Index n where
  toFun := swapDiagonal
  invFun := swapDiagonal
  left_inv := swapDiagonal_involutive
  right_inv := swapDiagonal_involutive

def poleLift {n : ℕ} (k : Fin n) : KempfNess.Realization n 1 1 :=
  ⟨Matrix.diagonal (Pi.single k 1), 0, 0⟩

def residueLift {n : ℕ} (k : Fin n) : KempfNess.Realization n 1 1 :=
  ⟨0, 0, fun _ j => if j = k then 1 else 0⟩

def lifts {n : ℕ} : (Fin n ⊕ Fin n) → KempfNess.Realization n 1 1 :=
  Sum.elim poleLift residueLift

noncomputable def frame {n : ℕ} (l r : Fin n → ℂ) : Matrix (Index n) (Index n) ℂ :=
  (Matrix.fromCols (SISOGram.canonical l r).orbitMatrix (liftMatrix lifts)).submatrix
    (rowEquiv n).symm id

theorem orbit_state_entry {n : ℕ} (l r : Fin n → ℂ) (i j a b : Fin n) :
    (SISOGram.canonical l r).orbitMatrix (Sum.inl (i,j)) (a,b) =
      if (i,j) = (a,b) then l j - l i else 0 := by
  rw [orbitMatrix, LinearMap.toMatrix'_apply]
  change ((stateMatrix (fun q : StateIndex n => if q = (a,b) then 1 else 0)) *
    Matrix.diagonal l - Matrix.diagonal l *
      stateMatrix (fun q : StateIndex n => if q = (a,b) then 1 else 0)) i j = _
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, stateMatrix]
  split_ifs <;> ring

theorem orbit_input_entry {n : ℕ} (l r : Fin n → ℂ) (i a b : Fin n) :
    (SISOGram.canonical l r).orbitMatrix (Sum.inr (Sum.inl (i,0))) (a,b) =
      if i = a then 1 else 0 := by
  rw [orbitMatrix, LinearMap.toMatrix'_apply]
  change (∑ k : Fin n, (if (i,k) = (a,b) then (1 : ℂ) else 0) * 1) = _
  by_cases h : i = a <;> simp [h, Prod.mk.injEq]

theorem orbit_output_entry {n : ℕ} (l r : Fin n → ℂ) (j a b : Fin n) :
    (SISOGram.canonical l r).orbitMatrix (Sum.inr (Sum.inr (0,j))) (a,b) =
      if j = b then -(r a) else 0 := by
  rw [orbitMatrix, LinearMap.toMatrix'_apply]
  change -(∑ k : Fin n, r k * (if (k,j) = (a,b) then (1 : ℂ) else 0)) = _
  by_cases h : j = b <;> simp [h, Prod.mk.injEq]

noncomputable def stateDiagonal {n : ℕ} (l : Fin n → ℂ) : StateIndex n → ℂ :=
  fun x => if x.1 = x.2 then 1 else l x.2 - l x.1

noncomputable def lowerLeft {n : ℕ} (r : Fin n → ℂ) :
    Matrix (Fin n ⊕ Fin n) (StateIndex n) ℂ := fun x a =>
  if a.1 = a.2 then 0 else
    match x with
    | Sum.inl i => if i = a.1 then 1 else 0
    | Sum.inr j => if j = a.2 then -(r a.1) else 0

theorem frame_swapped {n : ℕ} (l r : Fin n → ℂ) :
    (frame l r).submatrix id (swapEquiv n) =
      Matrix.fromBlocks (Matrix.diagonal (stateDiagonal l)) 0 (lowerLeft r)
        (Matrix.fromBlocks 1 0 (-Matrix.diagonal r) 1) := by
  ext x y
  rcases x with ⟨i,j⟩ | (i | j)
  all_goals rcases y with ⟨a,b⟩ | (a | a)
  all_goals simp only [Matrix.submatrix_apply, frame, swapEquiv, swapDiagonal,
    rowEquiv, Equiv.coe_fn_mk, Equiv.symm, id_eq]
  all_goals simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  all_goals (try split_ifs) <;> simp_all [liftMatrix, lifts, poleLift, residueLift, vector,
    orbit_state_entry, orbit_input_entry, orbit_output_entry, stateDiagonal,
    lowerLeft, Matrix.diagonal_apply, Matrix.one_apply, Pi.single_apply,
    Prod.mk.injEq]
  all_goals split_ifs <;> simp_all

theorem frame_swapped_det {n : ℕ} (l r : Fin n → ℂ) :
    ((frame l r).submatrix id (swapEquiv n)).det = ∏ x, stateDiagonal l x := by
  rw [frame_swapped, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal, Matrix.det_one, mul_one, mul_one]

end KempfNess.SISOFrame
