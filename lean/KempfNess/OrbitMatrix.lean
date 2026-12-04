import KempfNess.Ellipticity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A concrete matrix for the orbit tangent map

The finite coordinate encodings preserve the actual complex Frobenius
pairings. The matrix adjoint and Gram matrix are connected to the previously
defined realization adjoint and orbit operator.
-/

namespace KempfNess

open Matrix
open scoped ComplexOrder

abbrev StateIndex (n : ℕ) := Fin n × Fin n
abbrev RealizationIndex (n m p : ℕ) := (Fin n × Fin n) ⊕ ((Fin n × Fin m) ⊕ (Fin p × Fin n))

def stateMatrix {n : ℕ} (x : StateIndex n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => x (i, j)

def stateVector {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : StateIndex n → ℂ :=
  fun a => X a.1 a.2

@[simp] theorem stateMatrix_stateVector {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    stateMatrix (stateVector X) = X := rfl

@[simp] theorem stateVector_stateMatrix {n : ℕ} (x : StateIndex n → ℂ) :
    stateVector (stateMatrix x) = x := rfl

theorem stateMatrix_injective {n : ℕ} : Function.Injective (@stateMatrix n) := by
  intro x y h
  have hh := congrArg stateVector h
  simpa only [stateVector_stateMatrix] using hh

theorem state_pairing {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    star (stateVector X) ⬝ᵥ stateVector Y = frobenius X Y := by
  simp [dotProduct, stateVector, frobenius, Fintype.sum_prod_type]

theorem vector_adjoint_pairing {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (x : β → ℂ) (y : α → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

namespace Realization

def vector {n m p : ℕ} (v : KempfNess.Realization n m p) : RealizationIndex n m p → ℂ
  | Sum.inl (i, j) => v.A i j
  | Sum.inr (Sum.inl (i, j)) => v.B i j
  | Sum.inr (Sum.inr (i, j)) => v.C i j

def ofVector {n m p : ℕ} (x : RealizationIndex n m p → ℂ) : KempfNess.Realization n m p :=
  ⟨fun i j => x (Sum.inl (i, j)), fun i j => x (Sum.inr (Sum.inl (i, j))),
    fun i j => x (Sum.inr (Sum.inr (i, j)))⟩

@[simp] theorem ofVector_vector {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ofVector v.vector = v := by cases v; rfl

@[simp] theorem vector_ofVector {n m p : ℕ} (x : RealizationIndex n m p → ℂ) :
    (ofVector x).vector = x := by
  funext a
  rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl

theorem vector_injective {n m p : ℕ} : Function.Injective (@vector n m p) := by
  intro v w h
  have hh := congrArg ofVector h
  simpa only [ofVector_vector] using hh

theorem vector_pairing {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    star v.vector ⬝ᵥ w.vector = v.frobenius w := by
  simp [dotProduct, vector, frobenius, KempfNess.frobenius, Fintype.sum_sum_type,
    Fintype.sum_prod_type, add_assoc]

theorem vector_add {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    (v.add w).vector = v.vector + w.vector := by
  funext a
  rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl

theorem vector_smul {n m p : ℕ} (v : KempfNess.Realization n m p) (a : ℂ) :
    (v.smul a).vector = a • v.vector := by
  funext i
  rcases i with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl

theorem orbitTangent_add {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    v.orbitTangent (X + Y) = (v.orbitTangent X).add (v.orbitTangent Y) := by
  unfold orbitTangent add
  congr 1 <;> simp only [Matrix.add_mul, Matrix.mul_add, neg_add]
  abel

theorem orbitTangent_smul {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    v.orbitTangent (a • X) = (v.orbitTangent X).smul a := by
  simp [orbitTangent, smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem orbitTangent_injective {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Function.Injective v.orbitTangent := by
  intro X Y h
  have hA := congrArg KempfNess.Realization.A h
  have hB := congrArg KempfNess.Realization.B h
  change X * v.A - v.A * X = Y * v.A - v.A * Y at hA
  change X * v.B = Y * v.B at hB
  apply sub_eq_zero.mp
  apply orbitTangent_kernel_trivial v hv (X - Y)
  · change (X - Y) * v.A - v.A * (X - Y) = 0
    calc
      _ = (X * v.A - v.A * X) - (Y * v.A - v.A * Y) := by noncomm_ring
      _ = 0 := by rw [hA, sub_self]
  · change (X - Y) * v.B = 0
    rw [Matrix.sub_mul, hB, sub_self]

noncomputable def tangentVectorLinearMap {n m p : ℕ} (v : KempfNess.Realization n m p) :
    (StateIndex n → ℂ) →ₗ[ℂ] (RealizationIndex n m p → ℂ) where
  toFun x := (v.orbitTangent (stateMatrix x)).vector
  map_add' x y := by
    change (v.orbitTangent (stateMatrix x + stateMatrix y)).vector = _
    rw [orbitTangent_add, vector_add]
  map_smul' a x := by
    change (v.orbitTangent (a • stateMatrix x)).vector = _
    rw [orbitTangent_smul, vector_smul]
    rfl

noncomputable def orbitMatrix {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix (RealizationIndex n m p) (StateIndex n) ℂ :=
  LinearMap.toMatrix' v.tangentVectorLinearMap

theorem orbitMatrix_mulVec {n m p : ℕ} (v : KempfNess.Realization n m p)
    (x : StateIndex n → ℂ) :
    v.orbitMatrix *ᵥ x = (v.orbitTangent (stateMatrix x)).vector :=
  LinearMap.toMatrix'_mulVec v.tangentVectorLinearMap x

theorem orbitMatrix_adjoint_mulVec {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.orbitMatrixᴴ *ᵥ w.vector = stateVector (v.orbitAdjoint w) := by
  classical
  have hp : ∀ x : StateIndex n → ℂ,
      star x ⬝ᵥ (v.orbitMatrixᴴ *ᵥ w.vector) = star x ⬝ᵥ stateVector (v.orbitAdjoint w) := by
    intro x
    rw [← vector_adjoint_pairing, orbitMatrix_mulVec, vector_pairing, orbitAdjoint_pairing]
    exact (state_pairing (stateMatrix x) (v.orbitAdjoint w)).symm
  funext i
  simpa [dotProduct, Pi.single_apply] using hp (Pi.single i 1)

theorem orbitMatrix_gram_mulVec {n m p : ℕ} (v : KempfNess.Realization n m p)
    (x : StateIndex n → ℂ) :
    (v.orbitMatrixᴴ * v.orbitMatrix) *ᵥ x = stateVector (v.orbitOperator (stateMatrix x)) := by
  rw [← Matrix.mulVec_mulVec, orbitMatrix_mulVec, orbitMatrix_adjoint_mulVec]
  rfl

theorem orbitMatrix_mulVec_injective {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Function.Injective (fun x => v.orbitMatrix *ᵥ x) := by
  intro x y h
  change v.orbitMatrix *ᵥ x = v.orbitMatrix *ᵥ y at h
  rw [orbitMatrix_mulVec, orbitMatrix_mulVec] at h
  exact stateMatrix_injective (orbitTangent_injective v hv (vector_injective h))

theorem orbitMatrix_gram_posDef {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : (v.orbitMatrixᴴ * v.orbitMatrix).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (orbitMatrix_mulVec_injective v hv)

end Realization
end KempfNess
