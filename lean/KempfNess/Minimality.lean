import KempfNess.Gauge
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Controllability, observability, and gauge freeness

Source: reference notes §1.1. Controllability means that the columns of all
`A^k B` span the state space. Observability means that the common kernel of
all `C A^k` is zero. Minimality is their conjunction, as in the source.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def reachableColumn {n m p : ℕ} (v : KempfNess.Realization n m p)
    (index : ℕ × Fin m) : Fin n → ℂ := (v.A ^ index.1 * v.B).col index.2

def Controllable {n m p : ℕ} (v : KempfNess.Realization n m p) : Prop :=
  Submodule.span ℂ (Set.range v.reachableColumn) = ⊤

def Observable {n m p : ℕ} (v : KempfNess.Realization n m p) : Prop :=
  ∀ x : Fin n → ℂ, (∀ k : ℕ, (v.C * v.A ^ k) *ᵥ x = 0) → x = 0

def Minimal {n m p : ℕ} (v : KempfNess.Realization n m p) : Prop :=
  v.Controllable ∧ v.Observable

theorem fixes_reachableColumn {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (hA : X * v.A = v.A * X)
    (hB : X * v.B = v.B) (index : ℕ × Fin m) :
    X *ᵥ v.reachableColumn index = v.reachableColumn index := by
  have hpow : X * v.A ^ index.1 = v.A ^ index.1 * X :=
    (show Commute X v.A from hA).pow_right index.1
  have hmat : X * (v.A ^ index.1 * v.B) = v.A ^ index.1 * v.B := by
    rw [← Matrix.mul_assoc, hpow, Matrix.mul_assoc, hB]
  have hcol := congrArg (fun M => M.col index.2) hmat
  simpa only [reachableColumn, Matrix.col_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct] using hcol

theorem eq_one_of_controllable {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (X : Matrix (Fin n) (Fin n) ℂ)
    (hA : X * v.A = v.A * X) (hB : X * v.B = v.B) : X = 1 := by
  have hl : X.mulVecLin = (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) :=
    LinearMap.ext_on_range hv (fun index => fixes_reachableColumn v X hA hB index)
  apply Matrix.ext_of_mulVec_single
  intro j
  simpa only [Matrix.mulVecLin_apply, LinearMap.id_apply, Matrix.one_mulVec]
    using LinearMap.congr_fun hl (Pi.single j 1)

theorem eq_zero_of_controllable {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (X : Matrix (Fin n) (Fin n) ℂ)
    (hA : X * v.A = v.A * X) (hB : X * v.B = 0) : X = 0 := by
  have h : X + 1 = 1 := eq_one_of_controllable v hv (X + 1)
    (by simp [Matrix.add_mul, Matrix.mul_add, hA])
    (by simp [Matrix.add_mul, hB])
  apply add_right_cancel (b := (1 : Matrix (Fin n) (Fin n) ℂ))
  simpa using h

theorem gauge_stabilizer_trivial {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : gauge g v = v) : g = 1 := by
  have ha := congrArg KempfNess.Realization.A hg
  have hb := congrArg KempfNess.Realization.B hg
  change (↑g : Matrix (Fin n) (Fin n) ℂ) * v.A *
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) = v.A at ha
  change (↑g : Matrix (Fin n) (Fin n) ℂ) * v.B = v.B at hb
  have hcomm := congrArg (fun M => M * (↑g : Matrix (Fin n) (Fin n) ℂ)) ha
  simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at hcomm
  apply Units.ext
  exact eq_one_of_controllable v hv (↑g) hcomm hb

theorem minimal_gauge_stabilizer_trivial {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : gauge g v = v) : g = 1 :=
  gauge_stabilizer_trivial v hv.1 g hg

theorem orbitTangent_kernel_trivial {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (X : Matrix (Fin n) (Fin n) ℂ)
    (hA : (v.orbitTangent X).A = 0) (hB : (v.orbitTangent X).B = 0) : X = 0 := by
  exact eq_zero_of_controllable v hv X (sub_eq_zero.mp hA) hB

def zeroSystem (n m p : ℕ) : KempfNess.Realization n m p := ⟨0, 0, 0⟩

@[simp] theorem reachableColumn_zeroSystem {n m p : ℕ} (index : ℕ × Fin m) :
    (zeroSystem n m p).reachableColumn index = 0 := by
  simp only [reachableColumn, zeroSystem, Matrix.mul_zero]
  rfl

theorem zeroSystem_not_controllable {n m p : ℕ} (hn : 0 < n) :
    ¬ (zeroSystem n m p).Controllable := by
  intro hc
  have hs : Submodule.span ℂ (Set.range (zeroSystem n m p).reachableColumn) ≤
      (⊥ : Submodule ℂ (Fin n → ℂ)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨index, rfl⟩
    simp
  rw [show Submodule.span ℂ (Set.range (zeroSystem n m p).reachableColumn) = ⊤ from hc]
    at hs
  have hz : (fun _ : Fin n => (1 : ℂ)) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := hs (by simp)
  have hz' : (fun _ : Fin n => (1 : ℂ)) = 0 := by simpa using hz
  have he := congrFun hz' (⟨0, hn⟩ : Fin n)
  simp at he

theorem zeroSystem_not_minimal {n m p : ℕ} (hn : 0 < n) :
    ¬ (zeroSystem n m p).Minimal := fun h => zeroSystem_not_controllable hn h.1

end KempfNess.Realization
