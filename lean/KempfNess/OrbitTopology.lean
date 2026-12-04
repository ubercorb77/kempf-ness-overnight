import KempfNess.Minimality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The ambient orbit and a nonminimal closed orbit

The ambient space is the finite product of complex matrix spaces appearing in
reference notes §1.1, equipped with its usual product topology.
-/

namespace KempfNess.Realization

open Matrix

abbrev Ambient (n m p : ℕ) :=
  Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin m) ℂ × Matrix (Fin p) (Fin n) ℂ

def coordinates {n m p : ℕ} (v : KempfNess.Realization n m p) : Ambient n m p :=
  (v.A, v.B, v.C)

def coordinateEquiv (n m p : ℕ) : KempfNess.Realization n m p ≃ Ambient n m p where
  toFun := coordinates
  invFun := fun v => ⟨v.1, v.2.1, v.2.2⟩
  left_inv := fun v => by cases v; rfl
  right_inv := fun v => by rcases v with ⟨A, B, C⟩; rfl

def orbitSet {n m p : ℕ} (v : KempfNess.Realization n m p) : Set (Ambient n m p) :=
  Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => coordinates (gauge g v))

@[simp] theorem gauge_zeroSystem {n m p : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : gauge g (zeroSystem n m p) = zeroSystem n m p := by
  simp [gauge, conjugate, zeroSystem]

@[simp] theorem zeroSystem_moment {n m p : ℕ} : (zeroSystem n m p).moment = 0 := by
  simp [moment, zeroSystem]

theorem orbitSet_zeroSystem (n m p : ℕ) :
    orbitSet (zeroSystem n m p) = {0} := by
  simp [orbitSet, coordinates, zeroSystem, gauge, conjugate]

theorem zeroSystem_closed_orbit (n m p : ℕ) : IsClosed (orbitSet (zeroSystem n m p)) := by
  rw [orbitSet_zeroSystem]
  exact isClosed_singleton

theorem nonminimal_closed_orbit_counterexample :
    ¬ (zeroSystem 1 1 1).Minimal ∧ IsClosed (orbitSet (zeroSystem 1 1 1)) :=
  ⟨zeroSystem_not_minimal (by decide), zeroSystem_closed_orbit 1 1 1⟩

theorem not_nonminimal_iff_nonclosed :
    ¬ ∀ v : KempfNess.Realization 1 1 1, (¬ v.Minimal ↔ ¬ IsClosed (orbitSet v)) := by
  intro h
  exact ((h (zeroSystem 1 1 1)).mp nonminimal_closed_orbit_counterexample.1)
    nonminimal_closed_orbit_counterexample.2

end KempfNess.Realization
