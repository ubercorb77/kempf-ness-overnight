import KempfNess.Markov
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Reachability, observation and the Markov Hankel map

Finite combinations of reachable columns form a linear map onto the state
space precisely when the realization is controllable. Observation records all
future outputs. Their composite depends only on the Markov parameters.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def reachMap {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ((ℕ × Fin m) →₀ ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Finsupp.linearCombination ℂ v.reachableColumn

noncomputable def observeMap {n m p : ℕ} (v : KempfNess.Realization n m p) :
    (Fin n → ℂ) →ₗ[ℂ] (ℕ → Fin p → ℂ) :=
  LinearMap.pi (fun k => (v.C * v.A ^ k).mulVecLin)

noncomputable def hankelMap {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ((ℕ × Fin m) →₀ ℂ) →ₗ[ℂ] (ℕ → Fin p → ℂ) :=
  v.observeMap.comp v.reachMap

@[simp] theorem reachMap_single {n m p : ℕ} (v : KempfNess.Realization n m p)
    (index : ℕ × Fin m) (a : ℂ) :
    v.reachMap (Finsupp.single index a) = a • v.reachableColumn index :=
  Finsupp.linearCombination_single ℂ a index

@[simp] theorem observeMap_apply {n m p : ℕ} (v : KempfNess.Realization n m p)
    (x : Fin n → ℂ) (k : ℕ) : v.observeMap x k = (v.C * v.A ^ k) *ᵥ x := rfl

theorem controllable_iff_reachMap_surjective {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.Controllable ↔ Function.Surjective v.reachMap := by
  rw [← LinearMap.range_eq_top, reachMap, Finsupp.range_linearCombination]
  rfl

theorem observable_iff_observeMap_injective {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.Observable ↔ Function.Injective v.observeMap := by
  constructor
  · intro hv x y hxy
    apply sub_eq_zero.mp
    apply hv
    intro k
    change v.observeMap (x - y) k = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun hxy k)
  · intro hv x hx
    apply hv
    rw [map_zero]
    exact funext hx

theorem observe_reachable {n m p : ℕ} (v : KempfNess.Realization n m p)
    (index : ℕ × Fin m) (k : ℕ) :
    v.observeMap (v.reachableColumn index) k = (v.markov (k + index.1)).col index.2 := by
  change ((v.C * v.A ^ k) * (v.A ^ index.1 * v.B)).col index.2 = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc v.C, ← pow_add]
  rfl

theorem state_reachable_succ {n m p : ℕ} (v : KempfNess.Realization n m p)
    (index : ℕ × Fin m) :
    v.A *ᵥ v.reachableColumn index = v.reachableColumn (index.1 + 1, index.2) := by
  change (v.A * (v.A ^ index.1 * v.B)).col index.2 = (v.A ^ (index.1 + 1) * v.B).col index.2
  rw [pow_succ', Matrix.mul_assoc]

theorem hankelMap_eq_of_markov_eq {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (h : ∀ k, v.markov k = w.markov k) : v.hankelMap = w.hankelMap := by
  apply Finsupp.lhom_ext
  intro index a
  ext k i
  simp only [hankelMap, LinearMap.comp_apply, reachMap_single, map_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [observe_reachable, observe_reachable, h]

theorem markov_eq_of_hankelMap_eq {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (h : v.hankelMap = w.hankelMap) (k : ℕ) : v.markov k = w.markov k := by
  ext i j
  have he := congrArg (fun f => f (Finsupp.single (0, j) 1) k i) h
  simpa only [hankelMap, LinearMap.comp_apply, reachMap_single, one_smul,
    observe_reachable, add_zero, Matrix.col_apply] using he

theorem reachMap_ker_le_of_markov_eq {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Observable) (h : ∀ k, v.markov k = w.markov k) :
    LinearMap.ker w.reachMap ≤ LinearMap.ker v.reachMap := by
  intro c hc
  change w.reachMap c = 0 at hc
  change v.reachMap c = 0
  apply (observable_iff_observeMap_injective v).mp hv
  have he := LinearMap.congr_fun (hankelMap_eq_of_markov_eq v w h) c
  change v.observeMap (v.reachMap c) = w.observeMap (w.reachMap c) at he
  simpa only [hc, map_zero] using he

end KempfNess.Realization
