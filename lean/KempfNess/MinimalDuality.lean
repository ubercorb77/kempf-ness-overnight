import KempfNess.RealizationHankel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Transpose duality for controllability and observability

The transpose realization exchanges the two minimality conditions in all
state and port dimensions. The proof uses algebraic dual separation of a
proper reachable subspace, without a reciprocity assumption.
-/

namespace KempfNess

open Matrix

theorem linearForm_eq_dot_basis {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (y : Fin n → ℂ) : f y = y ⬝ᵥ (fun i => f (Pi.single i 1)) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  have hi : (Pi.single i (y i) : Fin n → ℂ) =
      y i • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    ext j
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  rw [hi, map_smul, smul_eq_mul]

namespace Realization

theorem transpose_reachable_dot {n m p : ℕ} (v : KempfNess.Realization n m p)
    (index : ℕ × Fin p) (x : Fin n → ℂ) :
    v.transpose.reachableColumn index ⬝ᵥ x = ((v.C * v.A ^ index.1) *ᵥ x) index.2 := by
  change ((v.Aᵀ ^ index.1 * v.Cᵀ).col index.2) ⬝ᵥ x = _
  rw [← Matrix.transpose_pow, ← Matrix.transpose_mul]
  rfl

theorem observable_iff_transpose_controllable {n m p : ℕ}
    (v : KempfNess.Realization n m p) : v.Observable ↔ v.transpose.Controllable := by
  classical
  constructor
  · intro hv
    by_contra hc
    let S := Submodule.span ℂ (Set.range v.transpose.reachableColumn)
    have hs : S < ⊤ := lt_top_iff_ne_top.mpr hc
    obtain ⟨f, hf, hS⟩ := S.exists_dual_map_eq_bot_of_lt_top hs inferInstance
    let x : Fin n → ℂ := fun i => f (Pi.single i 1)
    have hx : x = 0 := hv x (by
      intro k
      ext j
      have hy : f (v.transpose.reachableColumn (k, j)) ∈ S.map f :=
        ⟨v.transpose.reachableColumn (k, j), Submodule.subset_span ⟨(k, j), rfl⟩, rfl⟩
      rw [hS, Submodule.mem_bot] at hy
      rw [linearForm_eq_dot_basis, transpose_reachable_dot] at hy
      exact hy)
    apply hf
    apply LinearMap.ext
    intro y
    change f y = 0
    rw [linearForm_eq_dot_basis]
    change y ⬝ᵥ x = 0
    rw [hx, dotProduct_zero]
  · intro hv x hx
    let f : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun y => y ⬝ᵥ x
        map_add' := fun y z => add_dotProduct y z x
        map_smul' := fun a y => smul_dotProduct a y x }
    have hf : f = 0 := LinearMap.ext_on_range hv (fun index => by
      change v.transpose.reachableColumn index ⬝ᵥ x = 0
      rw [transpose_reachable_dot, hx]
      rfl)
    ext i
    have hi := LinearMap.congr_fun hf (Pi.single i 1)
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, single_dotProduct, one_mul,
      LinearMap.zero_apply] using hi

theorem controllable_iff_transpose_observable {n m p : ℕ}
    (v : KempfNess.Realization n m p) : v.Controllable ↔ v.transpose.Observable := by
  simpa only [transpose_transpose] using
    (observable_iff_transpose_controllable v.transpose).symm

theorem minimal_transpose_iff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.transpose.Minimal ↔ v.Minimal := by
  rw [Minimal, Minimal, ← observable_iff_transpose_controllable,
    ← controllable_iff_transpose_observable, and_comm]

end Realization
end KempfNess
