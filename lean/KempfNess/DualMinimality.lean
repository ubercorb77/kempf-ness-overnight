import KempfNess.GramNormal
import KempfNess.MinimalDuality
import Mathlib.Tactic

/-!
# Conjugate-transpose minimality and the exact dual eigenframe

Reference notes section 8 and Theorem 8.8. Eigenframes are not renormalized.
-/

namespace KempfNess.Realization

open Matrix
open scoped ComplexOrder

theorem dual_observability_pairing {n m p : ℕ} (v : KempfNess.Realization n m p)
    (index : ℕ × Fin m) (x : Fin n → ℂ) :
    v.reachableColumn index ⬝ᵥ (star x) =
      star (((v.dual.C * v.dual.A ^ index.1) *ᵥ x) index.2) := by
  have he : v.dual.C * v.dual.A ^ index.1 = (v.A ^ index.1 * v.B)ᴴ := by
    simp only [dual, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow]
  rw [he]
  simp only [reachableColumn, Matrix.col_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_sum, StarMul.star_mul, star_star, Pi.star_apply, mul_comm]

theorem dual_observable_of_controllable {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : v.dual.Observable := by
  intro x hx
  let f : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun y => y ⬝ᵥ star x
      map_add' := fun y z => add_dotProduct y z (star x)
      map_smul' := fun a y => smul_dotProduct a y (star x) }
  have hf : f = 0 := LinearMap.ext_on_range hv (fun index => by
    change v.reachableColumn index ⬝ᵥ star x = 0
    rw [dual_observability_pairing, hx]
    simp)
  ext i
  have hi := LinearMap.congr_fun hf (Pi.single i 1)
  have he : star (x i) = 0 := by
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, single_dotProduct, one_mul,
      LinearMap.zero_apply, Pi.star_apply] using hi
  simpa only [star_star, star_zero] using congrArg star he

theorem controllable_of_dual_observable {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.dual.Observable) : v.Controllable := by
  classical
  by_contra hc
  let S := Submodule.span ℂ (Set.range v.reachableColumn)
  have hs : S < ⊤ := lt_top_iff_ne_top.mpr hc
  obtain ⟨f, hf, hS⟩ := S.exists_dual_map_eq_bot_of_lt_top hs inferInstance
  let x : Fin n → ℂ := fun i => star (f (Pi.single i 1))
  have hstar : star x = fun i => f (Pi.single i 1) := by
    ext i
    simp only [Pi.star_apply, x, star_star]
  have hx : x = 0 := hv x (by
    intro k
    ext j
    have hy : f (v.reachableColumn (k, j)) ∈ S.map f :=
      ⟨v.reachableColumn (k, j), Submodule.subset_span ⟨(k, j), rfl⟩, rfl⟩
    rw [hS, Submodule.mem_bot] at hy
    have he : star (((v.dual.C * v.dual.A ^ k) *ᵥ x) j) = 0 := by
      rw [← dual_observability_pairing v (k, j) x, hstar, ← linearForm_eq_dot_basis]
      exact hy
    simpa only [star_star, star_zero] using congrArg star he)
  have hvalues : (fun i => f (Pi.single i 1)) = 0 := by
    rw [← hstar, hx, star_zero]
  apply hf
  apply LinearMap.ext
  intro y
  change f y = 0
  rw [linearForm_eq_dot_basis, hvalues, dotProduct_zero]

theorem dual_observable_iff_controllable {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.dual.Observable ↔ v.Controllable :=
  ⟨controllable_of_dual_observable v, dual_observable_of_controllable v⟩

theorem dual_controllable_iff_observable {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.dual.Controllable ↔ v.Observable := by
  simpa only [dual_dual] using (dual_observable_iff_controllable v.dual).symm

theorem minimal_dual_iff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.dual.Minimal ↔ v.Minimal := by
  rw [Minimal, Minimal, dual_controllable_iff_observable, dual_observable_iff_controllable,
    and_comm]

theorem dual_conjugate {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (L : Matrix (Fin n) (Fin n) ℂ) :
    (conjugate g L)ᴴ = conjugate (contragredient g) Lᴴ := by
  change ((g : Matrix (Fin n) (Fin n) ℂ) * L *
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))ᴴ =
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * Lᴴ * (g : Matrix (Fin n) (Fin n) ℂ)ᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem dual_eigenframe {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : Fin n → ℂ) :
    (conjugate g (Matrix.diagonal l))ᴴ =
      conjugate (contragredient g) (Matrix.diagonal (fun i => star (l i))) := by
  rw [dual_conjugate, Master.diagonal_conjTranspose_function]

theorem dual_frame_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    GramNormal.frameGram (contragredient g) = (GramNormal.frameGram g)⁻¹ := by
  simp only [GramNormal.frameGram, contragredient, Matrix.conjTranspose_conjTranspose,
    inverse_gauge_gram]

end KempfNess.Realization
