import KempfNess.Energy
import KempfNess.OrbitOperator
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Invertibility of the orbit operator on controllable realizations

This supplies the existence of the inverse used by the quotient constructions.
The proof proceeds through the positive Frobenius Gram form; invertibility is
not an added hypothesis. The geometric identification of each quotient metric
remains separate.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def orbitOperatorLinearMap {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := v.orbitOperator
  map_add' X Y := by
    simp only [orbitOperator_formula, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' a X := by
    simp only [orbitOperator_formula, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
      RingHom.id_apply]

theorem orbitOperator_kernel_zero {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (X : Matrix (Fin n) (Fin n) ℂ)
    (hL : v.orbitOperator X = 0) : X = 0 := by
  by_contra hX
  have hp := gram_self_re_pos v hv X hX
  rw [gram_eq_adjoint_pairing] at hp
  change 0 < (KempfNess.frobenius X (v.orbitOperator X)).re at hp
  rw [hL] at hp
  simp [KempfNess.frobenius] at hp

theorem orbitOperator_injective {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Function.Injective v.orbitOperator := by
  intro X Y h
  apply sub_eq_zero.mp
  apply orbitOperator_kernel_zero v hv (X - Y)
  change v.orbitOperatorLinearMap (X - Y) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

theorem orbitOperator_bijective {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Function.Bijective v.orbitOperator := by
  have hi : Function.Injective v.orbitOperatorLinearMap := orbitOperator_injective v hv
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

noncomputable def orbitOperatorEquiv {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearEquiv.ofBijective v.orbitOperatorLinearMap (orbitOperator_bijective v hv)

theorem orbitOperator_existsUnique_solution {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (Y : Matrix (Fin n) (Fin n) ℂ) : ∃! X, v.orbitOperator X = Y := by
  obtain ⟨X, hX⟩ := (orbitOperator_bijective v hv).2 Y
  exact ⟨X, hX, fun Z hZ => (orbitOperator_injective v hv) (hZ.trans hX.symm)⟩

end KempfNess.Realization
