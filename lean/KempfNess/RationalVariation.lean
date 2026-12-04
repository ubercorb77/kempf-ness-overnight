import KempfNess.VariationSeries
import KempfNess.InfinitesimalRealization

/-!
# The rational transfer variation and its exact kernel

The actual resolvent expression is expanded by an injective Laurent map.
Its coefficients are the Markov variations. At a minimal realization, zero
rational variation is therefore equivalent to a unique gauge tangent.
-/

namespace KempfNess.Realization

open Matrix
open scoped PowerSeries LaurentSeries

noncomputable def rationalTransferVariation {n m p : ℕ}
    (v w : KempfNess.Realization n m p) : Matrix (Fin p) (Fin m) (RatFunc ℂ) :=
  w.C.map RatFunc.C * (rationalPencil v.A)⁻¹ * v.B.map RatFunc.C +
    v.C.map RatFunc.C * (rationalPencil v.A)⁻¹ * w.A.map RatFunc.C *
      (rationalPencil v.A)⁻¹ * v.B.map RatFunc.C +
    v.C.map RatFunc.C * (rationalPencil v.A)⁻¹ * w.B.map RatFunc.C

theorem rationalTransferVariation_infinity {n m p : ℕ}
    (v w : KempfNess.Realization n m p) :
    (v.rationalTransferVariation w).map rationalInfinityHom =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) •
        (v.markovVariationSeries w).map (HahnSeries.ofPowerSeries ℤ ℂ) := by
  simp only [rationalTransferVariation,
    Matrix.map_add rationalInfinityHom (map_add rationalInfinityHom),
    Matrix.map_mul, rational_constants_infinity, rational_inverse_infinity,
    markovVariationSeries, stateVariationSeries_eq_resolvent_product,
    Matrix.map_add (HahnSeries.ofPowerSeries ℤ ℂ) (map_add _),
    matrix_map_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]

theorem rationalTransferVariation_zero_iff_markovVariation_zero {n m p : ℕ}
    (v w : KempfNess.Realization n m p) :
    v.rationalTransferVariation w = 0 ↔ ∀ k, v.markovVariation w k = 0 := by
  rw [← markovVariationSeries_zero_iff]
  constructor
  · intro h
    have he := congrArg (fun M : Matrix (Fin p) (Fin m) (RatFunc ℂ) =>
      M.map rationalInfinityHom) h
    change (v.rationalTransferVariation w).map rationalInfinityHom =
      (0 : Matrix (Fin p) (Fin m) (RatFunc ℂ)).map rationalInfinityHom at he
    rw [rationalTransferVariation_infinity, Matrix.map_zero _ (map_zero _)] at he
    apply Matrix.ext
    intro i j
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    have hij := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he
    change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) *
      HahnSeries.ofPowerSeries ℤ ℂ (v.markovVariationSeries w i j) = 0 at hij
    simpa only [Matrix.zero_apply, map_zero] using
      (mul_eq_zero.mp hij).resolve_left laurent_variable_ne_zero
  · intro h
    have he : (v.rationalTransferVariation w).map rationalInfinityHom = 0 := by
      rw [rationalTransferVariation_infinity, h, Matrix.map_zero _ (map_zero _), smul_zero]
    apply Matrix.ext
    intro i j
    apply rationalInfinityHom_injective
    simpa only [Matrix.map_apply, Matrix.zero_apply, map_zero] using
      congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he

theorem rationalTransferVariation_eq_iff_markovVariation_eq {n m p : ℕ}
    (v w z : KempfNess.Realization n m p) :
    v.rationalTransferVariation w = v.rationalTransferVariation z ↔
      ∀ k, v.markovVariation w k = v.markovVariation z k := by
  rw [← markovVariationSeries_eq_iff]
  constructor
  · intro h
    have he := congrArg (fun M : Matrix (Fin p) (Fin m) (RatFunc ℂ) =>
      M.map rationalInfinityHom) h
    change (v.rationalTransferVariation w).map rationalInfinityHom =
      (v.rationalTransferVariation z).map rationalInfinityHom at he
    rw [rationalTransferVariation_infinity, rationalTransferVariation_infinity] at he
    apply Matrix.ext
    intro i j
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    exact mul_left_cancel₀ laurent_variable_ne_zero
      (congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he)
  · intro h
    have he : (v.rationalTransferVariation w).map rationalInfinityHom =
        (v.rationalTransferVariation z).map rationalInfinityHom := by
      rw [rationalTransferVariation_infinity, rationalTransferVariation_infinity, h]
    apply Matrix.ext
    intro i j
    apply rationalInfinityHom_injective
    exact congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he

theorem rationalTransferVariation_zero_iff_existsUnique_tangent {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) :
    v.rationalTransferVariation w = 0 ↔ ∃! X, v.orbitTangent X = w := by
  rw [rationalTransferVariation_zero_iff_markovVariation_zero,
    markovVariation_zero_iff_existsUnique_tangent v w hv]

theorem rationalTransferVariation_eq_of_markovVariation_eq {n m p : ℕ}
    (v w v' w' : KempfNess.Realization n m p)
    (h : ∀ k, v.markovVariation w k = v'.markovVariation w' k) :
    v.rationalTransferVariation w = v'.rationalTransferVariation w' := by
  have hs : v.markovVariationSeries w = v'.markovVariationSeries w' := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro k
    have he := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M i j) (h k)
    simpa only [← markovVariationSeries_coeff, Matrix.map_apply] using he
  have he : (v.rationalTransferVariation w).map rationalInfinityHom =
      (v'.rationalTransferVariation w').map rationalInfinityHom := by
    rw [rationalTransferVariation_infinity, rationalTransferVariation_infinity, hs]
  apply Matrix.ext
  intro i j
  apply rationalInfinityHom_injective
  exact congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he

end KempfNess.Realization
