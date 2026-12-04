import KempfNess.MatrixSeries
import KempfNess.RationalTransfer

/-!
# Rational transfer equality is exactly Markov equality

The source rational transfer formula is embedded into Laurent series at
infinity. Its coefficients are identified using the checked formal matrix
geometric series, and injectivity supplies the converse.
-/

namespace KempfNess

open Matrix
open scoped PowerSeries LaurentSeries

theorem rational_constants_infinity {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    (M.map RatFunc.C).map rationalInfinityHom =
      (M.map (PowerSeries.C ℂ)).map (HahnSeries.ofPowerSeries ℤ ℂ) := by
  apply Matrix.ext
  intro i j
  exact rationalInfinityHom_C (M i j)

theorem stateSeries_laurent_resolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (rationalPencil A).map rationalInfinityHom *
      (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) •
        (stateSeries A).map (HahnSeries.ofPowerSeries ℤ ℂ)) = 1 := by
  let f := HahnSeries.ofPowerSeries ℤ ℂ
  let t : ℂ⸨X⸩ := f PowerSeries.X
  let a := (A.map (PowerSeries.C ℂ)).map f
  let s := (stateSeries A).map f
  have hs : (1 - t • a) * s = 1 := by
    have h := congrArg f.mapMatrix (stateSeries_resolvent_identity A)
    simp only [map_mul, map_sub, map_one] at h
    change (1 - (PowerSeries.X • A.map (PowerSeries.C ℂ)).map f) * s = 1 at h
    rw [Matrix.map_smul' f _ _ (map_mul f)] at h
    exact h
  have hp : (rationalPencil A).map rationalInfinityHom = t⁻¹ • 1 - a := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [rationalPencil, Matrix.scalar_apply, Matrix.smul_apply,
        smul_eq_mul, rationalInfinityHom_C, rationalInfinityHom_X, t, a, f]
    · simp [rationalPencil, Matrix.scalar_apply, Matrix.smul_apply,
        smul_eq_mul, rationalInfinityHom_C, hij, a, f]
  change (rationalPencil A).map rationalInfinityHom * (t • s) = 1
  have hcancel : t * t⁻¹ = 1 := mul_inv_cancel₀ laurent_variable_ne_zero
  calc
    _ = s - t • (a * s) := by
      rw [hp, Matrix.mul_smul (t⁻¹ • 1 - a) t s, Matrix.sub_mul,
        Matrix.smul_mul t⁻¹ (1 : Matrix (Fin n) (Fin n) ℂ⸨X⸩) s, Matrix.one_mul,
        smul_sub, smul_smul t t⁻¹ s, hcancel, one_smul]
    _ = (1 - t • a) * s := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul t a s]
    _ = 1 := hs

theorem rational_inverse_infinity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((rationalPencil A)⁻¹).map rationalInfinityHom =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) •
        (stateSeries A).map (HahnSeries.ofPowerSeries ℤ ℂ) := by
  have hl : ((rationalPencil A)⁻¹).map rationalInfinityHom *
      (rationalPencil A).map rationalInfinityHom = 1 := by
    have h := congrArg rationalInfinityHom.mapMatrix (rationalPencil_inv_mul A)
    simpa only [map_mul, map_one, RingHom.mapMatrix_apply] using h
  calc
    _ = ((rationalPencil A)⁻¹).map rationalInfinityHom *
        ((rationalPencil A).map rationalInfinityHom *
          (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) •
            (stateSeries A).map (HahnSeries.ofPowerSeries ℤ ℂ))) := by
      rw [stateSeries_laurent_resolvent, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hl, Matrix.one_mul]

namespace Realization

theorem rationalTransfer_infinity {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.rationalTransfer.map rationalInfinityHom =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) •
        v.markovSeries.map (HahnSeries.ofPowerSeries ℤ ℂ) := by
  simp only [rationalTransfer, markovSeries, Matrix.map_mul, rational_constants_infinity,
    rational_inverse_infinity, Matrix.mul_smul, Matrix.smul_mul]

theorem rationalTransfer_eq_iff_markov_eq {n m p : ℕ}
    (v w : KempfNess.Realization n m p) :
    v.rationalTransfer = w.rationalTransfer ↔ ∀ k, v.markov k = w.markov k := by
  constructor
  · intro h
    apply (markovSeries_eq_iff v w).mp
    have he := congrArg (fun M : Matrix (Fin p) (Fin m) (RatFunc ℂ) =>
      M.map rationalInfinityHom) h
    change v.rationalTransfer.map rationalInfinityHom =
      w.rationalTransfer.map rationalInfinityHom at he
    rw [rationalTransfer_infinity, rationalTransfer_infinity] at he
    apply Matrix.ext
    intro i j
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    have hij := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he
    exact mul_left_cancel₀ laurent_variable_ne_zero hij
  · intro h
    have hs := (markovSeries_eq_iff v w).mpr h
    have he : v.rationalTransfer.map rationalInfinityHom =
        w.rationalTransfer.map rationalInfinityHom := by
      rw [rationalTransfer_infinity, rationalTransfer_infinity, hs]
    apply Matrix.ext
    intro i j
    apply rationalInfinityHom_injective
    exact congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he

end Realization
end KempfNess
