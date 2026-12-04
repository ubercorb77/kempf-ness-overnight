import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.LaurentSeries

/-!
# An injective Laurent expansion map at infinity

The rational indeterminate is sent to the inverse of the Laurent indeterminate.
Injectivity follows from transcendence, not from an assumed expansion theorem.
-/

namespace KempfNess

open scoped PowerSeries LaurentSeries

theorem reciprocal_variable_transcendental :
    Transcendental ℂ (RatFunc.X : RatFunc ℂ)⁻¹ := by
  intro h
  exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

noncomputable def reciprocalRationalHom : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ :=
  RatFunc.liftAlgHom (Polynomial.aeval (RatFunc.X : RatFunc ℂ)⁻¹)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp reciprocal_variable_transcendental))

theorem reciprocalRationalHom_C (z : ℂ) :
    reciprocalRationalHom (RatFunc.C z) = RatFunc.C z :=
  reciprocalRationalHom.commutes z

theorem reciprocalRationalHom_X :
    reciprocalRationalHom RatFunc.X = (RatFunc.X : RatFunc ℂ)⁻¹ := by
  have h := RatFunc.liftAlgHom_apply_div
    (Polynomial.aeval (RatFunc.X : RatFunc ℂ)⁻¹)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp reciprocal_variable_transcendental))
    Polynomial.X 1
  simpa only [map_one, div_one, RatFunc.algebraMap_X, Polynomial.aeval_X] using h

noncomputable def rationalInfinityHom : RatFunc ℂ →+* ℂ⸨X⸩ :=
  (RatFunc.coeAlgHom ℂ).toRingHom.comp reciprocalRationalHom.toRingHom

theorem rationalInfinityHom_injective : Function.Injective rationalInfinityHom :=
  rationalInfinityHom.injective

theorem rationalInfinityHom_C (z : ℂ) :
    rationalInfinityHom (RatFunc.C z) = ((PowerSeries.C ℂ z : ℂ⟦X⟧) : ℂ⸨X⸩) := by
  simp [rationalInfinityHom, reciprocalRationalHom_C]

theorem rationalInfinityHom_X : rationalInfinityHom RatFunc.X =
    (((PowerSeries.X : ℂ⟦X⟧) : ℂ⸨X⸩))⁻¹ := by
  simp [rationalInfinityHom, reciprocalRationalHom_X, map_inv₀]

theorem laurent_variable_ne_zero :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) ≠ 0 := by
  intro h
  apply (PowerSeries.X_ne_zero (R := ℂ))
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  simpa only [map_zero] using h

end KempfNess
