import KempfNess.TransferFibers
import Mathlib.Tactic

/-!
# Coefficient conjugation and duality of actual rational transfer functions

Reference notes Remark 8.4. General port dimensions and the real-coefficient SISO case.
-/

namespace KempfNess

open Matrix
open scoped Polynomial

noncomputable def rationalConjugation : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (starRingEnd ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective))

theorem rationalConjugation_polynomial (p : ℂ[X]) :
    rationalConjugation (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (p.map (starRingEnd ℂ)) := by
  have he := RatFunc.map_apply_div (Polynomial.mapRingHom (starRingEnd ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective)) p 1
  simpa only [map_one, div_one, rationalConjugation,
    RatFunc.coe_mapRingHom_eq_coe_map, Polynomial.coe_mapRingHom] using he

theorem rationalConjugation_C (z : ℂ) :
    rationalConjugation (RatFunc.C z) = RatFunc.C (star z) := by
  rw [← RatFunc.algebraMap_C, rationalConjugation_polynomial, Polynomial.map_C,
    RatFunc.algebraMap_C]
  rfl

theorem rationalConjugation_X : rationalConjugation (RatFunc.X : RatFunc ℂ) = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, rationalConjugation_polynomial, Polynomial.map_X,
    RatFunc.algebraMap_X]

theorem rationalConjugation_involutive : Function.Involutive rationalConjugation := by
  intro f
  induction f using RatFunc.induction_on with
  | f p q hq =>
    simp only [map_div₀, rationalConjugation_polynomial, Polynomial.map_map]
    have he : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext z
      exact star_star z
    simp only [he, Polynomial.map_id]

def HasRealRationalCoefficients (f : RatFunc ℂ) : Prop :=
  ∃ p q : ℝ[X], q ≠ 0 ∧ f =
    algebraMap ℂ[X] (RatFunc ℂ) (p.map Complex.ofRealHom) /
      algebraMap ℂ[X] (RatFunc ℂ) (q.map Complex.ofRealHom)

theorem real_polynomial_conjugation (p : ℝ[X]) :
    (p.map Complex.ofRealHom).map (starRingEnd ℂ) = p.map Complex.ofRealHom := by
  rw [Polynomial.map_map]
  have he : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x
    exact Complex.conj_ofReal x
  rw [he]

theorem rationalConjugation_of_real_coefficients {f : RatFunc ℂ}
    (hf : HasRealRationalCoefficients f) : rationalConjugation f = f := by
  obtain ⟨p, q, _, rfl⟩ := hf
  simp only [map_div₀, rationalConjugation_polynomial, real_polynomial_conjugation]

theorem rational_constant_adjoint {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    Mᴴ.map RatFunc.C = ((M.map RatFunc.C).map rationalConjugation)ᵀ := by
  ext i j
  exact (rationalConjugation_C (M j i)).symm

theorem rationalPencil_adjoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    rationalPencil Aᴴ = ((rationalPencil A).map rationalConjugation)ᵀ := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [rationalPencil, Matrix.scalar_apply, rationalConjugation_X,
      rationalConjugation_C]
  · simp [rationalPencil, Matrix.scalar_apply, h, Ne.symm h,
      rationalConjugation_C]

theorem rationalPencil_adjoint_inverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (rationalPencil Aᴴ)⁻¹ = (((rationalPencil A)⁻¹).map rationalConjugation)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [rationalPencil_adjoint, ← Matrix.transpose_mul]
  change (rationalConjugation.mapMatrix (rationalPencil A)⁻¹ *
    rationalConjugation.mapMatrix (rationalPencil A))ᵀ = 1
  rw [← map_mul, rationalPencil_inv_mul, map_one, Matrix.transpose_one]

namespace Realization

theorem rationalTransfer_dual {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.dual.rationalTransfer = (v.rationalTransfer.map rationalConjugation)ᵀ := by
  change v.Bᴴ.map RatFunc.C * (rationalPencil v.Aᴴ)⁻¹ * v.Cᴴ.map RatFunc.C = _
  rw [rational_constant_adjoint, rational_constant_adjoint, rationalPencil_adjoint_inverse,
    ← Matrix.transpose_mul, ← Matrix.transpose_mul]
  simp only [rationalTransfer, Matrix.map_mul, Matrix.mul_assoc]

theorem real_coefficient_siso_dual_transfer {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : HasRealRationalCoefficients (v.rationalTransfer 0 0)) :
    v.dual.rationalTransfer = v.rationalTransfer := by
  rw [rationalTransfer_dual]
  ext i j
  fin_cases i
  fin_cases j
  exact rationalConjugation_of_real_coefficients hv

theorem rationalTransfer_dual_eval {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (hz : v.OffSpectrum (star z)) :
    v.dual.rationalTransfer.map (RatFunc.eval (RingHom.id ℂ) z) =
      (v.rationalTransfer.map (RatFunc.eval (RingHom.id ℂ) (star z)))ᴴ := by
  have hr := v.resolvent_spec (star z) hz
  have hd : v.dual.IsResolvent z (v.resolvent (star z))ᴴ := by
    simpa only [star_star] using dual_resolvent v (star z) _ hr
  rw [rationalTransfer_eval_resolvent v.dual z _ hd,
    rationalTransfer_eval_resolvent v (star z) _ hr, transferAt_dual]

end Realization
end KempfNess
