import KempfNess.Gauge
import KempfNess.Gram
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Algebra of the displayed Kirwan–Ness field and a gradient counterexample

Source: reference notes Theorem 5.4, with the Frobenius metric of §1.1.
`transferVariation` is the displayed differential expression. Its identification
with the derivative of a matrix-valued resolvent path is a separate obligation.
The one-dimensional gradient counterexample below is an actual derivative proof.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def transferVariation {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin p) (Fin m) ℂ :=
  w.C * R * v.B + v.C * R * w.A * R * v.B + v.C * R * w.B

theorem transferVariation_orbitTangent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (R X : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    v.transferVariation (v.orbitTangent X) R = 0 := by
  have hc : v.C * R * (X * v.A - v.A * X) * R * v.B =
      v.C * (X * R - R * X) * v.B := by
    have h := congrArg (fun Z => v.C * Z * v.B) (resolvent_commutator v z R X hR)
    simpa only [Matrix.mul_assoc] using h
  unfold transferVariation orbitTangent
  rw [hc]
  simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

noncomputable def kirwanField {n m p : ℕ} (v : KempfNess.Realization n m p) :
    KempfNess.Realization n m p :=
  ⟨v.A * v.moment - v.moment * v.A, -(v.moment * v.B), v.C * v.moment⟩

theorem kirwanField_eq_orbitTangent {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.kirwanField = v.orbitTangent (-v.moment) := by
  unfold kirwanField orbitTangent
  congr 1 <;> simp [Matrix.neg_mul, Matrix.mul_neg]
  noncomm_ring

theorem kirwanField_transferVariation_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (z : ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    v.transferVariation v.kirwanField R = 0 := by
  rw [kirwanField_eq_orbitTangent]
  exact transferVariation_orbitTangent v z R (-v.moment) hR

noncomputable def momentEnergy {n m p : ℕ} (v : KempfNess.Realization n m p) : ℝ :=
  (KempfNess.frobenius v.moment v.moment).re / 2

def scalarSystem (b c : ℝ) : KempfNess.Realization 1 1 1 :=
  ⟨0, fun _ _ => (b : ℂ), fun _ _ => (c : ℂ)⟩

theorem scalarSystem_moment (b c : ℝ) :
    (scalarSystem b c).moment = fun _ _ => ((b ^ 2 - c ^ 2 : ℝ) : ℂ) := by
  ext i j
  simp [moment, scalarSystem, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, pow_two]

theorem scalarSystem_momentEnergy (b c : ℝ) :
    (scalarSystem b c).momentEnergy = (b ^ 2 - c ^ 2) ^ 2 / 2 := by
  rw [momentEnergy, scalarSystem_moment]
  simp [KempfNess.frobenius, Complex.star_def, pow_two]

theorem scalar_kirwan_B : ((scalarSystem 2 1).kirwanField.B 0 0).re = -6 := by
  simp only [kirwanField, scalarSystem_moment]
  norm_num [scalarSystem, Matrix.mul_apply]

theorem scalar_momentEnergy_derivative :
    HasDerivAt (fun b : ℝ => (scalarSystem b 1).momentEnergy) 12 2 := by
  simp_rw [scalarSystem_momentEnergy]
  convert (((((hasDerivAt_id (2 : ℝ)).pow 2).sub_const ((1 : ℝ) ^ 2)).pow 2).div_const 2)
    using 1
  norm_num

theorem scalar_momentEnergy_derivative_general (b c : ℝ) :
    HasDerivAt (fun x : ℝ => (scalarSystem x c).momentEnergy)
      (2 * b * (b ^ 2 - c ^ 2)) b := by
  simp_rw [scalarSystem_momentEnergy]
  convert (((((hasDerivAt_id b).pow 2).sub_const (c ^ 2)).pow 2).div_const 2)
    using 1
  simp
  ring

theorem frobenius_scalar_B (v : KempfNess.Realization 1 1 1) :
    (v.frobenius (scalarSystem 1 0)).re = (v.B 0 0).re := by
  simp [frobenius, KempfNess.frobenius, scalarSystem, Complex.star_def]

/-- Under the stated real Frobenius metric, a claimed negative gradient must
give this directional derivative by negating its B component. It does not. -/
theorem kirwanField_not_stated_negative_gradient :
    ¬ HasDerivAt (fun b : ℝ => (scalarSystem b 1).momentEnergy)
      (-((scalarSystem 2 1).kirwanField.B 0 0).re) 2 := by
  intro h
  have he := scalar_momentEnergy_derivative.unique h
  rw [scalar_kirwan_B] at he
  norm_num at he

theorem kirwanField_frobenius_gradient_counterexample :
    ¬ HasDerivAt (fun b : ℝ => (scalarSystem b 1).momentEnergy)
      (-((scalarSystem 2 1).kirwanField.frobenius (scalarSystem 1 0)).re) 2 := by
  rw [frobenius_scalar_B]
  exact kirwanField_not_stated_negative_gradient

end KempfNess.Realization
