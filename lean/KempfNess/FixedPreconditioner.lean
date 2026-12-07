import KempfNess.LossGradients
import Mathlib.Tactic.FinCases

/-!
# A fixed positive preconditioner on one-state SISO realizations

The operator doubles the imaginary part of the state entry and fixes all
other real coordinates. It is independent of the loss and the base point,
positive and self-adjoint in the actual Frobenius pairing. It commutes with
gauge changes and preserves the orbit adjoint, hence horizontal directions.
-/

namespace KempfNess.FixedPreconditioner

open Matrix Realization
open scoped Matrix.Norms.Elementwise

noncomputable def scalar : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM +
    (2 * Complex.I) • (Complex.ofRealCLM.comp Complex.imCLM)

theorem scalar_apply (z : ℂ) : scalar z = (z.re : ℂ) + 2 * Complex.I * (z.im : ℂ) := rfl

theorem scalar_selfAdjoint (z w : ℂ) : (star (scalar z) * w).re = (star z * scalar w).re := by
  simp only [scalar_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem scalar_quadratic (z : ℂ) : (star (scalar z) * z).re = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp only [scalar_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num
  ring

noncomputable def stateOperator : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    scalar.comp ((ContinuousLinearMap.proj j : (Fin 1 → ℂ) →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj i : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] (Fin 1 → ℂ)))

noncomputable def operator : Ambient 1 1 1 →L[ℝ] Ambient 1 1 1 :=
  stateOperator.prodMap (ContinuousLinearMap.id ℝ _)

noncomputable def precondition (v : KempfNess.Realization 1 1 1) : KempfNess.Realization 1 1 1 :=
  (coordinateEquiv 1 1 1).symm (operator v.coordinates)

theorem precondition_A (v : KempfNess.Realization 1 1 1) (i j : Fin 1) :
    (precondition v).A i j = scalar (v.A i j) := rfl

theorem precondition_B (v : KempfNess.Realization 1 1 1) : (precondition v).B = v.B := rfl

theorem precondition_C (v : KempfNess.Realization 1 1 1) : (precondition v).C = v.C := rfl

theorem precondition_selfAdjoint (v w : KempfNess.Realization 1 1 1) :
    ((precondition v).frobenius w).re = (v.frobenius (precondition w)).re := by
  simp only [Realization.frobenius, KempfNess.frobenius, Fin.sum_univ_one,
    precondition_A, precondition_B, precondition_C, Complex.add_re, scalar_selfAdjoint]

theorem precondition_quadratic (v : KempfNess.Realization 1 1 1) :
    ((precondition v).frobenius v).re = v.energy + (v.A 0 0).im ^ 2 := by
  simp only [energy, Realization.frobenius, KempfNess.frobenius, Fin.sum_univ_one,
    precondition_A, precondition_B, precondition_C, Complex.add_re]
  rw [scalar_quadratic]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem operator_selfAdjoint (x y : Ambient 1 1 1) :
    ambientRealPairing 1 1 1 (operator x) y = ambientRealPairing 1 1 1 x (operator y) := by
  let v := (coordinateEquiv 1 1 1).symm x
  let w := (coordinateEquiv 1 1 1).symm y
  change ambientRealPairing 1 1 1 (precondition v).coordinates w.coordinates =
    ambientRealPairing 1 1 1 v.coordinates (precondition w).coordinates
  rw [ambientRealPairing_apply, ambientRealPairing_apply]
  exact precondition_selfAdjoint v w

theorem operator_positive (x : Ambient 1 1 1) (hx : x ≠ 0) :
    0 < ambientRealPairing 1 1 1 (operator x) x := by
  let v := (coordinateEquiv 1 1 1).symm x
  have he : 0 < v.energy := by
    rw [← ambientRealPairing_self v]
    exact ambientRealPairing_pos x hx
  change 0 < ambientRealPairing 1 1 1 (precondition v).coordinates v.coordinates
  rw [ambientRealPairing_apply, precondition_quadratic]
  exact add_pos_of_pos_of_nonneg he (sq_nonneg _)

theorem operator_bijective : Function.Bijective operator := by
  have hi : Function.Injective operator := by
    intro x y h
    by_contra hxy
    have hp := operator_positive (x - y) (sub_ne_zero.mpr hxy)
    have hz : operator (x - y) = 0 := by rw [map_sub, h, sub_self]
    rw [hz, map_zero, ContinuousLinearMap.zero_apply] at hp
    exact (lt_irrefl 0) hp
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := operator.toLinearMap)).mp hi⟩

theorem oneState_conjugate (g : (Matrix (Fin 1) (Fin 1) ℂ)ˣ)
    (M : Matrix (Fin 1) (Fin 1) ℂ) : conjugate g M = M := by
  have h := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℂ => X 0 0) (Units.mul_inv g)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h
  ext i j
  simp only [conjugate, Matrix.mul_apply, Fin.sum_univ_one, Fin.eq_zero]
  calc
    _ = ((↑g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (↑g⁻¹ : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * M 0 0 := by ring
    _ = M 0 0 := by rw [h, one_mul]

theorem precondition_gauge (g : (Matrix (Fin 1) (Fin 1) ℂ)ˣ)
    (v : KempfNess.Realization 1 1 1) : precondition (gauge g v) = gauge g (precondition v) := by
  apply (coordinateEquiv 1 1 1).injective
  ext i j <;> simp [coordinateEquiv, coordinates, Realization.gauge, oneState_conjugate,
    precondition_A, precondition_B, precondition_C]

theorem precondition_orbitAdjoint (v w : KempfNess.Realization 1 1 1) :
    v.orbitAdjoint (precondition w) = v.orbitAdjoint w := by
  ext i j
  simp only [orbitAdjoint, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_one, precondition_A, precondition_B, precondition_C,
    Fin.eq_zero]
  ring

theorem precondition_horizontal (v w : KempfNess.Realization 1 1 1)
    (hw : v.orbitAdjoint w = 0) : v.orbitAdjoint (precondition w) = 0 := by
  rw [precondition_orbitAdjoint, hw]

end KempfNess.FixedPreconditioner
