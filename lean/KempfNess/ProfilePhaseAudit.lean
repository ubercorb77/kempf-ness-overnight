import KempfNess.ProfileGauge
import KempfNess.MasterCounterexample
import KempfNess.ShearCounterexample

/-!
An energy-invariant normalized phase curve has a nonconstant master residual; no Jacobian-rank conclusion is inferred.
-/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder

namespace RankAudit

open Shear.Counterexample Master.Counterexample

noncomputable def phaseScalings (s : ℝ) : Fin 2 → ℂ := ![unitPhase s, 1]

theorem unitPhase_ne_zero (s : ℝ) : unitPhase s ≠ 0 := by
  intro h
  have hn := unitPhase_normSq s
  rw [h, Complex.normSq_zero] at hn
  norm_num at hn

theorem phaseScalings_ne_zero (s : ℝ) (i : Fin 2) : phaseScalings s i ≠ 0 := by
  fin_cases i
  · exact unitPhase_ne_zero s
  · norm_num [phaseScalings]

theorem phaseScalings_unit (s : ℝ) (i : Fin 2) : ‖phaseScalings s i‖ = 1 := by
  fin_cases i
  · exact unitPhase_norm s
  · simp [phaseScalings]

theorem phase_gram_fixed (s : ℝ) :
    (Matrix.diagonal (phaseScalings s))ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (phaseScalings s) = 1 := by
  rw [Matrix.mul_one, diagonal_conjTranspose_function, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    have hn : Complex.normSq (phaseScalings s i) = 1 := by
      rw [Complex.normSq_eq_norm_sq, phaseScalings_unit, one_pow]
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, hn, Complex.ofReal_one]
  · simp [Matrix.diagonal, hij]

theorem phase_system_minimal (s : ℝ) : (rescalePorts oppositeSystem (phaseScalings s)).Minimal :=
  rescalePorts_minimal oppositeSystem ![0, 1] rfl oppositeSystem_minimal _ (phaseScalings_ne_zero s)

theorem phase_system_transfer (s : ℝ) :
    (rescalePorts oppositeSystem (phaseScalings s)).rationalTransfer = oppositeSystem.rationalTransfer :=
  rescalePorts_rationalTransfer oppositeSystem ![0, 1] rfl _ (phaseScalings_ne_zero s)

theorem phase_energy_constant (s : ℝ) :
    profileEnergy oppositeSystem 1 (phaseScalings s) = profileEnergy oppositeSystem 1 (fun _ => 1) := by
  simpa only [phase_gram_fixed, one_mul] using
    profileEnergy_residual_gauge oppositeSystem ![0, 1] rfl 1 Matrix.PosDef.one
      (fun _ => 1) (phaseScalings s) (phaseScalings_ne_zero s)

theorem phase_torus_balance (s : ℝ) :
    torusBalance 1 (oppositeSystem.B * oppositeSystem.Bᴴ)
      (oppositeSystem.Cᴴ * oppositeSystem.C) (phaseScalings s) := by
  have hb : ∀ i, (oppositeSystem.B * oppositeSystem.Bᴴ) i i = (1 : ℂ) := by
    intro i
    fin_cases i
    · exact oppositeSystem_normalized_ports.1
    · exact oppositeSystem_normalized_ports.2.1
  have hc : ∀ i, (oppositeSystem.Cᴴ * oppositeSystem.C) i i = (1 : ℂ) := by
    intro i
    fin_cases i
    · exact oppositeSystem_normalized_ports.2.2.1
    · exact oppositeSystem_normalized_ports.2.2.2
  apply (identity_torus_balance_iff (fun _ => 1) (fun _ => by norm_num) _ _ hb hc
    _ (phaseScalings_ne_zero s)).mpr
  exact phaseScalings_unit s

theorem unitPhase_inv (s : ℝ) : (unitPhase s)⁻¹ = star (unitPhase s) := by
  apply mul_left_cancel₀ (unitPhase_ne_zero s)
  rw [mul_inv_cancel₀ (unitPhase_ne_zero s), mul_comm,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, unitPhase_normSq]
  rfl

theorem phase_master_entry (s : ℝ) :
    master (rescalePorts oppositeSystem (phaseScalings s)) 1 0 1 = 2 * star (unitPhase s) := by
  rw [master_one_diagonal (rescalePorts oppositeSystem (phaseScalings s)) ![0, 1] rfl]
  norm_num [rescalePorts, phaseScalings, oppositeSystem, OrderTwo.canonical,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_two, unitPhase_inv]
  ring

theorem unitPhase_hasDerivAt_zero : HasDerivAt unitPhase (2 * Complex.I) 0 := by
  have hs := (hasDerivAt_id (0 : ℝ)).pow 2
  have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hs
  have hr : HasDerivAt (fun s : ℝ => (1 - s ^ 2) / (1 + s ^ 2)) 0 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hs).div hd (by norm_num) using 1 <;> norm_num
  have hi : HasDerivAt (fun s : ℝ => 2 * s / (1 + s ^ 2)) 2 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul 2).div hd (by norm_num) using 1 <;> norm_num
  have he : unitPhase = fun s : ℝ =>
      (((1 - s ^ 2) / (1 + s ^ 2) : ℝ) : ℂ) +
        ((2 * s / (1 + s ^ 2) : ℝ) : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;>
      simp only [unitPhase, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, zero_add, add_zero, sub_zero]
  rw [he]
  simpa only [Complex.ofReal_zero, Complex.ofReal_ofNat, zero_add] using
    hr.ofReal_comp.add (hi.ofReal_comp.mul_const Complex.I)

theorem phase_master_hasDerivAt :
    HasDerivAt (fun s : ℝ => master (rescalePorts oppositeSystem (phaseScalings s)) 1 0 1)
      (-4 * Complex.I) 0 := by
  have he : (fun s : ℝ => master (rescalePorts oppositeSystem (phaseScalings s)) 1 0 1) =
      fun s => 2 * star (unitPhase s) := funext phase_master_entry
  rw [he]
  convert unitPhase_hasDerivAt_zero.star.const_mul 2 using 1
  simp
  ring

theorem phase_master_not_zero_derivative :
    ¬HasDerivAt (fun s : ℝ => master (rescalePorts oppositeSystem (phaseScalings s)) 1 0 1)
      0 0 := by
  intro h
  have he := congrArg Complex.im (phase_master_hasDerivAt.unique h)
  norm_num at he



end RankAudit

end KempfNess.Master
