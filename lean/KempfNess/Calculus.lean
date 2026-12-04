import KempfNess.Energy
import KempfNess.Dynamics
import KempfNess.OrbitTopology
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FunProp

/-!
# Differentiation of realization energy and moment energy

All derivatives are real derivatives, with the Frobenius normalization in the
reference notes. The entrywise path formulas are connected below to the full
Fréchet derivative on the finite product of matrix spaces.
-/

namespace KempfNess

open Matrix
open scoped Matrix.Norms.Elementwise

theorem hasDerivAt_matrix_mul {n m p : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin m) ℂ) (N : ℝ → Matrix (Fin m) (Fin p) ℂ)
    (M' : Matrix (Fin n) (Fin m) ℂ) (N' : Matrix (Fin m) (Fin p) ℂ) (t : ℝ)
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t)
    (hN : ∀ i j, HasDerivAt (fun s => N s i j) (N' i j) t) (i : Fin n) (j : Fin p) :
    HasDerivAt (fun s => (M s * N s) i j) ((M' * N t + M t * N') i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hM i k).mul (hN k j)))

theorem hasDerivAt_frobenius {n m : ℕ}
    (M N : ℝ → Matrix (Fin n) (Fin m) ℂ)
    (M' N' : Matrix (Fin n) (Fin m) ℂ) (t : ℝ)
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t)
    (hN : ∀ i j, HasDerivAt (fun s => N s i j) (N' i j) t) :
    HasDerivAt (fun s => frobenius (M s) (N s))
      (frobenius M' (N t) + frobenius (M t) N') t := by
  simpa only [frobenius, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hM i j).star.mul (hN i j))))

theorem frobenius_re_comm {n m : ℕ} (M N : Matrix (Fin n) (Fin m) ℂ) :
    (frobenius M N).re = (frobenius N M).re := by
  have h := congrArg Complex.re (frobenius_star_comm M N)
  simpa using h

theorem frobenius_re_hermitian_right {n : ℕ} (H Z : Matrix (Fin n) (Fin n) ℂ)
    (hH : Hᴴ = H) : (frobenius H Zᴴ).re = (frobenius H Z).re := by
  have h := congrArg Complex.re (frobenius_conjTranspose H Z)
  simpa only [hH, Complex.star_def, Complex.conj_re] using h

theorem frobenius_smul_left {n m : ℕ} (a : ℂ) (M N : Matrix (Fin n) (Fin m) ℂ) :
    frobenius (a • M) N = star a * frobenius M N := by
  simp only [frobenius, Matrix.smul_apply, smul_eq_mul, StarMul.star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

namespace Realization

theorem frobenius_smul_left {n m p : ℕ} (a : ℂ) (v w : KempfNess.Realization n m p) :
    (v.smul a).frobenius w = star a * v.frobenius w := by
  simp only [frobenius, smul, KempfNess.frobenius_smul_left, mul_add]

theorem frobenius_star_comm {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    star (v.frobenius w) = w.frobenius v := by
  simp only [frobenius, star_add, KempfNess.frobenius_star_comm]

theorem energy_hasDerivAt {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (w : KempfNess.Realization n m p) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (w.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (w.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (w.C i j) t) :
    HasDerivAt (fun s => (v s).energy) (2 * (w.frobenius (v t)).re) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_frobenius _ _ _ _ t hA hA).add
      (hasDerivAt_frobenius _ _ _ _ t hB hB)).add
      (hasDerivAt_frobenius _ _ _ _ t hC hC))
  convert h using 1
  simp only [Complex.reCLM_apply, Complex.add_re, frobenius,
    KempfNess.frobenius_re_comm (v t).A w.A,
    KempfNess.frobenius_re_comm (v t).B w.B,
    KempfNess.frobenius_re_comm (v t).C w.C]
  ring

noncomputable def momentVariation {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    Matrix (Fin n) (Fin n) ℂ := v.orbitAdjoint w + (v.orbitAdjoint w)ᴴ

theorem momentVariation_formula {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.momentVariation w =
      (w.A * v.Aᴴ + v.A * w.Aᴴ) - (w.Aᴴ * v.A + v.Aᴴ * w.A) +
      (w.B * v.Bᴴ + v.B * w.Bᴴ) - (w.Cᴴ * v.C + v.Cᴴ * w.C) := by
  simp only [momentVariation, orbitAdjoint, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  abel

theorem momentVariation_pairing {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    (KempfNess.frobenius v.moment (v.momentVariation w)).re =
      2 * ((v.orbitTangent v.moment).frobenius w).re := by
  rw [momentVariation, frobenius_add_right, Complex.add_re,
    frobenius_re_hermitian_right _ _ (moment_hermitian v), orbitAdjoint_pairing]
  ring

theorem moment_hasDerivAt_entry {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (w : KempfNess.Realization n m p) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (w.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (w.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (w.C i j) t)
    (i j : Fin n) :
    HasDerivAt (fun s => (v s).moment i j) ((v t).momentVariation w i j) t := by
  have hAH : ∀ i j, HasDerivAt (fun s => (v s).Aᴴ i j) (w.Aᴴ i j) t :=
    fun i j => (hA j i).star
  have hBH : ∀ i j, HasDerivAt (fun s => (v s).Bᴴ i j) (w.Bᴴ i j) t :=
    fun i j => (hB j i).star
  have hCH : ∀ i j, HasDerivAt (fun s => (v s).Cᴴ i j) (w.Cᴴ i j) t :=
    fun i j => (hC j i).star
  simpa only [moment, momentVariation_formula, Matrix.add_apply, Matrix.sub_apply] using
    ((((hasDerivAt_matrix_mul _ _ _ _ t hA hAH i j).sub
      (hasDerivAt_matrix_mul _ _ _ _ t hAH hA i j)).add
      (hasDerivAt_matrix_mul _ _ _ _ t hB hBH i j)).sub
      (hasDerivAt_matrix_mul _ _ _ _ t hCH hC i j))

theorem momentEnergy_hasDerivAt {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (w : KempfNess.Realization n m p) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (w.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (w.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (w.C i j) t) :
    HasDerivAt (fun s => (v s).momentEnergy)
      (2 * (((v t).orbitTangent (v t).moment).frobenius w).re) t := by
  have hmu := moment_hasDerivAt_entry v w t hA hB hC
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_frobenius _ _ _ _ t hmu hmu)).div_const 2
  convert h using 1
  simp only [Complex.reCLM_apply, Complex.add_re]
  rw [frobenius_re_comm ((v t).momentVariation w) (v t).moment,
    momentVariation_pairing]
  ring

noncomputable def momentEnergyCoordinates {n m p : ℕ} (x : Ambient n m p) : ℝ :=
  ((coordinateEquiv n m p).symm x).momentEnergy

theorem momentEnergy_differentiable (n m p : ℕ) :
    Differentiable ℝ (@momentEnergyCoordinates n m p) := by
  change Differentiable ℝ (fun x : Ambient n m p =>
    (KempfNess.frobenius
      (x.1 * x.1ᴴ - x.1ᴴ * x.1 + x.2.1 * x.2.1ᴴ - x.2.2ᴴ * x.2.2)
      (x.1 * x.1ᴴ - x.1ᴴ * x.1 + x.2.1 * x.2.1ᴴ - x.2.2ᴴ * x.2.2)).re / 2)
  unfold KempfNess.frobenius
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.conjTranspose_apply]
  have hre : Differentiable ℝ Complex.re := Complex.reCLM.differentiable
  fun_prop

theorem momentEnergy_line_derivative {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    HasDerivAt (fun t : ℝ => momentEnergyCoordinates (v.coordinates + t • w.coordinates))
      (2 * ((v.orbitTangent v.moment).frobenius w).re) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have h := momentEnergy_hasDerivAt
    (fun t : ℝ => (coordinateEquiv n m p).symm (v.coordinates + t • w.coordinates)) w 0
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.A i j)).const_add (v.A i j))
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.B i j)).const_add (v.B i j))
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.C i j)).const_add (v.C i j))
  simpa only [zero_smul, add_zero, Equiv.symm_apply_apply] using h

theorem momentEnergy_fderiv_apply {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    fderiv ℝ momentEnergyCoordinates v.coordinates w.coordinates =
      2 * ((v.orbitTangent v.moment).frobenius w).re := by
  have hl : HasDerivAt (fun t : ℝ => v.coordinates + t • w.coordinates) w.coordinates 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w.coordinates).const_add v.coordinates
  have hd := (momentEnergy_differentiable n m p v.coordinates).hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h.unique (momentEnergy_line_derivative v w)

/-- The full real derivative is represented by minus twice the displayed field
in the actual Frobenius pairing. This is the negative-gradient identification,
not merely a scalar test or a formal variation formula. -/
theorem kirwanField_negative_gradient {n m p : ℕ} (v : KempfNess.Realization n m p) :
    DifferentiableAt ℝ momentEnergyCoordinates v.coordinates ∧
      ∀ w : KempfNess.Realization n m p,
        fderiv ℝ momentEnergyCoordinates v.coordinates w.coordinates =
          -((v.kirwanField.smul 2).frobenius w).re := by
  refine ⟨momentEnergy_differentiable n m p v.coordinates, fun w => ?_⟩
  rw [momentEnergy_fderiv_apply, frobenius_smul_left, kirwanField_eq_orbitTangent]
  have hn : v.orbitTangent (-v.moment) = (v.orbitTangent v.moment).smul (-1) := by
    unfold orbitTangent smul
    congr 1 <;> simp [Matrix.neg_mul, Matrix.mul_neg]
    noncomm_ring
  rw [hn, frobenius_smul_left]
  simp

/-- The anticommutator formula as printed in Theorem 5.4, for its displayed
field (before correcting that field's gradient normalization). -/
noncomputable def kirwanMomentField {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ) • (v.A * v.moment * v.Aᴴ) + (2 : ℂ) • (v.Aᴴ * v.moment * v.A) -
    ((v.A * v.Aᴴ + v.Aᴴ * v.A + v.B * v.Bᴴ + v.Cᴴ * v.C) * v.moment +
      v.moment * (v.A * v.Aᴴ + v.Aᴴ * v.A + v.B * v.Bᴴ + v.Cᴴ * v.C))

theorem momentVariation_kirwanField {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.momentVariation v.kirwanField = v.kirwanMomentField := by
  simp only [momentVariation_formula, kirwanField, kirwanMomentField,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    moment_hermitian, two_smul ℂ, Matrix.neg_mul, Matrix.mul_neg]
  rw [Matrix.mul_assoc v.moment v.B v.Bᴴ, ← Matrix.mul_assoc v.B v.Bᴴ v.moment,
    Matrix.mul_assoc v.moment v.Cᴴ v.C, ← Matrix.mul_assoc v.Cᴴ v.C v.moment]
  simp only [moment]
  noncomm_ring

theorem kirwan_moment_hasDerivAt_entry {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) ((v t).kirwanField.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) ((v t).kirwanField.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) ((v t).kirwanField.C i j) t)
    (i j : Fin n) :
    HasDerivAt (fun s => (v s).moment i j) ((v t).kirwanMomentField i j) t := by
  simpa only [momentVariation_kirwanField] using
    moment_hasDerivAt_entry v (v t).kirwanField t hA hB hC i j

end Realization
end KempfNess
