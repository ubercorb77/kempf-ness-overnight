import KempfNess.BrockettCritical
import Mathlib.Tactic

/-! Native critical-residual derivative and its exact skew-generator kernel. -/

namespace KempfNess.Brockett
open Matrix NormedSpace
open scoped Matrix.Norms.Operator

noncomputable def stationaryResidual {n : ℕ} (u v : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Eᵀ * Matrix.diagonal u * E) * Matrix.diagonal v -
    Matrix.diagonal v * (Eᵀ * Matrix.diagonal u * E)

theorem isCritical_zero_iff_residual_zero {n : ℕ}
    (u v : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    IsCritical u v 0 E ↔ stationaryResidual u v E = 0 := by
  simpa only [stationaryResidual, zero_smul, zero_div, neg_zero] using
    isCritical_iff_commutator u v (0 : Matrix (Fin n) (Fin n) ℂ) E 0 hE

theorem diagonal_conjugate_hasDerivAt {n : ℕ} (u : Fin n → ℂ)
    (c : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hc : ∀ i j, HasDerivAt (fun z => c z i j) (D i j) t) (i j : Fin n) :
    HasDerivAt (fun z => ((c z)ᵀ * Matrix.diagonal u * c z) i j)
      ((Dᵀ * Matrix.diagonal u * c t + (c t)ᵀ * Matrix.diagonal u * D) i j) t := by
  have hp : ∀ i j, HasDerivAt (fun z => ((c z)ᵀ * Matrix.diagonal u) i j)
      ((Dᵀ * Matrix.diagonal u) i j) t := by
    intro i j
    simpa only [Matrix.mul_zero, add_zero] using complex_matrix_mul_hasDerivAt
      (fun z => (c z)ᵀ) (fun _ : ℂ => Matrix.diagonal u) Dᵀ 0 t
      (fun i j => hc j i) (fun i j => hasDerivAt_const _ _) i j
  exact complex_matrix_mul_hasDerivAt (fun z => (c z)ᵀ * Matrix.diagonal u) c
    (Dᵀ * Matrix.diagonal u) D t hp hc i j

theorem stationaryResidual_hasDerivAt {n : ℕ} (u v : Fin n → ℂ)
    (c : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hc : ∀ i j, HasDerivAt (fun z => c z i j) (D i j) t) (i j : Fin n) :
    HasDerivAt (fun z => stationaryResidual u v (c z) i j)
      (((Dᵀ * Matrix.diagonal u * c t + (c t)ᵀ * Matrix.diagonal u * D) *
          Matrix.diagonal v - Matrix.diagonal v *
        (Dᵀ * Matrix.diagonal u * c t + (c t)ᵀ * Matrix.diagonal u * D)) i j) t := by
  have hY := diagonal_conjugate_hasDerivAt u c D t hc
  have hL := complex_matrix_mul_hasDerivAt
    (fun z => (c z)ᵀ * Matrix.diagonal u * c z) (fun _ : ℂ => Matrix.diagonal v)
    (Dᵀ * Matrix.diagonal u * c t + (c t)ᵀ * Matrix.diagonal u * D) 0 t
    hY (fun i j => hasDerivAt_const _ _) i j
  have hR := complex_matrix_mul_hasDerivAt
    (fun _ : ℂ => Matrix.diagonal v) (fun z => (c z)ᵀ * Matrix.diagonal u * c z)
    0 (Dᵀ * Matrix.diagonal u * c t + (c t)ᵀ * Matrix.diagonal u * D) t
    (fun i j => hasDerivAt_const _ _) hY i j
  simpa only [stationaryResidual, Matrix.sub_apply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add] using hL.sub hR

theorem skew_diagonal_conjugate_variation {n : ℕ}
    (u d : Fin n → ℂ) (E X : Matrix (Fin n) (Fin n) ℂ)
    (hd : Eᵀ * Matrix.diagonal u * E = Matrix.diagonal d) (hX : Xᵀ = -X) :
    (E * X)ᵀ * Matrix.diagonal u * E + Eᵀ * Matrix.diagonal u * (E * X) =
      Matrix.diagonal d * X - X * Matrix.diagonal d := by
  rw [Matrix.transpose_mul, hX, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
  have h1 : X * Eᵀ * Matrix.diagonal u * E = X * Matrix.diagonal d := by
    simp only [Matrix.mul_assoc] at hd ⊢
    rw [hd]
  have h2 : Eᵀ * Matrix.diagonal u * (E * X) = Matrix.diagonal d * X := by
    rw [← Matrix.mul_assoc, hd]
  rw [h1,h2]
  abel

noncomputable def criticalLinearization {n : ℕ} (d v : Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.diagonal d * X - X * Matrix.diagonal d) * Matrix.diagonal v -
    Matrix.diagonal v * (Matrix.diagonal d * X - X * Matrix.diagonal d)

theorem criticalLinearization_entry {n : ℕ} (d v : Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    criticalLinearization d v X i j = (d i - d j) * (v j - v i) * X i j := by
  simp only [criticalLinearization, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  ring

theorem criticalLinearization_hasDerivAt {n : ℕ}
    (u v d : Fin n → ℂ) (E X : Matrix (Fin n) (Fin n) ℂ)
    (hd : Eᵀ * Matrix.diagonal u * E = Matrix.diagonal d) (hX : Xᵀ = -X)
    (i j : Fin n) :
    HasDerivAt (fun z : ℂ => stationaryResidual u v (E * exp ℂ (z • X)) i j)
      (criticalLinearization d v X i j) 0 := by
  have h := stationaryResidual_hasDerivAt u v (fun z => E * exp ℂ (z • X))
    (E * X) 0 (right_exp_curve_hasDerivAt_entry E X) i j
  simpa only [zero_smul, exp_zero, Matrix.mul_one,
    skew_diagonal_conjugate_variation u d E X hd hX, criticalLinearization] using h

theorem criticalLinearization_injective_on_skew {n : ℕ}
    (d v : Fin n → ℂ) (hd : Function.Injective d) (hv : Function.Injective v)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = -X)
    (hz : criticalLinearization d v X = 0) : X = 0 := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hs := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hX
    change X i i = -X i i at hs
    change X i i = 0
    linear_combination (1 / 2 : ℂ) * hs
  · have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hz
    change criticalLinearization d v X i j = 0 at he
    rw [criticalLinearization_entry] at he
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr (hd.ne hij)) (sub_ne_zero.mpr (hv.ne (Ne.symm hij))))

end KempfNess.Brockett

