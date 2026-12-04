import KempfNess.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Derivatives of matrix inversion

The inverse derivative is proved from the adjugate formula and the local
inverse identity. Invertibility at the point suffices; differentiability of
the inverse path is a conclusion, not an additional hypothesis.
-/

namespace KempfNess

open Matrix
open scoped Topology Matrix.Norms.Elementwise

theorem matrix_det_differentiableAt {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s => M s i j) t) :
    DifferentiableAt ℝ (fun s => (M s).det) t := by
  simp only [Matrix.det_apply']
  fun_prop

theorem matrix_adjugate_differentiableAt_entry {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s => M s i j) t) (i j : Fin n) :
    DifferentiableAt ℝ (fun s => (M s).adjugate i j) t := by
  simp only [Matrix.adjugate_apply]
  apply matrix_det_differentiableAt
  intro a b
  by_cases ha : a = j
  · subst a
    simp
  · simpa [Matrix.updateRow_apply, ha] using hM a b

theorem matrix_inv_differentiableAt_entry {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s => M s i j) t)
    (hdet : (M t).det ≠ 0) (i j : Fin n) :
    DifferentiableAt ℝ (fun s => (M s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((matrix_det_differentiableAt M t hM).inv hdet).mul
    (matrix_adjugate_differentiableAt_entry M t hM i j)

theorem hasDerivAt_matrix_inv_entry {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℂ) (M' : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t)
    (hdet : (M t).det ≠ 0) (i j : Fin n) :
    HasDerivAt (fun s => (M s)⁻¹ i j) ((-(M t)⁻¹ * M' * (M t)⁻¹) i j) t := by
  let D : Matrix (Fin n) (Fin n) ℂ := fun a b => deriv (fun s => (M s)⁻¹ a b) t
  have hD : ∀ a b, HasDerivAt (fun s => (M s)⁻¹ a b) (D a b) t :=
    fun a b => (matrix_inv_differentiableAt_entry M t
      (fun a b => (hM a b).differentiableAt) hdet a b).hasDerivAt
  have he : ∀ᶠ s in 𝓝 t, M s * (M s)⁻¹ = 1 := by
    filter_upwards [(matrix_det_differentiableAt M t
      (fun a b => (hM a b).differentiableAt)).continuousAt.eventually_ne hdet] with s hs
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)
  have hprod : M' * (M t)⁻¹ + M t * D = 0 := by
    ext a b
    have hp := hasDerivAt_matrix_mul M (fun s => (M s)⁻¹) M' D t hM hD a b
    have hz : HasDerivAt (fun s => (M s * (M s)⁻¹) a b) 0 t :=
      (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℂ) a b)).congr_of_eventuallyEq
        (he.mono (fun s hs => congrArg (fun X => X a b) hs))
    exact hp.unique hz
  have hi := Matrix.nonsing_inv_mul (M t) (isUnit_iff_ne_zero.mpr hdet)
  have hsolve : D = -(M t)⁻¹ * M' * (M t)⁻¹ := by
    have h := congrArg (fun X => (M t)⁻¹ * X) hprod
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_zero] at h
    have hd := eq_neg_of_add_eq_zero_right h
    simpa only [Matrix.neg_mul] using hd
  simpa only [hsolve] using hD i j

end KempfNess
