import KempfNess.RationalVariation
import Mathlib.Tactic

/-! Zero transfer variation forces zero variation in the normalized simple-spectrum slice. -/

namespace KempfNess.Realization

open Matrix

theorem diagonal_slice_orbitTangent_zero {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hl : Function.Injective l)
    (pivot : Fin n → Fin m) (hpivot : ∀ i, v.B i (pivot i) = 1)
    (X : Matrix (Fin n) (Fin n) ℂ)
    (hdiag : ∀ i j, i ≠ j → (v.orbitTangent X).A i j = 0)
    (hfixed : ∀ i, (v.orbitTangent X).B i (pivot i) = 0) : X = 0 := by
  have hoff : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    have h := hdiag i j hij
    change (X * v.A - v.A * X) i j = 0 at h
    rw [hA, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hprod : X i j * (l j - l i) = 0 := by linear_combination h
    have hne : l j - l i ≠ 0 := sub_ne_zero.mpr (fun he => hij (hl he).symm)
    exact (mul_eq_zero.mp hprod).resolve_right hne
  have hXD : X = Matrix.diagonal (fun i => X i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [hoff i j hij]
      simp [Matrix.diagonal, hij]
  have hd : ∀ i, X i i = 0 := by
    intro i
    have h := hfixed i
    change (X * v.B) i (pivot i) = 0 at h
    rw [hXD, Matrix.diagonal_mul, hpivot i, mul_one] at h
    exact h
  ext i j
  by_cases hij : i = j
  · subst j
    exact hd i
  · exact hoff i j hij

theorem diagonal_slice_transferVariation_zero {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hl : Function.Injective l)
    (pivot : Fin n → Fin m) (hpivot : ∀ i, v.B i (pivot i) = 1)
    (hdiag : ∀ i j, i ≠ j → w.A i j = 0)
    (hfixed : ∀ i, w.B i (pivot i) = 0)
    (hzero : v.rationalTransferVariation w = 0) : w.coordinates = 0 := by
  obtain ⟨X, hX, _⟩ := (rationalTransferVariation_zero_iff_existsUnique_tangent v w hv).mp hzero
  have hX0 : X = 0 := diagonal_slice_orbitTangent_zero v l hA hl pivot hpivot X
    (by simpa only [hX] using hdiag) (by simpa only [hX] using hfixed)
  rw [← hX, hX0]
  simp [orbitTangent, coordinates]

end KempfNess.Realization
