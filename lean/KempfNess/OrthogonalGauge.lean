import KempfNess.TransposeFiber
import KempfNess.Symmetric

/-!
# Orthogonal uniqueness of symmetric balanced realizations

Real orthogonal matrices are embedded in the actual complex gauge group.
Uniqueness is proved for any two given symmetric balanced minimal realizations
with the same rational transfer, without presupposing their existence.
-/

namespace KempfNess

open Matrix

@[simp] theorem complexify_one {n : ℕ} :
    complexify (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexify, Matrix.one_apply, h]

noncomputable def realOrthogonalGauge {n : ℕ}
    (O : Matrix.orthogonalGroup (Fin n) ℝ) : (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := complexify O.val
  inv := complexify O.valᵀ
  val_inv := by
    rw [← complexify_mul, ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.property),
      complexify_one]
  inv_val := by
    rw [← complexify_mul, ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp O.property),
      complexify_one]

theorem realOrthogonalGauge_unitary {n : ℕ}
    (O : Matrix.orthogonalGroup (Fin n) ℝ) :
    (realOrthogonalGauge O : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(realOrthogonalGauge O)⁻¹ :=
  complexify_conjTranspose O.val

theorem realOrthogonalGauge_injective {n : ℕ} :
    Function.Injective (@realOrthogonalGauge n) := by
  intro O P h
  apply Subtype.ext
  apply complexify_injective
  exact congrArg (fun q : (Matrix (Fin n) (Fin n) ℂ)ˣ =>
    (q : Matrix (Fin n) (Fin n) ℂ)) h

theorem realOrthogonalGauge_of_unitary_transpose_inverse {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (ht : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = ↑g⁻¹) :
    ∃ O : Matrix.orthogonalGroup (Fin n) ℝ, realOrthogonalGauge O = g := by
  let R : Matrix (Fin n) (Fin n) ℝ := (g : Matrix (Fin n) (Fin n) ℂ).map Complex.re
  have hR : complexify R = (g : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    apply Complex.conj_eq_iff_re.mp
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j i) (hu.trans ht.symm)
  have horth : R ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
    apply complexify_injective
    rw [complexify_mul, ← complexify_transpose, hR, ht, Units.inv_mul, complexify_one]
  refine ⟨⟨R, horth⟩, ?_⟩
  exact Units.ext hR

namespace Realization

theorem symmetric_balanced_unique_orthogonal {n m : ℕ}
    (v w : KempfNess.Realization n m m) (hv : v.Minimal)
    (hmu : v.MomentZero) (hw : w.MomentZero)
    (hsv : v.transpose = v) (hsw : w.transpose = w)
    (hH : v.rationalTransfer = w.rationalTransfer) :
    ∃! O : Matrix.orthogonalGroup (Fin n) ℝ,
      gauge (realOrthogonalGauge O) v = w := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_gauge_of_rationalTransfer_eq v w hv hH
  have hu := balanced_gauge_unitary v hv.1 hmu g (by simpa only [hg] using hw)
  have hc : transposeContragredient g = g := by
    apply huniq
    rw [← hsv, ← transpose_gauge, hg, hsw]
  have ht : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = ↑g⁻¹ := by
    have h := congrArg (fun q : (Matrix (Fin n) (Fin n) ℂ)ˣ =>
      (↑q⁻¹ : Matrix (Fin n) (Fin n) ℂ)) hc
    exact h
  obtain ⟨O, hO⟩ := realOrthogonalGauge_of_unitary_transpose_inverse g hu ht
  refine ⟨O, ?_, ?_⟩
  · change gauge (realOrthogonalGauge O) v = w
    rw [hO]
    exact hg
  · intro P hP
    apply realOrthogonalGauge_injective
    rw [hO]
    exact huniq _ hP

end Realization
end KempfNess
