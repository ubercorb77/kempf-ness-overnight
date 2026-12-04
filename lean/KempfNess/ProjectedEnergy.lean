import KempfNess.NormalizedFrame

/-!
# Pythagorean energy and minimization modulo the orbit tangent image

These are properties of the actual finite-dimensional orthogonal projection.
Identification with a smooth transfer-function quotient metric is a separate
geometric obligation, and is not encoded in the definitions here.
-/

namespace KempfNess

open Matrix

noncomputable def vectorEnergy {α : Type*} [Fintype α] (x : α → ℂ) : ℝ :=
  (star x ⬝ᵥ x).re

theorem vectorEnergy_eq_sum {α : Type*} [Fintype α] (x : α → ℂ) :
    vectorEnergy x = ∑ i, Complex.normSq (x i) := by
  simp only [vectorEnergy, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem vectorEnergy_nonneg {α : Type*} [Fintype α] (x : α → ℂ) : 0 ≤ vectorEnergy x := by
  rw [vectorEnergy_eq_sum]
  exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem vectorEnergy_eq_zero_iff {α : Type*} [Fintype α] (x : α → ℂ) :
    vectorEnergy x = 0 ↔ x = 0 := by
  rw [vectorEnergy_eq_sum]
  constructor
  · intro h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (x i))).mp h
    funext i
    exact Complex.normSq_eq_zero.mp (hi i (Finset.mem_univ i))
  · rintro rfl
    simp

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem frameProjector_norm_pairing (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) :
    star (frameProjector T hT *ᵥ w) ⬝ᵥ (frameProjector T hT *ᵥ w) =
      star ((normalizedFrame T hT)ᴴ *ᵥ w) ⬝ᵥ ((normalizedFrame T hT)ᴴ *ᵥ w) := by
  simpa only [frameProjector, ← Matrix.mulVec_mulVec] using
    normalizedFrame_isometry T hT ((normalizedFrame T hT)ᴴ *ᵥ w) ((normalizedFrame T hT)ᴴ *ᵥ w)

theorem frameProjector_cross_pairing (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) :
    star (frameProjector T hT *ᵥ w) ⬝ᵥ w =
      star ((normalizedFrame T hT)ᴴ *ᵥ w) ⬝ᵥ ((normalizedFrame T hT)ᴴ *ᵥ w) := by
  rw [frameProjector, ← Matrix.mulVec_mulVec, vector_adjoint_pairing]

noncomputable def frameComplement (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) : α → ℂ :=
  w - frameProjector T hT *ᵥ w

theorem frameComplement_pairing (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) :
    star (frameComplement T hT w) ⬝ᵥ frameComplement T hT w = star w ⬝ᵥ w -
      star ((normalizedFrame T hT)ᴴ *ᵥ w) ⬝ᵥ ((normalizedFrame T hT)ᴴ *ᵥ w) := by
  have hc : star w ⬝ᵥ (frameProjector T hT *ᵥ w) =
      star ((normalizedFrame T hT)ᴴ *ᵥ w) ⬝ᵥ ((normalizedFrame T hT)ᴴ *ᵥ w) := by
    rw [← frameProjector_selfAdjoint, frameProjector_cross_pairing]
  simp only [frameComplement, star_sub, sub_dotProduct, dotProduct_sub,
    hc, frameProjector_cross_pairing, frameProjector_norm_pairing]
  ring

theorem frameComplement_energy (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) :
    vectorEnergy (frameComplement T hT w) =
      vectorEnergy w - vectorEnergy ((normalizedFrame T hT)ᴴ *ᵥ w) := by
  exact congrArg Complex.re (frameComplement_pairing T hT w)

theorem frameComplement_shift (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) (x : β → ℂ) :
    frameComplement T hT (w + T *ᵥ x) = frameComplement T hT w := by
  simp only [frameComplement, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    frameProjector_mul_original]
  abel

theorem frameComplement_minimizes (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) (x : β → ℂ) :
    vectorEnergy (frameComplement T hT w) ≤ vectorEnergy (w + T *ᵥ x) := by
  have he := frameComplement_energy T hT (w + T *ᵥ x)
  rw [frameComplement_shift] at he
  have hn := vectorEnergy_nonneg ((normalizedFrame T hT)ᴴ *ᵥ (w + T *ᵥ x))
  linarith

theorem frameComplement_fixes_adjoint_kernel (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) (hw : Tᴴ *ᵥ w = 0) :
    frameComplement T hT w = w := by
  simp only [frameComplement, frameProjector_eq_inverse, ← Matrix.mulVec_mulVec,
    hw, Matrix.mulVec_zero, sub_zero]

theorem normalizedFrame_adjoint_norm_inverse (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) :
    star ((normalizedFrame T hT)ᴴ *ᵥ w) ⬝ᵥ ((normalizedFrame T hT)ᴴ *ᵥ w) =
      star ((Tᴴ * T)⁻¹ *ᵥ (Tᴴ *ᵥ w)) ⬝ᵥ (Tᴴ *ᵥ w) := by
  rw [← frameProjector_cross_pairing, frameProjector_eq_inverse]
  simp only [← Matrix.mulVec_mulVec, vector_adjoint_pairing]

end KempfNess
