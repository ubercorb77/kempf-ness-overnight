import KempfNess.OrbitMatrix

/-!
# Normalization of an injective complex matrix

The positive square root is constructed from the positive Gram matrix.
Its inverse gives the source frame `P = T (Tᴴ T)^(-1/2)`, and `P Pᴴ`
is proved to be the orthogonal projection onto the actual range of `T`.
-/

namespace KempfNess

open Matrix
open scoped ComplexOrder

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

noncomputable def gramSqrtUnit (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) : (Matrix β β ℂ)ˣ :=
  (Matrix.PosDef.conjTranspose_mul_self T hT).posDef_sqrt.isUnit.unit

theorem gramSqrtUnit_val (T : Matrix α β ℂ) (hT : Function.Injective (fun x => T *ᵥ x)) :
    (gramSqrtUnit T hT : Matrix β β ℂ) =
      (Matrix.PosDef.conjTranspose_mul_self T hT).posSemidef.sqrt :=
  (Matrix.PosDef.conjTranspose_mul_self T hT).posDef_sqrt.isUnit.unit_spec

theorem gramSqrtUnit_posDef (T : Matrix α β ℂ) (hT : Function.Injective (fun x => T *ᵥ x)) :
    (gramSqrtUnit T hT : Matrix β β ℂ).PosDef := by
  rw [gramSqrtUnit_val]
  exact (Matrix.PosDef.conjTranspose_mul_self T hT).posDef_sqrt

theorem gramSqrtUnit_square (T : Matrix α β ℂ) (hT : Function.Injective (fun x => T *ᵥ x)) :
    (gramSqrtUnit T hT : Matrix β β ℂ) * (gramSqrtUnit T hT : Matrix β β ℂ) = Tᴴ * T := by
  rw [gramSqrtUnit_val]
  exact (Matrix.PosDef.conjTranspose_mul_self T hT).posSemidef.sqrt_mul_self

theorem gramSqrtUnit_inverse_hermitian (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    (↑(gramSqrtUnit T hT)⁻¹ : Matrix β β ℂ)ᴴ = ↑(gramSqrtUnit T hT)⁻¹ := by
  rw [Matrix.coe_units_inv, Matrix.conjTranspose_nonsing_inv,
    (gramSqrtUnit_posDef T hT).isHermitian.eq]

noncomputable def normalizedFrame (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) : Matrix α β ℂ :=
  T * (↑(gramSqrtUnit T hT)⁻¹ : Matrix β β ℂ)

theorem normalizedFrame_gram (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    (normalizedFrame T hT)ᴴ * normalizedFrame T hT = 1 := by
  rw [normalizedFrame, Matrix.conjTranspose_mul, gramSqrtUnit_inverse_hermitian]
  calc
    _ = (↑(gramSqrtUnit T hT)⁻¹ : Matrix β β ℂ) * (Tᴴ * T) *
        (↑(gramSqrtUnit T hT)⁻¹ : Matrix β β ℂ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [← gramSqrtUnit_square T hT]
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Units.mul_inv]

theorem normalizedFrame_mul_sqrt (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    normalizedFrame T hT * (gramSqrtUnit T hT : Matrix β β ℂ) = T := by
  rw [normalizedFrame, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem normalizedFrame_isometry (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (x y : β → ℂ) :
    star (normalizedFrame T hT *ᵥ x) ⬝ᵥ (normalizedFrame T hT *ᵥ y) = star x ⬝ᵥ y := by
  rw [vector_adjoint_pairing, Matrix.mulVec_mulVec, normalizedFrame_gram, Matrix.one_mulVec]

noncomputable def frameProjector (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) : Matrix α α ℂ :=
  normalizedFrame T hT * (normalizedFrame T hT)ᴴ

theorem frameProjector_hermitian (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    (frameProjector T hT)ᴴ = frameProjector T hT := by
  simp [frameProjector, Matrix.conjTranspose_mul]

theorem frameProjector_idempotent (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    frameProjector T hT * frameProjector T hT = frameProjector T hT := by
  unfold frameProjector
  calc
    _ = normalizedFrame T hT * ((normalizedFrame T hT)ᴴ * normalizedFrame T hT) *
        (normalizedFrame T hT)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [normalizedFrame_gram, Matrix.mul_one]

theorem frameProjector_mul_frame (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    frameProjector T hT * normalizedFrame T hT = normalizedFrame T hT := by
  rw [frameProjector, Matrix.mul_assoc, normalizedFrame_gram, Matrix.mul_one]

theorem frameProjector_mul_original (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) : frameProjector T hT * T = T := by
  calc
    _ = frameProjector T hT *
        (normalizedFrame T hT * (gramSqrtUnit T hT : Matrix β β ℂ)) := by
      rw [normalizedFrame_mul_sqrt]
    _ = _ := by rw [← Matrix.mul_assoc, frameProjector_mul_frame, normalizedFrame_mul_sqrt]

theorem frameProjector_range (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    Set.range (fun y => frameProjector T hT *ᵥ y) = Set.range (fun x => T *ᵥ x) := by
  apply Set.ext
  intro w
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(↑(gramSqrtUnit T hT)⁻¹ : Matrix β β ℂ) *ᵥ ((normalizedFrame T hT)ᴴ *ᵥ y), ?_⟩
    simp only [Matrix.mulVec_mulVec, frameProjector, normalizedFrame, Matrix.mul_assoc]
  · rintro ⟨x, rfl⟩
    refine ⟨T *ᵥ x, ?_⟩
    change frameProjector T hT *ᵥ (T *ᵥ x) = T *ᵥ x
    rw [Matrix.mulVec_mulVec, frameProjector_mul_original]

theorem frameProjector_selfAdjoint (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (v w : α → ℂ) :
    star (frameProjector T hT *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (frameProjector T hT *ᵥ w) := by
  rw [vector_adjoint_pairing, frameProjector_hermitian]

theorem adjoint_mul_frameProjector (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) : Tᴴ * frameProjector T hT = Tᴴ := by
  have h := congrArg Matrix.conjTranspose (frameProjector_mul_original T hT)
  simpa only [Matrix.conjTranspose_mul, frameProjector_hermitian] using h

theorem frameProjector_complement_adjoint_zero (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) :
    Tᴴ *ᵥ (w - frameProjector T hT *ᵥ w) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, adjoint_mul_frameProjector, sub_self]

theorem orthogonal_range_iff_adjoint_zero (T : Matrix α β ℂ) (w : α → ℂ) :
    (∀ x : β → ℂ, star (T *ᵥ x) ⬝ᵥ w = 0) ↔ Tᴴ *ᵥ w = 0 := by
  classical
  constructor
  · intro h
    funext i
    have hi := h (Pi.single i 1)
    rw [vector_adjoint_pairing] at hi
    simpa [dotProduct, Pi.single_apply] using hi
  · intro h x
    rw [vector_adjoint_pairing, h]
    simp [dotProduct]

theorem frameProjector_complement_orthogonal (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) (w : α → ℂ) :
    ∀ x : β → ℂ, star (T *ᵥ x) ⬝ᵥ (w - frameProjector T hT *ᵥ w) = 0 :=
  (orthogonal_range_iff_adjoint_zero T _).mpr
    (frameProjector_complement_adjoint_zero T hT w)

theorem gram_inverse_eq_sqrt_inverse_square (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    (Tᴴ * T)⁻¹ = (↑(gramSqrtUnit T hT)⁻¹ : Matrix β β ℂ) *
      (↑(gramSqrtUnit T hT)⁻¹ : Matrix β β ℂ) := by
  calc
    _ = ((↑(gramSqrtUnit T hT * gramSqrtUnit T hT) : Matrix β β ℂ))⁻¹ := by
      rw [Units.val_mul, gramSqrtUnit_square T hT]
    _ = _ := (Matrix.coe_units_inv _).symm

theorem frameProjector_eq_inverse (T : Matrix α β ℂ)
    (hT : Function.Injective (fun x => T *ᵥ x)) :
    frameProjector T hT = T * (Tᴴ * T)⁻¹ * Tᴴ := by
  rw [frameProjector, normalizedFrame, Matrix.conjTranspose_mul,
    gramSqrtUnit_inverse_hermitian, gram_inverse_eq_sqrt_inverse_square T hT]
  simp only [Matrix.mul_assoc]

end KempfNess
