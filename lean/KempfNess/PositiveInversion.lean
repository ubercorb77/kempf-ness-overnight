import KempfNess.ProfileManifold
import KempfNess.SmoothMatrixInverse
import Mathlib.Tactic

/-!
# Smooth inversion on the actual positive-definite manifold

Theorem 8.9. PositiveGram is reused as the positive cone; its parameter here is the gauge P, not an eigenvector Gram matrix.
-/

namespace KempfNess.PositiveCone

open Matrix Master Realization
open scoped ComplexOrder Topology Manifold Matrix.Norms.Elementwise

noncomputable def hermitianInverse {n : ℕ} (H : HermitianMatrix n) : HermitianMatrix n :=
  hermitianProjection n (H : Matrix (Fin n) (Fin n) ℂ)⁻¹

theorem hermitianInverse_coe {n : ℕ} (P : PositiveGram n) :
    (hermitianInverse P.val : Matrix (Fin n) (Fin n) ℂ) =
      (P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ :=
  hermitianProjection_coe _ P.property.inv.isHermitian.eq

noncomputable def inverse {n : ℕ} (P : PositiveGram n) : PositiveGram n :=
  ⟨hermitianInverse P.val, by rw [hermitianInverse_coe]; exact P.property.inv⟩

theorem inverse_coe {n : ℕ} (P : PositiveGram n) :
    ((inverse P).val : Matrix (Fin n) (Fin n) ℂ) =
      (P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ := hermitianInverse_coe P

theorem inverse_inverse {n : ℕ} (P : PositiveGram n) : inverse (inverse P) = P := by
  apply Subtype.ext
  apply Subtype.ext
  rw [inverse_coe, inverse_coe]
  exact Matrix.nonsing_inv_nonsing_inv (P.val : Matrix (Fin n) (Fin n) ℂ)
    ((Matrix.isUnit_iff_isUnit_det _).mp P.property.isUnit)

theorem hermitianInverse_contDiffAt {n : ℕ} (P : PositiveGram n) :
    ContDiffAt ℝ ⊤ (@hermitianInverse n) P.val := by
  have hm : ContDiffAt ℝ ⊤ (fun H : HermitianMatrix n =>
      (H : Matrix (Fin n) (Fin n) ℂ)⁻¹) P.val := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    apply real_contDiffAt_matrix_inv_entry
      (fun H : HermitianMatrix n => (H : Matrix (Fin n) (Fin n) ℂ))
    · intro a b
      have hs : ContDiff ℝ ⊤ (fun H : HermitianMatrix n =>
          (H : Matrix (Fin n) (Fin n) ℂ)) :=
        (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtypeL.contDiff
      exact contDiff_pi.mp (contDiff_pi.mp hs a) b
    · exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp P.property.isUnit)
  exact (hermitianProjection n).contDiff.contDiffAt.comp P.val hm

theorem inverse_contMDiff (n : ℕ) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤ (@inverse n) := by
  apply (KempfNess.contMDiff_intoOpen_iff (𝓘(ℝ, HermitianMatrix n)) (positiveGramOpenSet n) _).mpr
  intro P
  exact (hermitianInverse_contDiffAt P).contMDiffAt.comp P
    (contMDiff_subtype_val (U := positiveGramOpenSet n)).contMDiffAt

noncomputable def inverseHomeomorph (n : ℕ) : PositiveGram n ≃ₜ PositiveGram n where
  toFun := inverse
  invFun := inverse
  left_inv := inverse_inverse
  right_inv := inverse_inverse
  continuous_toFun := (inverse_contMDiff n).continuous
  continuous_invFun := (inverse_contMDiff n).continuous

end KempfNess.PositiveCone



namespace KempfNess.PositiveCone

open Matrix Master Realization
open scoped ComplexOrder Topology Manifold Matrix.Norms.Elementwise

noncomputable def inversionVelocity {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n) :
    HermitianMatrix n := hermitianProjection n
      (-(P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (X : Matrix (Fin n) (Fin n) ℂ) *
        (P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹)

theorem inversionVelocity_coe {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n) :
    (inversionVelocity P X : Matrix (Fin n) (Fin n) ℂ) =
      -(P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (X : Matrix (Fin n) (Fin n) ℂ) *
        (P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
  apply hermitianProjection_coe
  have hX : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = X := X.property
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    P.property.inv.isHermitian.eq, hX, Matrix.neg_mul, Matrix.mul_assoc]

theorem hermitianInverse_line_hasDerivAt {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n) :
    HasDerivAt (fun t : ℝ => hermitianInverse (P.val + t • X)) (inversionVelocity P X) 0 := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
    ((P.val + t • X : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ)
  have h0 : M 0 = (P.val : Matrix (Fin n) (Fin n) ℂ) := by simp [M]
  have hl (i j : Fin n) : HasDerivAt (fun t => M t i j)
      ((X : Matrix (Fin n) (Fin n) ℂ) i j) 0 := by
    simpa only [M, Submodule.coe_add, Submodule.coe_smul, Matrix.add_apply, Matrix.smul_apply,
      one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const ((X : Matrix (Fin n) (Fin n) ℂ) i j)).const_add
        ((P.val : Matrix (Fin n) (Fin n) ℂ) i j)
  have hd : HasDerivAt (fun t => (M t)⁻¹)
      (-(P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (X : Matrix (Fin n) (Fin n) ℂ) *
        (P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have hdet : (M 0).det ≠ 0 := by
      rw [h0]
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp P.property.isUnit)
    simpa only [h0] using hasDerivAt_matrix_inv_entry M (X : Matrix (Fin n) (Fin n) ℂ) 0 hl hdet i j
  exact (hermitianProjection n).hasFDerivAt.comp_hasDerivAt 0 hd

theorem hermitianInverse_fderiv_apply {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n) :
    fderiv ℝ (@hermitianInverse n) P.val X = inversionVelocity P X := by
  have hl : HasDerivAt (fun t : ℝ => P.val + t • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add P.val
  have hd := ((hermitianInverse_contDiffAt P).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp_hasDerivAt_of_eq 0 hl (by simp)).unique (hermitianInverse_line_hasDerivAt P X)

theorem inverse_mfderiv_apply {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n) :
    mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P X =
      inversionVelocity P X := by
  have hl := mfderiv_comp P
    ((contMDiff_subtype_val (I := 𝓘(ℝ, HermitianMatrix n)) (n := ⊤)
      (U := positiveGramOpenSet n)).mdifferentiableAt (by simp))
    ((inverse_contMDiff n).mdifferentiableAt (by simp))
  have hr := mfderiv_comp P
    ((hermitianInverse_contDiffAt P).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ, HermitianMatrix n)) (n := ⊤)
      (U := positiveGramOpenSet n)).mdifferentiableAt (by simp))
  have he := hl.symm.trans hr
  have hs : mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n))
      (Subtype.val : PositiveGram n → HermitianMatrix n) P =
      ContinuousLinearMap.id ℝ (HermitianMatrix n) :=
    openInclusion_mfderiv (positiveGramOpenSet n) P
  have ht : mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n))
      (Subtype.val : PositiveGram n → HermitianMatrix n) (inverse P) =
      ContinuousLinearMap.id ℝ (HermitianMatrix n) :=
    openInclusion_mfderiv (positiveGramOpenSet n) (inverse P)
  erw [ht, hs, mfderiv_eq_fderiv] at he
  have hx := congrArg (fun L : HermitianMatrix n →L[ℝ] HermitianMatrix n => L X) he
  exact hx.trans (hermitianInverse_fderiv_apply P X)

end KempfNess.PositiveCone
