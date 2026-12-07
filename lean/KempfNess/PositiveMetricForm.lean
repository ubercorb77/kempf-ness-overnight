import KempfNess.PositiveInversion
import KempfNess.FrobeniusMetric

/-!
# The canonical trace metric on positive-definite matrices

Theorem 8.9. The form is positive and inversion preserves it through the actual derivative.
-/

namespace KempfNess.PositiveCone

open Matrix Master Realization
open scoped ComplexOrder Topology Manifold Matrix.Norms.Elementwise

noncomputable def hermitianEmbedding (n : ℕ) : HermitianMatrix n →L[ℝ] Ambient n 0 0 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => (X.val, 0, 0)
    map_add' := fun X Y => by simp
    map_smul' := fun a X => by simp }

noncomputable def hermitianPairing (n : ℕ) :
    HermitianMatrix n →L[ℝ] HermitianMatrix n →L[ℝ] ℝ :=
  (ambientRealPairing n 0 0).bilinearComp (hermitianEmbedding n) (hermitianEmbedding n)

theorem hermitianPairing_apply {n : ℕ} (X Y : HermitianMatrix n) :
    hermitianPairing n X Y = (KempfNess.frobenius X.val Y.val).re := by
  have h := ambientRealPairing_apply
    (⟨X.val, 0, 0⟩ : KempfNess.Realization n 0 0)
    (⟨Y.val, 0, 0⟩ : KempfNess.Realization n 0 0)
  simpa [hermitianPairing, hermitianEmbedding, Realization.frobenius,
    KempfNess.frobenius, coordinates] using h

theorem hermitianPairing_symm {n : ℕ} (X Y : HermitianMatrix n) :
    hermitianPairing n X Y = hermitianPairing n Y X :=
  ambientRealPairing_symm (hermitianEmbedding n X) (hermitianEmbedding n Y)

theorem hermitianPairing_pos {n : ℕ} (X : HermitianMatrix n) (hX : X ≠ 0) :
    0 < hermitianPairing n X X := by
  rw [hermitianPairing_apply]
  have hn := frobenius_self_re_nonneg X.val
  have hz : (KempfNess.frobenius X.val X.val).re ≠ 0 := by
    intro h
    apply hX
    exact Subtype.ext ((frobenius_self_re_eq_zero_iff _).mp h)
  exact lt_of_le_of_ne hn (Ne.symm hz)

noncomputable def hermitianSandwich {n : ℕ} (Q : HermitianMatrix n) :
    HermitianMatrix n →L[ℝ] HermitianMatrix n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => hermitianProjection n (Q.val * X.val * Q.val)
    map_add' := fun X Y => by
      simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul, map_add]
    map_smul' := fun a X => by
      simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul,
        RingHom.id_apply] }

theorem hermitianSandwich_coe {n : ℕ} (Q X : HermitianMatrix n) :
    (hermitianSandwich Q X).val = Q.val * X.val * Q.val := by
  apply hermitianProjection_coe
  have hQ : Q.valᴴ = Q.val := Q.property
  have hX : X.valᴴ = X.val := X.property
  simp only [Matrix.conjTranspose_mul, hQ, hX, Matrix.mul_assoc]

theorem hermitianPairing_sandwich {n : ℕ} (Q X Y : HermitianMatrix n) :
    hermitianPairing n (hermitianSandwich Q X) Y =
      hermitianPairing n X (hermitianSandwich Q Y) := by
  rw [hermitianPairing_apply, hermitianPairing_apply, hermitianSandwich_coe,
    hermitianSandwich_coe, frobenius_mul_right, frobenius_mul_left]
  have hQ : Q.valᴴ = Q.val := Q.property
  simp only [hQ, Matrix.mul_assoc]

theorem hermitianSandwich_inverse {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n) :
    hermitianSandwich P.val (hermitianSandwich (inverse P).val X) = X := by
  apply Subtype.ext
  rw [hermitianSandwich_coe, hermitianSandwich_coe, inverse_coe]
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp P.property.isUnit
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

noncomputable def hermitianSandwichEquiv {n : ℕ} (P : PositiveGram n) :
    HermitianMatrix n ≃L[ℝ] HermitianMatrix n :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := (hermitianSandwich P.val).toLinearMap
    invFun := hermitianSandwich (inverse P).val
    left_inv := fun X => by
      simpa only [inverse_inverse] using hermitianSandwich_inverse (inverse P) X
    right_inv := hermitianSandwich_inverse P }

noncomputable def affineMetricForm {n : ℕ} (P : PositiveGram n) :
    TangentSpace (𝓘(ℝ, HermitianMatrix n)) P →L[ℝ]
      TangentSpace (𝓘(ℝ, HermitianMatrix n)) P →L[ℝ] ℝ :=
  show HermitianMatrix n →L[ℝ] HermitianMatrix n →L[ℝ] ℝ from
    (hermitianPairing n).bilinearComp (hermitianSandwich (inverse P).val)
      (ContinuousLinearMap.id ℝ (HermitianMatrix n))

theorem affineMetricForm_apply {n : ℕ} (P : PositiveGram n) (X Y : HermitianMatrix n) :
    affineMetricForm P X Y =
      hermitianPairing n (hermitianSandwich (inverse P).val X) Y := rfl

theorem affineMetricForm_trace {n : ℕ} (P : PositiveGram n) (X Y : HermitianMatrix n) :
    affineMetricForm P X Y =
      (Matrix.trace ((P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ * X.val *
        (P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ * Y.val)).re := by
  rw [affineMetricForm_apply, hermitianPairing_apply, frobenius_eq_trace]
  have hX : (hermitianSandwich (inverse P).val X).valᴴ =
      (hermitianSandwich (inverse P).val X).val :=
    (hermitianSandwich (inverse P).val X).property
  rw [hX, hermitianSandwich_coe, inverse_coe]

theorem affineMetricForm_symm {n : ℕ} (P : PositiveGram n) (X Y : HermitianMatrix n) :
    affineMetricForm P X Y = affineMetricForm P Y X := by
  rw [affineMetricForm_apply, affineMetricForm_apply, hermitianPairing_sandwich,
    hermitianPairing_symm]

noncomputable def squareRoot {n : ℕ} (P : PositiveGram n) : PositiveGram n :=
  ⟨⟨P.property.posSemidef.sqrt, P.property.posDef_sqrt.isHermitian⟩, P.property.posDef_sqrt⟩

theorem squareRoot_mul_self {n : ℕ} (P : PositiveGram n) :
    (squareRoot P).val.val * (squareRoot P).val.val = P.val.val :=
  P.property.posSemidef.sqrt_mul_self

theorem affineMetricForm_whitening {n : ℕ} (P : PositiveGram n) (X Y : HermitianMatrix n) :
    affineMetricForm P X Y = hermitianPairing n
      (hermitianSandwich (squareRoot (inverse P)).val X)
      (hermitianSandwich (squareRoot (inverse P)).val Y) := by
  rw [affineMetricForm_apply, hermitianPairing_apply, hermitianPairing_apply,
    hermitianSandwich_coe, hermitianSandwich_coe, hermitianSandwich_coe]
  let Q := (squareRoot (inverse P)).val
  have hQ : Q.valᴴ = Q.val := Q.property
  have hQQ : Q.val * Q.val = (inverse P).val.val := squareRoot_mul_self (inverse P)
  change (KempfNess.frobenius ((inverse P).val.val * X.val * (inverse P).val.val) Y.val).re =
    (KempfNess.frobenius (Q.val * X.val * Q.val) (Q.val * Y.val * Q.val)).re
  rw [← hQQ, frobenius_mul_right ((Q.val * Q.val) * X.val),
    frobenius_mul_left (Q.val * Q.val), frobenius_mul_right (Q.val * X.val),
    frobenius_mul_left Q.val]
  simp only [Matrix.conjTranspose_mul, hQ, Matrix.mul_assoc]

theorem affineMetricForm_pos {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n)
    (hX : X ≠ 0) : 0 < affineMetricForm P X X := by
  rw [affineMetricForm_whitening]
  apply hermitianPairing_pos
  intro h
  apply hX
  exact (hermitianSandwichEquiv (squareRoot (inverse P))).injective (h.trans (map_zero _).symm)

theorem inversionVelocity_eq {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n) :
    inversionVelocity P X = -hermitianSandwich (inverse P).val X := by
  apply Subtype.ext
  simp only [inversionVelocity_coe, Submodule.coe_neg, hermitianSandwich_coe,
    inverse_coe, Matrix.neg_mul]

theorem affineMetricForm_inverse {n : ℕ} (P : PositiveGram n) (X Y : HermitianMatrix n) :
    affineMetricForm (inverse P) (inversionVelocity P X) (inversionVelocity P Y) =
      affineMetricForm P X Y := by
  rw [inversionVelocity_eq, inversionVelocity_eq, affineMetricForm_apply,
    inverse_inverse]
  simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  rw [hermitianSandwich_inverse, affineMetricForm_apply, hermitianPairing_sandwich]

end KempfNess.PositiveCone
