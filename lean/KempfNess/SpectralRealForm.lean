import KempfNess.SpectralElliptic
import KempfNess.SkewComplexification

/-!
Remark 3.5: the actual real form Gamma eta in u(n), its coordinate equivalence, transported metric and restricted operator.
-/

namespace KempfNess.SpectralElliptic
open Matrix Realization GramNormal Module
open scoped ComplexOrder

noncomputable def conjugateEquiv {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := conjugate g
  invFun := conjugate g⁻¹
  left_inv := conjugate_inverse_cancel g
  right_inv := conjugate_cancel_inverse g
  map_add' X Y := by simp [conjugate, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by simp [conjugate]

theorem frame_congruence {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * conjugate g eta * (g : Matrix (Fin n) (Fin n) ℂ) = frameGram g * eta := by
  simp [conjugate, frameGram, Matrix.mul_assoc]

theorem inverse_congruence {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * X * (g : Matrix (Fin n) (Fin n) ℂ)) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) = X := by
  calc
    _ = ((g : Matrix (Fin n) (Fin n) ℂ) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))ᴴ *
        X * ((g : Matrix (Fin n) (Fin n) ℂ) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = X := by simp

theorem conjugate_skew_iff {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    (conjugate g eta)ᴴ = -conjugate g eta ↔
      (frameGram g * eta)ᴴ = -(frameGram g * eta) := by
  have hc := frame_congruence g eta
  constructor
  · intro h
    rw [← hc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · intro h
    have hs : ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * conjugate g eta * (g : Matrix (Fin n) (Fin n) ℂ))ᴴ =
        (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (conjugate g eta)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have he' := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ =>
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * X * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) h
    rw [← hc, hs] at he'
    simpa only [Matrix.mul_neg, Matrix.neg_mul, inverse_congruence] using he'

noncomputable def gramSkew {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  (skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).comap (conjugateEquiv g).toLinearMap

theorem mem_gramSkew_iff {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    eta ∈ gramSkew g ↔ (frameGram g * eta)ᴴ = -(frameGram g * eta) :=
  conjugate_skew_iff g eta

noncomputable def skewCoordinateEquiv {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    gramSkew g ≃ₗ[ℝ] KempfNess.SkewHermitianMatrix n where
  toFun eta := ⟨conjugate g eta, eta.property⟩
  invFun X := ⟨conjugate g⁻¹ X, by
    change (conjugate g (conjugate g⁻¹ X))ᴴ = -conjugate g (conjugate g⁻¹ X)
    rw [conjugate_cancel_inverse]
    exact X.property⟩
  left_inv eta := Subtype.ext (conjugate_inverse_cancel g eta)
  right_inv X := Subtype.ext (conjugate_cancel_inverse g X)
  map_add' eta zeta := Subtype.ext ((conjugateEquiv g).map_add eta zeta)
  map_smul' a eta := Subtype.ext ((conjugateEquiv g).map_smul a eta)

theorem gramSkew_finrank {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Module.finrank ℝ (gramSkew g) = n * n := by
  rw [(skewCoordinateEquiv g).finrank_eq, KempfNess.skewHermitianMatrix_finrank]

noncomputable def coordinateOperator {n m p : ℕ} (v : Realization n m p)
    (hv : v.MomentZero) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    gramSkew g →ₗ[ℝ] gramSkew g :=
  (skewCoordinateEquiv g).symm.toLinearMap.comp
    ((v.skewOrbitOperator hv).comp (skewCoordinateEquiv g).toLinearMap)

theorem coordinateOperator_apply {n m p : ℕ} (v : Realization n m p)
    (hv : v.MomentZero) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (eta : gramSkew g) :
    (coordinateOperator v hv g eta : Matrix (Fin n) (Fin n) ℂ) =
      conjugate g⁻¹ (v.orbitOperator (conjugate g eta)) := rfl

theorem coordinateOperator_det {n m p : ℕ} (v : Realization n m p)
    (hv : v.MomentZero) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    LinearMap.det (coordinateOperator v hv g) = LinearMap.det (v.skewOrbitOperator hv) :=
  LinearMap.det_conj _ (skewCoordinateEquiv g).symm

noncomputable def coordinateBasis {n : ℕ} {ι : Type*}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) : Basis ι ℝ (gramSkew g) :=
  b.map (skewCoordinateEquiv g).symm

theorem coordinateBasis_apply {n : ℕ} {ι : Type*}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (i : ι) :
    (coordinateBasis g b i : Matrix (Fin n) (Fin n) ℂ) = conjugate g⁻¹ (b i) := rfl

theorem coordinateOperator_matrix {n m p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Realization n m p) (hv : v.MomentZero)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    LinearMap.toMatrix (coordinateBasis g b) (coordinateBasis g b) (coordinateOperator v hv g) =
      LinearMap.toMatrix b b (v.skewOrbitOperator hv) := by
  ext i j
  simp [LinearMap.toMatrix_apply, coordinateBasis, coordinateOperator]

noncomputable def coordinateMetric {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (eta zeta : gramSkew g) : ℝ :=
  (KempfNess.frobenius (conjugate g eta) (conjugate g zeta)).re

theorem coordinateMetric_operator {n m p : ℕ} (v : Realization n m p)
    (hv : v.MomentZero) (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l)) (eta : gramSkew g) :
    coordinateMetric g eta (coordinateOperator v hv g eta) =
      (quadraticForm l ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B)
        (v.C * (g : Matrix (Fin n) (Fin n) ℂ)) (frameGram g) eta).re := by
  rw [coordinateMetric, coordinateOperator_apply, conjugate_cancel_inverse]
  exact spectral_operator_pairing v l g hA eta

end KempfNess.SpectralElliptic
