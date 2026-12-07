import KempfNess.FrobeniusMetric
import KempfNess.SymmetricExistence
import KempfNess.MomentRegularity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The flat Frobenius symplectic form and the native Hamiltonian derivative of the source moment formula. -/

namespace KempfNess.Hamiltonian

open Matrix Realization
open scoped Topology Matrix.Norms.Elementwise

noncomputable def complexStructure (n m p : ℕ) : Ambient n m p →L[ℝ] Ambient n m p :=
  (Complex.I • ContinuousLinearMap.id ℂ (Ambient n m p)).restrictScalars ℝ

theorem complexStructure_apply {n m p : ℕ} (x : Ambient n m p) :
    complexStructure n m p x = Complex.I • x := rfl

noncomputable def symplecticForm (n m p : ℕ) :
    Ambient n m p →L[ℝ] Ambient n m p →L[ℝ] ℝ :=
  (ambientRealPairing n m p).bilinearComp (complexStructure n m p)
    (ContinuousLinearMap.id ℝ (Ambient n m p))

theorem symplecticForm_apply {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    symplecticForm n m p v.coordinates w.coordinates = (v.frobenius w).im := by
  change ambientRealPairing n m p (v.smul Complex.I).coordinates w.coordinates = _
  rw [ambientRealPairing_apply, Realization.frobenius_smul_left]
  simp [Complex.mul_re]

theorem symplecticForm_skew {n m p : ℕ} (x y : Ambient n m p) :
    symplecticForm n m p x y = -symplecticForm n m p y x := by
  let v := (coordinateEquiv n m p).symm x
  let w := (coordinateEquiv n m p).symm y
  change symplecticForm n m p v.coordinates w.coordinates =
    -symplecticForm n m p w.coordinates v.coordinates
  rw [symplecticForm_apply, symplecticForm_apply]
  have h := congrArg Complex.im (Realization.frobenius_star_comm v w)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

theorem symplecticForm_self {n m p : ℕ} (x : Ambient n m p) :
    symplecticForm n m p x x = 0 := by
  have h := symplecticForm_skew x x
  linarith

theorem symplecticForm_compatible {n m p : ℕ} (x y : Ambient n m p) :
    symplecticForm n m p x (Complex.I • y) = ambientRealPairing n m p x y := by
  rw [symplecticForm_skew]
  change -(ambientRealPairing n m p (Complex.I • (Complex.I • y)) x) = _
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
    ContinuousLinearMap.neg_apply, neg_neg]
  exact ambientRealPairing_symm y x

theorem symplecticForm_nondegenerate {n m p : ℕ} (x : Ambient n m p)
    (hx : ∀ y, symplecticForm n m p x y = 0) : x = 0 := by
  have h := hx (Complex.I • x)
  rw [symplecticForm_compatible] at h
  change inner ℝ (frobeniusCoordinatesEquiv n m p x)
    (frobeniusCoordinatesEquiv n m p x) = 0 at h
  exact (frobeniusCoordinatesEquiv n m p).injective
    ((inner_self_eq_zero.mp h).trans (map_zero _).symm)

theorem symplecticForm_unitary {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    symplecticForm n m p (gauge g v).coordinates (gauge g w).coordinates =
      symplecticForm n m p v.coordinates w.coordinates := by
  rw [symplecticForm_apply, symplecticForm_apply, frobenius_gauge_unitary v w g hu]

theorem symplecticForm_contDiff (n m p : ℕ) :
    ContDiff ℝ ⊤ (fun _ : Ambient n m p => symplecticForm n m p) := contDiff_const

/-- The affine exterior derivative of the coefficient two-form is zero. -/
theorem symplecticForm_closed {n m p : ℕ} (x u v w : Ambient n m p) :
    fderiv ℝ (fun _ : Ambient n m p => symplecticForm n m p v w) x u +
      fderiv ℝ (fun _ : Ambient n m p => symplecticForm n m p w u) x v +
      fderiv ℝ (fun _ : Ambient n m p => symplecticForm n m p u v) x w = 0 := by
  simp

/-- Identify a Hermitian matrix with a real functional on skew-Hermitian generators.
The factor 1/2 fixes the convention dH_X(w) = omega(T(X),w) for omega = Im Frobenius. -/
noncomputable def momentPairing {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun H := (KempfNess.frobenius X H).im / 2
    map_add' H K := by simp [add_div]
    map_smul' a H := by
      have he : KempfNess.frobenius X (a • H) = (a : ℂ) * KempfNess.frobenius X H := by
        simp only [KempfNess.frobenius, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      change (KempfNess.frobenius X (a • H)).im / 2 = a * ((KempfNess.frobenius X H).im / 2)
      rw [he]
      simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
      ring }

theorem momentPairing_apply {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℂ) :
    momentPairing X H = (KempfNess.frobenius X H).im / 2 := rfl

theorem momentPairing_variation {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) :
    momentPairing X (v.momentVariation w) =
      symplecticForm n m p (v.orbitTangent X).coordinates w.coordinates := by
  have h := congrArg Complex.im (KempfNess.frobenius_conjTranspose X (v.orbitAdjoint w))
  rw [hX, KempfNess.frobenius_neg_left] at h
  simp only [Complex.neg_im, Complex.star_def, Complex.conj_im] at h
  rw [momentPairing_apply, momentVariation, KempfNess.frobenius_add_right,
    Complex.add_im, symplecticForm_apply, orbitAdjoint_pairing]
  linarith

noncomputable def component {n m p : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Ambient n m p → ℝ := momentPairing X ∘ momentCoordinates

theorem component_contDiff {n m p : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ⊤ (@component n m p X) :=
  (momentPairing X).contDiff.comp (momentCoordinates_contDiff n m p)

theorem component_fderiv {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) :
    fderiv ℝ (component X) v.coordinates w.coordinates =
      symplecticForm n m p (v.orbitTangent X).coordinates w.coordinates := by
  rw [component, fderiv_comp v.coordinates (momentPairing X).differentiableAt
    ((momentCoordinates_contDiff n m p).differentiable (by simp) v.coordinates)]
  rw [ContinuousLinearMap.fderiv]
  change momentPairing X (fderiv ℝ momentCoordinates v.coordinates w.coordinates) = _
  rw [moment_fderiv_apply]
  exact momentPairing_variation v w X hX

end KempfNess.Hamiltonian
