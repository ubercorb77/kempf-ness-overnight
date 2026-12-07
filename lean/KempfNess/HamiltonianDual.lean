import KempfNess.HamiltonianForm
import KempfNess.BalancedDimension
import KempfNess.UnitaryTangent
import KempfNess.GramNormal

/-! Hermitian matrices identify bijectively with the real unitary Lie-algebra dual; the generators are actual unitary exponential velocities. -/

namespace KempfNess.Hamiltonian

open Matrix Realization
open scoped Topology Matrix.Norms.Elementwise

noncomputable def dualPairing {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    Module.Dual ℝ (SkewHermitianMatrix n) where
  toFun X := momentPairing X.val H
  map_add' X Y := by
    simp [momentPairing_apply, KempfNess.frobenius, star_add, add_mul,
      Finset.sum_add_distrib, add_div]
  map_smul' a X := by
    have he : (a • X).val = (a : ℂ) • X.val := by
      ext i j
      simp [Complex.real_smul]
    change momentPairing (a • X).val H = a * momentPairing X.val H
    rw [he, momentPairing_apply, momentPairing_apply, KempfNess.frobenius_smul_left]
    simp [Complex.mul_im, Complex.star_def, mul_div_assoc]

noncomputable def dualIdentification (n : ℕ) :
    HermitianMatrix n →ₗ[ℝ] Module.Dual ℝ (SkewHermitianMatrix n) where
  toFun H := dualPairing H.val
  map_add' H K := by
    apply LinearMap.ext
    intro X
    exact (momentPairing X.val).map_add H.val K.val
  map_smul' a H := by
    apply LinearMap.ext
    intro X
    exact (momentPairing X.val).map_smul a H.val

theorem dualIdentification_apply {n : ℕ} (H : HermitianMatrix n)
    (X : SkewHermitianMatrix n) :
    dualIdentification n H X = (KempfNess.frobenius X.val H.val).im / 2 := rfl

theorem dualIdentification_injective (n : ℕ) : Function.Injective (dualIdentification n) := by
  intro H K hHK
  let D := H - K
  have hz : dualIdentification n D = 0 := by
    change dualIdentification n (H - K) = 0
    rw [map_sub, hHK, sub_self]
  have he := congrArg (fun f : Module.Dual ℝ (SkewHermitianMatrix n) =>
    f (hermitianSkewEquiv n D)) hz
  change (KempfNess.frobenius (Complex.I • D.val) D.val).im / 2 = 0 at he
  rw [KempfNess.frobenius_smul_left] at he
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_I, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_mul,
    zero_add, neg_mul, one_mul] at he
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact (KempfNess.frobenius_self_re_eq_zero_iff D.val).mp (by linarith)

theorem dualIdentification_bijective (n : ℕ) : Function.Bijective (dualIdentification n) := by
  refine ⟨dualIdentification_injective n, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (HermitianMatrix n) =
      Module.finrank ℝ (Module.Dual ℝ (SkewHermitianMatrix n)) by
      rw [Subspace.dual_finrank_eq, hermitianMatrix_finrank, skewHermitianMatrix_finrank])).mp
  exact dualIdentification_injective n

noncomputable def dualIdentificationEquiv (n : ℕ) :
    HermitianMatrix n ≃ₗ[ℝ] Module.Dual ℝ (SkewHermitianMatrix n) :=
  LinearEquiv.ofBijective (dualIdentification n) (dualIdentification_bijective n)

theorem momentPairing_conjugate {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (X H : Matrix (Fin n) (Fin n) ℂ) :
    momentPairing X (conjugate g H) = momentPairing (conjugate g⁻¹ X) H := by
  have h : KempfNess.frobenius (conjugate g (conjugate g⁻¹ X)) (conjugate g H) =
      KempfNess.frobenius (conjugate g⁻¹ X) H := by
    simp only [conjugate, KempfNess.frobenius_unitary_right_inverse g hu,
      KempfNess.frobenius_unitary_left g hu]
  rw [GramNormal.conjugate_cancel_inverse] at h
  exact congrArg (fun z : ℂ => z.im / 2) h

theorem conjugate_skew {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) :
    (conjugate g X)ᴴ = -(conjugate g X) := by
  have hi : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g := by
    rw [← hu, Matrix.conjTranspose_conjTranspose]
  simp only [conjugate, Matrix.conjTranspose_mul, hu, hi, hX,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

theorem component_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    component X (gauge g v).coordinates = component (conjugate g⁻¹ X) v.coordinates := by
  change momentPairing X (gauge g v).moment = momentPairing (conjugate g⁻¹ X) v.moment
  rw [moment_gauge_unitary v g hu, momentPairing_conjugate g hu]

theorem fundamental_unitary_curve {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) :
    exponentialGauge X 0 = 1 ∧
      (∀ t : ℝ, (exponentialGauge X t : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        ↑((exponentialGauge X t)⁻¹)) ∧
      HasDerivAt (fun t : ℝ => (gauge (exponentialGauge X t) v).coordinates)
        (v.orbitTangent X).coordinates 0 := by
  exact ⟨exponentialGauge_zero X, exponentialGauge_unitary X hX,
    gauge_coordinates_hasDerivAt v (exponentialGauge X) (exponentialGauge_zero X) X
      (exponentialGauge_hasDerivAt_entry X)⟩

noncomputable def dualMoment {n m p : ℕ} (x : Ambient n m p) :
    Module.Dual ℝ (SkewHermitianMatrix n) := dualIdentification n (momentHermitian x)

theorem dualMoment_apply {n m p : ℕ} (x : Ambient n m p) (X : SkewHermitianMatrix n) :
    dualMoment x X = component X.val x := by
  rw [dualMoment, dualIdentification_apply, momentHermitian_coe]
  rfl

theorem dualMoment_component_contDiff {n m p : ℕ} (X : SkewHermitianMatrix n) :
    ContDiff ℝ ⊤ (fun x : Ambient n m p => dualMoment x X) := by
  simpa only [dualMoment_apply] using (component_contDiff (m := m) (p := p) X.val)

theorem dualMoment_hamiltonian {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (X : SkewHermitianMatrix n) :
    fderiv ℝ (fun x : Ambient n m p => dualMoment x X) v.coordinates w.coordinates =
      symplecticForm n m p (v.orbitTangent X.val).coordinates w.coordinates := by
  simp only [dualMoment_apply]
  exact component_fderiv v w X.val X.property

end KempfNess.Hamiltonian
