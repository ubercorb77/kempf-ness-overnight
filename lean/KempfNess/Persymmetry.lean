import KempfNess.DualBalance
import KempfNess.SymmetricExistence

/-!
# Unitary covariance and the persymmetric fixed-point identity

Reference notes Remark 8.10, including real orthogonal involutions.
-/

namespace KempfNess.Realization

open Matrix
open scoped ComplexOrder

theorem positive_unitary_conjugate {n : ℕ} (P u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef)
    (hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹) :
    (↑(u * P * u⁻¹) : Matrix (Fin n) (Fin n) ℂ).PosDef := by
  have hi : Function.Injective (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ).mulVec := by
    intro x y h
    have he := congrArg (fun z => (u : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] using he
  have hh : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u := by
    rw [← hu, Matrix.conjTranspose_conjTranspose]
  have hp := hP.conjTranspose_mul_mul_same (B := (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)) hi
  simpa only [hh, Units.val_mul] using hp

theorem positiveBalancingGauge_unitary_gauge {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹) :
    positiveBalancingGauge (gauge u v) (minimal_gauge v hv u) =
      u * positiveBalancingGauge v hv * u⁻¹ := by
  have hp := positiveBalancingGauge_spec v hv
  have hq := positiveBalancingGauge_spec (gauge u v) (minimal_gauge v hv u)
  apply positive_balanced_gauges_unique (gauge u v) (minimal_gauge v hv u)
    _ _ hq.1 (positive_unitary_conjugate _ u hp.1 hu) hq.2.1
  have he : gauge (u * positiveBalancingGauge v hv * u⁻¹) (gauge u v) =
      gauge u (gauge (positiveBalancingGauge v hv) v) := by
    simp only [← gauge_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [he]
  exact momentZero_gauge_unitary _ hp.2.1 u hu

theorem positiveBalancingGauge_persymmetry {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.Minimal)
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹) (hi : u⁻¹ = u)
    (hf : v.dual = gauge u v) :
    u * positiveBalancingGauge v hv * u = (positiveBalancingGauge v hv)⁻¹ := by
  have hc := positiveBalancingGauge_unitary_gauge v hv u hu
  simp only [← hf, hi] at hc
  exact hc.symm.trans (positiveBalancingGauge_dual v hv)

theorem duality_fixed_by_involution_iff {n m : ℕ}
    (v : KempfNess.Realization n m m) (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹) (hi : u⁻¹ = u) :
    v.dual = gauge u v ↔ v.A = conjugate u v.Aᴴ ∧
      v.C = v.Bᴴ * (u : Matrix (Fin n) (Fin n) ℂ) := by
  have huu : u * u = 1 := by simpa only [hi] using inv_mul_cancel u
  constructor
  · intro hf
    have ha := congrArg KempfNess.Realization.A hf
    have hc := congrArg KempfNess.Realization.C hf
    change v.Aᴴ = conjugate u v.A at ha
    change v.Bᴴ = v.C * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) at hc
    constructor
    · have he := congrArg (conjugate u) ha
      rw [GramNormal.conjugate_comp, huu] at he
      simpa only [conjugate, Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one] using he.symm
    · have he := congrArg (fun M => M * (u : Matrix (Fin n) (Fin n) ℂ)) hc
      simpa only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] using he.symm
  · rintro ⟨ha, hc⟩
    change (⟨v.Aᴴ, v.Cᴴ, v.Bᴴ⟩ : KempfNess.Realization n m m) =
      ⟨conjugate u v.A, (u : Matrix (Fin n) (Fin n) ℂ) * v.B,
        v.C * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)⟩
    rw [KempfNess.Realization.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · have he := congrArg (conjugate u) ha
      rw [GramNormal.conjugate_comp, huu] at he
      simpa only [conjugate, Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one] using he.symm
    · rw [hc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hu, hi]
    · rw [hc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

noncomputable def realInvolutionUnit {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * R = 1) : (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := R.map Complex.ofRealHom
  inv := R.map Complex.ofRealHom
  val_inv := by
    have he := congrArg Complex.ofRealHom.mapMatrix hR
    simpa only [map_mul, map_one, RingHom.mapMatrix_apply] using he
  inv_val := by
    have he := congrArg Complex.ofRealHom.mapMatrix hR
    simpa only [map_mul, map_one, RingHom.mapMatrix_apply] using he

theorem realInvolutionUnit_inverse {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * R = 1) : (realInvolutionUnit R hR)⁻¹ = realInvolutionUnit R hR := by
  apply Units.ext
  rfl

theorem realInvolutionUnit_unitary {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * R = 1) (ho : Rᵀ * R = 1) :
    (realInvolutionUnit R hR : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(realInvolutionUnit R hR)⁻¹ := by
  have hs : Rᵀ = R := by
    have he := congrArg (fun M => M * R) ho
    simpa only [Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.one_mul] using he
  change (R.map Complex.ofRealHom)ᴴ = R.map Complex.ofRealHom
  ext i j
  change star (R j i : ℂ) = (R i j : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hs)

theorem real_persymmetry_balancing_inverse {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.Minimal)
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : R * R = 1) (ho : Rᵀ * R = 1)
    (hA : v.A = R.map Complex.ofRealHom * v.Aᴴ * R.map Complex.ofRealHom)
    (hC : v.C = v.Bᴴ * R.map Complex.ofRealHom) :
    R.map Complex.ofRealHom * (positiveBalancingGauge v hv : Matrix (Fin n) (Fin n) ℂ) *
      R.map Complex.ofRealHom = (↑(positiveBalancingGauge v hv)⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  let u := realInvolutionUnit R hR
  have hu := realInvolutionUnit_unitary R hR ho
  have hi := realInvolutionUnit_inverse R hR
  have hf : v.dual = gauge u v := (duality_fixed_by_involution_iff v u hu hi).mpr ⟨hA, hC⟩
  have he := congrArg Units.val (positiveBalancingGauge_persymmetry v hv u hu hi hf)
  exact he

end KempfNess.Realization
