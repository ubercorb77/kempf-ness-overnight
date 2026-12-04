import KempfNess.Energy
import KempfNess.Unitary

/-!
# Adjoint intertwiners between balanced realizations

The defect compares an arbitrary state map with the intertwining equations.
A Frobenius sum-of-squares identity will show that, at zero moment, the adjoint
also intertwines. This gives unitary uniqueness without assuming a polar
decomposition, a convexity theorem, or the desired uniqueness statement.
-/

namespace KempfNess

open Matrix

theorem frobenius_mul_self_left {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin m) ℂ) :
    frobenius (G * A) (G * A) = frobenius (Gᴴ * G) (A * Aᴴ) := by
  rw [frobenius_mul_left, ← Matrix.mul_assoc]
  calc
    frobenius A ((Gᴴ * G) * A) = frobenius ((Gᴴ * G) * A) A := by
      rw [frobenius_mul_left]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = _ := frobenius_mul_right _ _ _

theorem frobenius_mul_self_right {n p : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin p) (Fin n) ℂ) :
    frobenius (A * G) (A * G) = frobenius (G * Gᴴ) (Aᴴ * A) := by
  rw [frobenius_mul_right, Matrix.mul_assoc]
  calc
    frobenius A (A * (G * Gᴴ)) = frobenius (A * (G * Gᴴ)) A := by
      rw [frobenius_mul_right]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = _ := frobenius_mul_left _ _ _

theorem frobenius_intertwiner_cross {n : ℕ} (A D G : Matrix (Fin n) (Fin n) ℂ) :
    frobenius (Gᴴ * D) (A * Gᴴ) = frobenius (D * G) (G * A) := by
  rw [frobenius_mul_left, frobenius_mul_right]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem frobenius_intertwiner_cross' {n : ℕ} (A D G : Matrix (Fin n) (Fin n) ℂ) :
    frobenius (A * Gᴴ) (Gᴴ * D) = frobenius (G * A) (D * G) := by
  rw [frobenius_mul_right, frobenius_mul_left]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem frobenius_commutator_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    frobenius 1 (A * Aᴴ - Aᴴ * A) = 0 := by
  simp only [frobenius_eq_trace, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.trace_sub]
  rw [Matrix.trace_mul_comm A Aᴴ, sub_self]

namespace Realization

noncomputable def morphismDefect {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) : KempfNess.Realization n m p :=
  ⟨G * v.A - w.A * G, G * v.B - w.B, v.C - w.C * G⟩

def Intertwines {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  G * v.A = w.A * G ∧ G * v.B = w.B ∧ v.C = w.C * G

theorem morphismDefect_eq_zero_iff {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) :
    morphismDefect v w G = zeroSystem n m p ↔ Intertwines v w G := by
  simp only [morphismDefect, zeroSystem, KempfNess.Realization.mk.injEq,
    sub_eq_zero, Intertwines]

theorem moment_port_trace {n m p : ℕ} (v : KempfNess.Realization n m p) :
    KempfNess.frobenius 1 v.moment =
      KempfNess.frobenius v.B v.B - KempfNess.frobenius v.C v.C := by
  simp only [moment, KempfNess.frobenius_sub_right, KempfNess.frobenius_add_right]
  have hA := frobenius_commutator_one v.A
  rw [KempfNess.frobenius_sub_right] at hA
  simp only [KempfNess.frobenius_eq_trace, Matrix.conjTranspose_one,
    Matrix.one_mul] at hA ⊢
  rw [Matrix.trace_mul_comm v.B v.Bᴴ]
  linear_combination hA

theorem balanced_port_equipartition {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) : KempfNess.frobenius v.B v.B = KempfNess.frobenius v.C v.C := by
  have he := moment_port_trace v
  rw [show v.moment = 0 from hv] at he
  have hz : KempfNess.frobenius (1 : Matrix (Fin n) (Fin n) ℂ) 0 = 0 := by
    simp [KempfNess.frobenius]
  rw [hz] at he
  exact sub_eq_zero.mp he.symm

theorem morphismDefect_pairing_identity {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (G : Matrix (Fin n) (Fin n) ℂ) :
    (morphismDefect w v Gᴴ).frobenius (morphismDefect w v Gᴴ) -
      (morphismDefect v w G).frobenius (morphismDefect v w G) =
      KempfNess.frobenius (G * Gᴴ) w.moment -
        KempfNess.frobenius (Gᴴ * G) v.moment +
        (KempfNess.frobenius v.B v.B - KempfNess.frobenius v.C v.C) -
        (KempfNess.frobenius w.B w.B - KempfNess.frobenius w.C w.C) := by
  simp only [frobenius, morphismDefect, moment,
    KempfNess.frobenius_sub_left, KempfNess.frobenius_sub_right,
    KempfNess.frobenius_add_right]
  rw [frobenius_mul_self_left, frobenius_mul_self_right,
    frobenius_mul_self_left G v.A, frobenius_mul_self_right G w.A,
    frobenius_mul_self_left Gᴴ w.B, frobenius_mul_self_left G v.B,
    frobenius_mul_self_right Gᴴ v.C, frobenius_mul_self_right G w.C]
  rw [frobenius_intertwiner_cross, frobenius_intertwiner_cross']
  simp only [Matrix.conjTranspose_conjTranspose,
    frobenius_mul_left Gᴴ w.B v.B, frobenius_mul_left G v.B w.B,
    frobenius_mul_right w.C G v.C, frobenius_mul_right v.C Gᴴ w.C]
  ring

theorem adjoint_intertwines_of_balanced {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.MomentZero) (hw : w.MomentZero)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : Intertwines v w G) :
    Intertwines w v Gᴴ := by
  have hz := (morphismDefect_eq_zero_iff v w G).mpr hG
  have h := morphismDefect_pairing_identity v w G
  have h0 : (zeroSystem n m p).frobenius (zeroSystem n m p) = 0 := by
    simp [frobenius, zeroSystem, KempfNess.frobenius]
  have hMv : v.moment = 0 := hv
  have hMw : w.moment = 0 := hw
  rw [hz, h0, hMv, hMw, balanced_port_equipartition v hv,
    balanced_port_equipartition w hw] at h
  simp only [KempfNess.frobenius, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_self, add_zero, sub_zero] at h
  apply (morphismDefect_eq_zero_iff w v Gᴴ).mp
  apply (energy_eq_zero_iff _).mp
  exact congrArg Complex.re h

theorem intertwines_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Intertwines v (gauge g v) g := by
  refine ⟨?_, rfl, ?_⟩
  · change (↑g : Matrix (Fin n) (Fin n) ℂ) * v.A =
      ((↑g : Matrix (Fin n) (Fin n) ℂ) * v.A *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) * (↑g : Matrix (Fin n) (Fin n) ℂ)
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · change v.C = (v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) *
      (↑g : Matrix (Fin n) (Fin n) ℂ)
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem balanced_intertwiner_gram_eq_one {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hc : v.Controllable)
    (hv : v.MomentZero) (hw : w.MomentZero)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : Intertwines v w G) : Gᴴ * G = 1 := by
  have ha := adjoint_intertwines_of_balanced v w hv hw G hG
  apply eq_one_of_controllable v hc (Gᴴ * G)
  · calc
      (Gᴴ * G) * v.A = Gᴴ * (G * v.A) := Matrix.mul_assoc _ _ _
      _ = Gᴴ * (w.A * G) := by rw [hG.1]
      _ = (Gᴴ * w.A) * G := (Matrix.mul_assoc _ _ _).symm
      _ = (v.A * Gᴴ) * G := by rw [ha.1]
      _ = v.A * (Gᴴ * G) := Matrix.mul_assoc _ _ _
  · rw [Matrix.mul_assoc, hG.2.1, ha.2.1]

theorem balanced_gauge_unitary {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hc : v.Controllable) (hv : v.MomentZero)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : (gauge g v).MomentZero) :
    (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹ := by
  have hp := balanced_intertwiner_gram_eq_one v (gauge g v) hc hv hg g
    (intertwines_gauge v g)
  have h := congrArg (fun M => M * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) hp
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.one_mul] using h

theorem balanced_gauge_energy_eq {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hc : v.Controllable) (hv : v.MomentZero)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : (gauge g v).MomentZero) :
    (gauge g v).energy = v.energy :=
  energy_gauge_unitary v g (balanced_gauge_unitary v hc hv g hg)

end Realization
end KempfNess
