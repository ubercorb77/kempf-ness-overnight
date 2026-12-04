import KempfNess.Energy
import KempfNess.Gauge
import KempfNess.OrbitOperator

/-!
# Transpose and control-theoretic duality

Source: `RESULTS.md` Theorem 2 and reference notes Theorems 8.2, 8.3 and 8.6.
Transpose and conjugate transpose are separate operations throughout.
-/

namespace KempfNess.Realization

open Matrix

theorem moment_transpose {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.transpose.moment = -v.momentᵀ := by
  simp only [moment, transpose, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose]
  abel

theorem moment_transpose_conjugate {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.transpose.moment = -(v.moment.map star) := by
  have h := congrArg Matrix.transpose (moment_hermitian v)
  simp only [Matrix.conjTranspose_transpose] at h
  rw [moment_transpose, h]

theorem transpose_resolvent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (R : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    v.transpose.IsResolvent z Rᵀ := by
  constructor
  · have h := congrArg Matrix.transpose hR.2
    simpa [transpose, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul] using h
  · have h := congrArg Matrix.transpose hR.1
    simpa [transpose, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul] using h

theorem transferAt_transpose {n m p : ℕ} (v : KempfNess.Realization n m p)
    (R : Matrix (Fin n) (Fin n) ℂ) : v.transpose.transferAt Rᵀ = (v.transferAt R)ᵀ := by
  simp [transferAt, transpose, Matrix.transpose_mul, Matrix.mul_assoc]

theorem resolvent_unique {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (R S : Matrix (Fin n) (Fin n) ℂ)
    (hR : v.IsResolvent z R) (hS : v.IsResolvent z S) : R = S := by
  calc
    R = R * ((z • 1 - v.A) * S) := by rw [hS.1, Matrix.mul_one]
    _ = S := by rw [← Matrix.mul_assoc, hR.2, Matrix.one_mul]

def ReciprocalTransfer {n m : ℕ} (v : KempfNess.Realization n m m) : Prop :=
  ∀ z R, v.IsResolvent z R → (v.transferAt R)ᵀ = v.transferAt R

theorem transpose_preserves_reciprocal_transfer {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.ReciprocalTransfer)
    (z : ℂ) (R S : Matrix (Fin n) (Fin n) ℂ)
    (hR : v.IsResolvent z R) (hS : v.transpose.IsResolvent z S) :
    v.transpose.transferAt S = v.transferAt R := by
  rw [resolvent_unique v.transpose z S Rᵀ hS (transpose_resolvent v z R hR),
    transferAt_transpose]
  exact hv z R hR

noncomputable def contragredient {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ
  inv := (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ
  val_inv := by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  inv_val := by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]

theorem dual_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).dual = gauge (contragredient g) v.dual := by
  simp [gauge, conjugate, dual, contragredient, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem dual_resolvent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (R : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    v.dual.IsResolvent (star z) Rᴴ := by
  constructor
  · have h := congrArg Matrix.conjTranspose hR.2
    simpa [dual, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul] using h
  · have h := congrArg Matrix.conjTranspose hR.1
    simpa [dual, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul] using h

theorem transferAt_dual {n m p : ℕ} (v : KempfNess.Realization n m p)
    (R : Matrix (Fin n) (Fin n) ℂ) : v.dual.transferAt Rᴴ = (v.transferAt R)ᴴ := by
  simp [transferAt, dual, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem orbitTangent_dual {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (v.orbitTangent X).dual = v.dual.orbitTangent (-Xᴴ) := by
  unfold orbitTangent dual
  congr 1 <;> simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg]
  noncomm_ring

theorem orbitTangent_neg {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    v.orbitTangent (-X) = (v.orbitTangent X).smul (-1) := by
  unfold orbitTangent smul
  congr 1 <;> simp [Matrix.neg_mul, Matrix.mul_neg]
  noncomm_ring

theorem energy_neg {n m p : ℕ} (v : KempfNess.Realization n m p) :
    (v.smul (-1)).energy = v.energy := by
  simp [energy_eq_sum_norm_sq, smul]

theorem orbitTangent_dual_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (v.dual.orbitTangent Xᴴ).energy = (v.orbitTangent X).energy := by
  have h := energy_dual (v.orbitTangent X)
  rw [orbitTangent_dual, orbitTangent_neg, energy_neg] at h
  exact h

theorem orbitOperator_dual_difference {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    v.dual.orbitOperator X - v.orbitOperator X = v.moment * X - X * v.moment := by
  simp only [orbitOperator_formula, dual, Matrix.conjTranspose_conjTranspose, moment]
  noncomm_ring

theorem orbitOperator_dual_eq {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (X : Matrix (Fin n) (Fin n) ℂ) :
    v.dual.orbitOperator X = v.orbitOperator X := by
  have h := orbitOperator_dual_difference v X
  rw [show v.moment = 0 from hv, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h
  exact sub_eq_zero.mp h

end KempfNess.Realization
