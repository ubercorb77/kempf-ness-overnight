import KempfNess.Basic

/-!
# Gauge transformations and resolvents

The inverse hypotheses are explicit two-sided inverse equations. This permits
exact algebra without assigning an arbitrary value to the resolvent at a pole.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def conjugate {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (g : Matrix (Fin n) (Fin n) ℂ) * X * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)

theorem conjugate_mul {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    conjugate g X * conjugate g Y = conjugate g (X * Y) := by
  simp only [conjugate, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      (↑g : Matrix (Fin n) (Fin n) ℂ),
    Units.inv_mul, Matrix.one_mul]

@[simp] theorem conjugate_one {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    conjugate g 1 = 1 := by simp [conjugate]

noncomputable def gauge {n m p : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (v : KempfNess.Realization n m p) : KempfNess.Realization n m p :=
  ⟨conjugate g v.A, (↑g : Matrix (Fin n) (Fin n) ℂ) * v.B,
    v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)⟩

@[simp] theorem gauge_one {n m p : ℕ} (v : KempfNess.Realization n m p) :
    gauge 1 v = v := by
  cases v
  simp [gauge, conjugate]

theorem gauge_mul {n m p : ℕ} (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (v : KempfNess.Realization n m p) : gauge (g * h) v = gauge g (gauge h v) := by
  simp [gauge, conjugate, Matrix.mul_assoc]

def IsResolvent {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (z • 1 - v.A) * R = 1 ∧ R * (z • 1 - v.A) = 1

noncomputable def transferAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin p) (Fin m) ℂ := v.C * R * v.B

theorem gauge_resolvent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    (gauge g v).IsResolvent z (conjugate g R) := by
  have hk : z • 1 - (gauge g v).A = conjugate g (z • 1 - v.A) := by
    simp [gauge, conjugate, Matrix.mul_sub, Matrix.sub_mul]
  unfold IsResolvent
  rw [hk, conjugate_mul, conjugate_mul, hR.1, hR.2, conjugate_one]
  exact ⟨rfl, rfl⟩

theorem transferAt_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (R : Matrix (Fin n) (Fin n) ℂ) :
    (gauge g v).transferAt (conjugate g R) = v.transferAt R := by
  simp only [transferAt, gauge, conjugate, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      (↑g : Matrix (Fin n) (Fin n) ℂ),
    Units.inv_mul, Matrix.one_mul]

theorem resolvent_mul {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (R : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    v.A * R = z • R - 1 ∧ R * v.A = z • R - 1 := by
  have hl := hR.1
  have hr := hR.2
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hl
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at hr
  constructor
  · apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp hl).symm
  · apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp hr).symm

theorem resolvent_commutator {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (R X : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    R * (X * v.A - v.A * X) * R = X * R - R * X := by
  obtain ⟨hl, hr⟩ := resolvent_mul v z R hR
  calc
    R * (X * v.A - v.A * X) * R = R * X * (v.A * R) - (R * v.A) * X * R := by
      noncomm_ring
    _ = R * X * (z • R - 1) - (z • R - 1) * X * R := by rw [hl, hr]
    _ = X * R - R * X := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      abel

end KempfNess.Realization
