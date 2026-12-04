import KempfNess.HorizontalProjection
import KempfNess.BalanceUniqueness

/-!
# Unitary covariance of the actual orthogonal projection

The tangent map and its adjoint transform by the native gauge action. This
identifies horizontal projections at unitary-equivalent representatives and
proves the projected energy is independent of a unitary change of representative.
-/

namespace KempfNess.Realization

open Matrix

theorem gauge_add {n m p : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (v w : KempfNess.Realization n m p) :
    gauge g (v.add w) = (gauge g v).add (gauge g w) := by
  simp only [gauge, conjugate, add, Matrix.mul_add, Matrix.add_mul]

theorem gauge_smul {n m p : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (v : KempfNess.Realization n m p) (a : ℂ) :
    gauge g (v.smul a) = (gauge g v).smul a := by
  simp only [gauge, conjugate, smul, Matrix.mul_smul, Matrix.smul_mul]

theorem orbitTangent_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (gauge g v).orbitTangent (conjugate g X) = gauge g (v.orbitTangent X) := by
  simp only [gauge, conjugate, orbitTangent, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      (↑g : Matrix (Fin n) (Fin n) ℂ), Units.inv_mul, Matrix.one_mul]

theorem orbitAdjoint_gauge_unitary {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    (gauge g v).orbitAdjoint (gauge g w) = conjugate g (v.orbitAdjoint w) := by
  have hui : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (congrArg Matrix.conjTranspose hu).symm
  simp only [gauge, conjugate, orbitAdjoint, Matrix.conjTranspose_mul, hu, hui,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      (↑g : Matrix (Fin n) (Fin n) ℂ), Units.inv_mul, Matrix.one_mul]

theorem orbitOperator_gauge_unitary {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (gauge g v).orbitOperator (conjugate g X) = conjugate g (v.orbitOperator X) := by
  unfold orbitOperator
  rw [orbitTangent_gauge, orbitAdjoint_gauge_unitary v _ g hu]

theorem orbitOperator_inverse_gauge_unitary {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hgv : (gauge g v).Controllable)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    ((gauge g v).orbitOperatorEquiv hgv).symm (conjugate g Y) =
      conjugate g ((v.orbitOperatorEquiv hv).symm Y) := by
  apply orbitOperator_injective (gauge g v) hgv
  rw [orbitOperator_gauge_unitary v g hu]
  have hvY : v.orbitOperator ((v.orbitOperatorEquiv hv).symm Y) = Y :=
    (v.orbitOperatorEquiv hv).apply_symm_apply Y
  have hgY : (gauge g v).orbitOperator
      (((gauge g v).orbitOperatorEquiv hgv).symm (conjugate g Y)) = conjugate g Y :=
    ((gauge g v).orbitOperatorEquiv hgv).apply_symm_apply (conjugate g Y)
  rw [hvY, hgY]

theorem verticalProjection_gauge_unitary {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hgv : (gauge g v).Controllable)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (w : KempfNess.Realization n m p) :
    (gauge g v).verticalProjection hgv (gauge g w) = gauge g (v.verticalProjection hv w) := by
  unfold verticalProjection
  rw [orbitAdjoint_gauge_unitary v w g hu,
    orbitOperator_inverse_gauge_unitary v hv g hgv hu, orbitTangent_gauge]

theorem horizontalProjection_gauge_unitary {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hgv : (gauge g v).Controllable)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (w : KempfNess.Realization n m p) :
    (gauge g v).horizontalProjection hgv (gauge g w) = gauge g (v.horizontalProjection hv w) := by
  rw [horizontalProjection_eq_add, horizontalProjection_eq_add,
    verticalProjection_gauge_unitary v hv g hgv hu, gauge_add, gauge_smul]

theorem horizontalProjection_energy_gauge_unitary {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hgv : (gauge g v).Controllable)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (w : KempfNess.Realization n m p) :
    ((gauge g v).horizontalProjection hgv (gauge g w)).energy =
      (v.horizontalProjection hv w).energy := by
  rw [horizontalProjection_gauge_unitary v hv g hgv hu, energy_gauge_unitary _ g hu]

theorem minimal_projectedEnergy_unitary_invariant {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (w : KempfNess.Realization n m p) :
    (gauge g w).energy - vectorEnergy
        (((gauge g v).orbitFrame (minimal_gauge v hv g).1)ᴴ *ᵥ (gauge g w).vector) =
      w.energy - vectorEnergy ((v.orbitFrame hv.1)ᴴ *ᵥ w.vector) := by
  rw [← horizontalProjection_energy, ← horizontalProjection_energy]
  exact horizontalProjection_energy_gauge_unitary v hv.1 g (minimal_gauge v hv g).1 hu w

end KempfNess.Realization
