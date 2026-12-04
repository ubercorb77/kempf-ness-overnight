import KempfNess.VariationEvaluation
import KempfNess.ProjectionGauge

/-!
# Horizontal lifts of actual rational transfer variations

Equality of transfer variations is proved equivalent to a gauge-tangent shift.
The horizontal lift is unique, and its energy is independent of both the lift
and the balanced minimal representative. Smooth quotient charts and their
metric tensor are still separate geometric obligations.
-/

namespace KempfNess

open Matrix

theorem powerVariation_conjugate {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A E : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    powerVariation (Realization.conjugate g A) (Realization.conjugate g E) k =
      Realization.conjugate g (powerVariation A E k) := by
  simp only [powerVariation, ← Realization.conjugate_pow, Realization.conjugate_mul]
  simp only [Realization.conjugate, Matrix.mul_sum, Matrix.sum_mul]

namespace Realization

theorem markovVariation_gauge {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (k : ℕ) :
    (gauge g v).markovVariation (gauge g w) k = v.markovVariation w k := by
  simp only [markovVariation, gauge]
  rw [powerVariation_conjugate, ← conjugate_pow]
  simp only [conjugate, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      (↑g : Matrix (Fin n) (Fin n) ℂ), Units.inv_mul, Matrix.one_mul]

theorem rationalTransferVariation_gauge {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).rationalTransferVariation (gauge g w) = v.rationalTransferVariation w :=
  rationalTransferVariation_eq_of_markovVariation_eq _ _ _ _ (markovVariation_gauge v w g)

theorem rationalTransferVariation_eq_iff_tangent_shift {n m p : ℕ}
    (v w z : KempfNess.Realization n m p) (hv : v.Minimal) :
    v.rationalTransferVariation w = v.rationalTransferVariation z ↔
      ∃ X : Matrix (Fin n) (Fin n) ℂ, w = z.add (v.orbitTangent X) := by
  rw [rationalTransferVariation_eq_iff_markovVariation_eq]
  constructor
  · intro h
    have hd : ∀ k, v.markovVariation (w.add (z.smul (-1))) k = 0 := by
      intro k
      rw [markovVariation_add, markovVariation_smul, neg_one_smul, h, add_neg_cancel]
    obtain ⟨X, hX, _⟩ := (markovVariation_zero_iff_existsUnique_tangent
      v (w.add (z.smul (-1))) hv).mp hd
    refine ⟨X, ?_⟩
    rw [hX]
    apply vector_injective
    simp only [vector_add, vector_smul, neg_one_smul]
    abel
  · rintro ⟨X, rfl⟩ k
    rw [markovVariation_add, markovVariation_orbitTangent, add_zero]

theorem horizontalProjection_rationalTransferVariation {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (w : KempfNess.Realization n m p) :
    v.rationalTransferVariation (v.horizontalProjection hv w) = v.rationalTransferVariation w := by
  apply (rationalTransferVariation_eq_iff_markovVariation_eq _ _ _).mpr
  intro k
  simp only [horizontalProjection_eq_add, markovVariation_add, markovVariation_smul,
    verticalProjection, markovVariation_orbitTangent, smul_zero, add_zero]

theorem horizontalProjection_eq_iff_transferVariation_eq {n m p : ℕ}
    (v w z : KempfNess.Realization n m p) (hv : v.Minimal) :
    v.horizontalProjection hv.1 w = v.horizontalProjection hv.1 z ↔
      v.rationalTransferVariation w = v.rationalTransferVariation z := by
  constructor
  · intro h
    rw [← horizontalProjection_rationalTransferVariation v hv.1 w,
      ← horizontalProjection_rationalTransferVariation v hv.1 z, h]
  · intro h
    obtain ⟨X, hX⟩ := (rationalTransferVariation_eq_iff_tangent_shift v w z hv).mp h
    rw [hX, horizontalProjection_shift]

theorem existsUnique_horizontal_transfer_lift {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃! u : KempfNess.Realization n m p,
      v.rationalTransferVariation u = v.rationalTransferVariation w ∧ v.orbitAdjoint u = 0 := by
  refine ⟨v.horizontalProjection hv.1 w,
    ⟨horizontalProjection_rationalTransferVariation v hv.1 w,
      horizontalProjection_adjoint_zero v hv.1 w⟩, ?_⟩
  intro u hu
  have he := (horizontalProjection_eq_iff_transferVariation_eq v u w hv).mpr hu.1
  rw [horizontalProjection_fixes_adjoint_kernel v hv.1 u hu.2] at he
  exact he

theorem projectedEnergy_eq_of_transferVariation_eq {n m p : ℕ}
    (v w z : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : v.rationalTransferVariation w = v.rationalTransferVariation z) :
    (v.horizontalProjection hv.1 w).energy = (v.horizontalProjection hv.1 z).energy :=
  congrArg energy ((horizontalProjection_eq_iff_transferVariation_eq v w z hv).mpr h)

theorem projectedEnergy_zero_iff_transferVariation_zero {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) :
    (v.horizontalProjection hv.1 w).energy = 0 ↔ v.rationalTransferVariation w = 0 := by
  rw [horizontalProjection_energy_zero_iff]
  constructor
  · rintro ⟨X, rfl⟩
    exact (rationalTransferVariation_zero_iff_markovVariation_zero _ _).mpr
      (markovVariation_orbitTangent v X)
  · intro h
    obtain ⟨X, hX, _⟩ := (rationalTransferVariation_zero_iff_existsUnique_tangent v w hv).mp h
    exact ⟨X, hX⟩

theorem projectedEnergy_pos_iff_transferVariation_ne_zero {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) :
    0 < (v.horizontalProjection hv.1 w).energy ↔ v.rationalTransferVariation w ≠ 0 := by
  rw [lt_iff_le_and_ne]
  simp only [energy_nonneg, true_and, ne_eq, eq_comm (a := (0 : ℝ)),
    projectedEnergy_zero_iff_transferVariation_zero v w hv]

theorem projectedEnergy_independent_unitary_lift {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (w w' : KempfNess.Realization n m p)
    (h : (gauge g v).rationalTransferVariation w' = v.rationalTransferVariation w) :
    ((gauge g v).horizontalProjection (minimal_gauge v hv g).1 w').energy =
      (v.horizontalProjection hv.1 w).energy := by
  have he : (gauge g v).rationalTransferVariation w' =
      (gauge g v).rationalTransferVariation (gauge g w) := by
    rw [rationalTransferVariation_gauge]
    exact h
  rw [projectedEnergy_eq_of_transferVariation_eq (gauge g v) w' (gauge g w)
    (minimal_gauge v hv g) he]
  exact horizontalProjection_energy_gauge_unitary v hv.1 g (minimal_gauge v hv g).1 hu w

theorem balanced_transfer_projectedEnergy_independent {n m p : ℕ}
    (v v' w w' : KempfNess.Realization n m p) (hv : v.Minimal) (hv' : v'.Minimal)
    (hmu : v.MomentZero) (hmu' : v'.MomentZero)
    (hH : v.rationalTransfer = v'.rationalTransfer)
    (h : v'.rationalTransferVariation w' = v.rationalTransferVariation w) :
    (v'.horizontalProjection hv'.1 w').energy = (v.horizontalProjection hv.1 w).energy := by
  obtain ⟨g, ⟨hg, hu⟩, _⟩ := balanced_transfer_fiber_unique_unitary v v' hv hmu hmu' hH
  subst v'
  exact projectedEnergy_independent_unitary_lift v hv g hu w w' h

end Realization
end KempfNess
