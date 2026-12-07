import KempfNess.DualMinimality

/-!
# Inversion of the positive balancing gauge and equality of minimum energies

Reference notes Corollary 8.5 and the pointwise energy identity in Theorem 8.9.
-/

namespace KempfNess.Realization

open Matrix
open scoped ComplexOrder

theorem momentZero_dual_iff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.dual.MomentZero ↔ v.MomentZero := by
  simp only [MomentZero, moment_dual, neg_eq_zero]

theorem positive_unit_inverse {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef) :
    (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ).PosDef := by
  simpa only [Matrix.coe_units_inv] using hP.inv

theorem contragredient_posDef {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef) : contragredient P = P⁻¹ := by
  apply Units.ext
  exact (positive_unit_inverse P hP).isHermitian.eq

theorem dual_gauge_posDef {n m p : ℕ} (v : KempfNess.Realization n m p)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef) :
    (gauge P v).dual = gauge P⁻¹ v.dual := by
  rw [dual_gauge, contragredient_posDef P hP]

theorem dual_positive_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef) :
    (gauge P⁻¹ v.dual).energy = (gauge P v).energy := by
  rw [← dual_gauge_posDef v P hP, energy_dual]

noncomputable def positiveBalancingGauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (minimal_exists_positive_balanced_gauge v hv).choose

theorem positiveBalancingGauge_spec {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) :
    (positiveBalancingGauge v hv : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
      (gauge (positiveBalancingGauge v hv) v).MomentZero ∧
      ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        (gauge (positiveBalancingGauge v hv) v).energy ≤ (gauge q v).energy :=
  (minimal_exists_positive_balanced_gauge v hv).choose_spec

theorem positiveBalancingGauge_dual {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) :
    positiveBalancingGauge v.dual ((minimal_dual_iff v).mpr hv) =
      (positiveBalancingGauge v hv)⁻¹ := by
  have hp := positiveBalancingGauge_spec v hv
  have hpd := positiveBalancingGauge_spec v.dual ((minimal_dual_iff v).mpr hv)
  apply positive_balanced_gauges_unique v.dual ((minimal_dual_iff v).mpr hv)
    _ _ hpd.1 (positive_unit_inverse _ hp.1) hpd.2.1
  rw [← dual_gauge_posDef v _ hp.1]
  exact (momentZero_dual_iff _).mpr hp.2.1

noncomputable def positiveMinimumEnergy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) : ℝ := (gauge (positiveBalancingGauge v hv) v).energy

theorem positiveMinimumEnergy_dual {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) :
    positiveMinimumEnergy v.dual ((minimal_dual_iff v).mpr hv) = positiveMinimumEnergy v hv := by
  rw [positiveMinimumEnergy, positiveBalancingGauge_dual, dual_positive_energy v _
    (positiveBalancingGauge_spec v hv).1]
  rfl

theorem positiveMinimumEnergy_transfer_isLeast {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) :
    IsLeast {e : ℝ | ∃ w : KempfNess.Realization n m p,
      v.rationalTransfer = w.rationalTransfer ∧ w.energy = e} (positiveMinimumEnergy v hv) := by
  let P := positiveBalancingGauge v hv
  have hp := positiveBalancingGauge_spec v hv
  refine ⟨⟨gauge P v, ?_, rfl⟩, ?_⟩
  · rw [rationalTransfer_gauge]
  · rintro e ⟨w, hH, rfl⟩
    apply minimal_balanced_fiber_minimum (gauge P v) (minimal_gauge v hv P) hp.2.1 w
    rw [rationalTransfer_gauge]
    exact hH

theorem positiveMinimumEnergy_transfer_invariant {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) (hw : w.Minimal)
    (hH : v.rationalTransfer = w.rationalTransfer) :
    positiveMinimumEnergy v hv = positiveMinimumEnergy w hw := by
  have he : {e : ℝ | ∃ u : KempfNess.Realization n m p,
      v.rationalTransfer = u.rationalTransfer ∧ u.energy = e} =
      {e : ℝ | ∃ u : KempfNess.Realization n m p,
        w.rationalTransfer = u.rationalTransfer ∧ u.energy = e} := by rw [hH]
  have hmin := positiveMinimumEnergy_transfer_isLeast v hv
  rw [he] at hmin
  exact hmin.unique (positiveMinimumEnergy_transfer_isLeast w hw)

end KempfNess.Realization
