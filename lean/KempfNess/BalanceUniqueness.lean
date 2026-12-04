import KempfNess.Intertwiners
import KempfNess.PolarGauge
import KempfNess.TransferFibers

/-!
# Uniqueness and global minimality on minimal transfer fibers

Balanced representatives form one unitary orbit. With a starting realization
fixed, there is exactly one positive definite gauge producing a balanced
representative. The actual gauge-criticality predicate is related to these
statements through the previously proved energy derivative.
-/

namespace KempfNess.Realization

open Matrix
open scoped ComplexOrder

theorem minimal_balanced_global_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero) :
    ∀ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, v.energy ≤ (gauge g v).energy := by
  obtain ⟨g, _, hg, hmin⟩ := minimal_exists_balanced_minimum v hv
  have he := balanced_gauge_energy_eq v hv.1 hmu g hg
  intro q
  simpa only [he] using hmin q

theorem minimal_balanced_iff_global_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    v.MomentZero ↔ ∀ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      v.energy ≤ (gauge g v).energy :=
  ⟨minimal_balanced_global_minimum v hv, momentZero_of_energy_minimum v⟩

theorem minimal_critical_iff_global_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    v.OrbitEnergyCritical ↔ ∀ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      v.energy ≤ (gauge g v).energy := by
  rw [← momentZero_iff_orbitEnergyCritical, minimal_balanced_iff_global_minimum v hv]

theorem balanced_transfer_fiber_unique_unitary {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (hmu : v.MomentZero) (hw : w.MomentZero)
    (hH : v.rationalTransfer = w.rationalTransfer) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      gauge g v = w ∧ (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹ := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_gauge_of_rationalTransfer_eq v w hv hH
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · apply balanced_gauge_unitary v hv.1 hmu g
    simpa only [hg] using hw
  · intro q hq
    exact huniq q hq.1

theorem minimal_balanced_fiber_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero)
    (w : KempfNess.Realization n m p) (hH : v.rationalTransfer = w.rationalTransfer) :
    v.energy ≤ w.energy := by
  obtain ⟨g, hg, _⟩ := existsUnique_gauge_of_rationalTransfer_eq v w hv hH
  rw [← hg]
  exact minimal_balanced_global_minimum v hv hmu g

theorem balanced_fiber_iff_equal_energy {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero)
    (hH : v.rationalTransfer = w.rationalTransfer) :
    w.MomentZero ↔ w.energy = v.energy := by
  constructor
  · intro hw
    obtain ⟨g, ⟨hg, hu⟩, _⟩ := balanced_transfer_fiber_unique_unitary v w hv hmu hw hH
    rw [← hg, energy_gauge_unitary v g hu]
  · intro he
    apply momentZero_of_energy_minimum w
    intro g
    rw [he]
    exact minimal_balanced_fiber_minimum v hv hmu (gauge g w)
      (by rw [rationalTransfer_gauge]; exact hH)

theorem minimal_exists_positive_balanced_gauge {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧ (gauge g v).MomentZero ∧
      ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).energy ≤ (gauge q v).energy := by
  obtain ⟨g, _, _, hmin⟩ := minimal_exists_balanced_minimum v hv
  have hpmin : ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (gauge (positiveGauge g) v).energy ≤ (gauge q v).energy := by
    intro q
    rw [positiveGauge_energy]
    exact hmin q
  refine ⟨positiveGauge g, positiveGauge_posDef g, ?_, hpmin⟩
  apply momentZero_of_energy_minimum (gauge (positiveGauge g) v)
  intro q
  rw [← gauge_mul]
  exact hpmin (q * positiveGauge g)

theorem positive_balanced_gauges_unique {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ).PosDef)
    (hh : (h : Matrix (Fin n) (Fin n) ℂ).PosDef)
    (hgm : (gauge g v).MomentZero) (hhm : (gauge h v).MomentZero) : g = h := by
  have hgh : gauge (g * h⁻¹) (gauge h v) = gauge g v := by
    rw [← gauge_mul]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hu := balanced_gauge_unitary (gauge h v) (minimal_gauge v hv h).1 hhm
    (g * h⁻¹) (by simpa only [hgh] using hgm)
  exact positive_gauges_eq_of_same_gram g h hg hh (gram_eq_of_unitary_quotient g h hu)

theorem existsUnique_positive_balanced_gauge {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧ (gauge g v).MomentZero := by
  obtain ⟨g, hg, hmu, _⟩ := minimal_exists_positive_balanced_gauge v hv
  refine ⟨g, ⟨hg, hmu⟩, ?_⟩
  intro q hq
  exact positive_balanced_gauges_unique v hv q g hq.1 hg hq.2 hmu

theorem existsUnique_positive_critical_gauge {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧ (gauge g v).OrbitEnergyCritical := by
  simpa only [← momentZero_iff_orbitEnergyCritical] using
    existsUnique_positive_balanced_gauge v hv

theorem existsUnique_positive_minimizing_gauge {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
      ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).energy ≤ (gauge q v).energy := by
  obtain ⟨g, hg, hmu, hmin⟩ := minimal_exists_positive_balanced_gauge v hv
  refine ⟨g, ⟨hg, hmin⟩, ?_⟩
  intro q hq
  apply positive_balanced_gauges_unique v hv q g hq.1 hg _ hmu
  apply momentZero_of_energy_minimum (gauge q v)
  intro u
  rw [← gauge_mul]
  exact hq.2 (u * q)

end KempfNess.Realization
