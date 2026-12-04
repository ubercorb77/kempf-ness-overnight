import KempfNess.MinimalOrbit
import KempfNess.EnergyCompact
import KempfNess.GaugeCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A balanced global minimizer on every minimal gauge orbit

Compact energy sublevels and closedness of the orbit give an actual minimum.
The computed gauge derivative then proves its moment vanishes. In fact the
existence argument applies to every closed orbit, including nonminimal ones.
Neither uniqueness nor a converse closed-orbit theorem is assumed here.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Matrix.Norms.Elementwise

theorem closed_orbit_energy_minimum {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hc : IsClosed (orbitSet v)) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).energy ≤ (gauge q v).energy := by
  let s : Set (Ambient n m p) := orbitSet v ∩ {x | energyCoordinates x ≤ v.energy}
  have hs : IsCompact s := (energy_sublevel_isCompact n m p v.energy).inter_left hc
  have hv : v.coordinates ∈ s := by
    refine ⟨?_, ?_⟩
    · exact ⟨1, congrArg coordinates (gauge_one v)⟩
    · change v.energy ≤ v.energy
      exact le_rfl
  obtain ⟨x, hx, hm⟩ := hs.exists_isMinOn ⟨v.coordinates, hv⟩
    (continuous_energyCoordinates n m p).continuousOn
  obtain ⟨g, hg⟩ := hx.1
  refine ⟨g, ?_⟩
  intro q
  by_cases hq : (gauge q v).energy ≤ v.energy
  · have hmem : (gauge q v).coordinates ∈ s := ⟨⟨q, rfl⟩, hq⟩
    have h := hm hmem
    rw [← hg] at h
    exact h
  · have hbound : (gauge g v).energy ≤ v.energy := by
      have h := hx.2
      rw [← hg] at h
      exact h
    exact hbound.trans (le_of_not_ge hq)

theorem momentZero_of_energy_minimum {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hmin : ∀ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, v.energy ≤ (gauge g v).energy) :
    v.MomentZero := by
  have hlocal : IsLocalMin (fun t : ℝ => (gauge (gaugeLine v.moment t) v).energy) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [gaugeLine_zero, gauge_one] using hmin (gaugeLine v.moment t)
  have hd := gauge_energy_hasDerivAt v (gaugeLine v.moment) (gaugeLine_zero v.moment)
    v.moment (gaugeLine_hasDerivAt_entry v.moment)
  have hz := hlocal.hasDerivAt_eq_zero hd
  apply (KempfNess.frobenius_self_re_eq_zero_iff v.moment).mp
  linarith

theorem closed_orbit_exists_balanced_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hc : IsClosed (orbitSet v)) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).MomentZero ∧
      ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).energy ≤ (gauge q v).energy := by
  obtain ⟨g, hg⟩ := closed_orbit_energy_minimum v hc
  refine ⟨g, momentZero_of_energy_minimum (gauge g v) ?_, hg⟩
  intro q
  rw [← gauge_mul]
  exact hg (q * g)

theorem minimal_exists_balanced_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (gauge g v).Minimal ∧ (gauge g v).MomentZero ∧
        ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).energy ≤ (gauge q v).energy := by
  obtain ⟨g, hmu, hmin⟩ := closed_orbit_exists_balanced_minimum v (minimal_closed_orbit v hv)
  exact ⟨g, minimal_gauge v hv g, hmu, hmin⟩

theorem closed_orbit_exists_critical_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hc : IsClosed (orbitSet v)) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).OrbitEnergyCritical ∧
      ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).energy ≤ (gauge q v).energy := by
  obtain ⟨g, hmu, hmin⟩ := closed_orbit_exists_balanced_minimum v hc
  exact ⟨g, (momentZero_iff_orbitEnergyCritical (gauge g v)).mp hmu, hmin⟩

theorem minimal_markov_fiber_exists_balanced_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃ w : KempfNess.Realization n m p,
      w.Minimal ∧ (∀ k, v.markov k = w.markov k) ∧ w.MomentZero ∧
        ∀ u : KempfNess.Realization n m p,
          (∀ k, v.markov k = u.markov k) → w.energy ≤ u.energy := by
  obtain ⟨g, hm, hmu, hmin⟩ := minimal_exists_balanced_minimum v hv
  refine ⟨gauge g v, hm, (fun k => (markov_gauge v g k).symm), hmu, ?_⟩
  intro u hu
  obtain ⟨q, hq, _⟩ := existsUnique_gauge_of_minimal_markov_eq v u hv hu
  rw [← hq]
  exact hmin q

end KempfNess.Realization
