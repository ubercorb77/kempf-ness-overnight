import KempfNess.OrbitSeparation
import KempfNess.PatchedGauge
import KempfNess.GeneralBalanceUniqueness
import KempfNess.BalancedFiber

/-! Arbitrary balanced realization orbits are closed, equivalently the orbit contains an energy-critical point. -/

namespace KempfNess.Realization

open Matrix

theorem balanced_orbit_closure_gauge {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ, gauge u v = w := by
  obtain ⟨c, d, hc, hd, hframes⟩ := balanced_finite_frames_on_closure v hv
  have hPP := subspaceProjection_idempotent v.euclideanReachable
  have hPv : v.pairedReachProjection c d = subspaceProjection v.euclideanReachable := by
    rw [pairedReachProjection, hc, hd, (subspaceProjection_hermitian _).eq, hPP]
  obtain ⟨hPA, hCP⟩ := balanced_reachable_projection_reduces v hv
  have hPB := subspaceProjection_input _ _ (input_mem_euclideanReachable v)
  have hPw : w.pairedReachProjection c d * w.pairedReachProjection c d = w.pairedReachProjection c d :=
    pairedReachProjection_idempotent_on_closure v c d (by rw [hPv, hPP]) w hw
  have hPAw : w.pairedReachProjection c d * w.A = w.A * w.pairedReachProjection c d :=
    pairedReachProjection_commutes_on_closure v c d (by rw [hPv]; exact hPA) w hw
  obtain ⟨hLR, hRP, hPL, hAR, _hLA, hRB, hCL⟩ := hframes w hw
  obtain ⟨t, ht⟩ := balanced_exists_separating_conjugacy v hv c d hPv
  obtain ⟨g, hgP, hgD⟩ := ht w hw
  exact exists_gauge_of_projection_frames v w (subspaceProjection v.euclideanReachable)
    (w.reachFrame c) (w.dual.reachFrame d)ᴴ g hPP hRP hPL hLR hgP hAR.symm
    (separated_conjugacy_complement_intertwines v.A w.A _ _ hPP hPw hPA hPAw t g hgP hgD)
    hPB hCP hRB hCL

theorem balanced_orbit_isClosed {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) : IsClosed v.orbitSet := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨g, hg⟩ := balanced_orbit_closure_gauge v hv ((coordinateEquiv n m p).symm x) hx
  exact ⟨g, congrArg coordinates hg⟩

theorem orbit_closed_iff_exists_balanced {n m p : ℕ} (v : KempfNess.Realization n m p) :
    IsClosed v.orbitSet ↔ ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).MomentZero := by
  constructor
  · intro hc
    obtain ⟨g, hg, _⟩ := closed_orbit_exists_balanced_minimum v hc
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    simpa only [orbitSet_gauge] using balanced_orbit_isClosed (gauge g v) hg

theorem orbit_closed_iff_exists_energy_critical {n m p : ℕ} (v : KempfNess.Realization n m p) :
    IsClosed v.orbitSet ↔ ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).OrbitEnergyCritical := by
  rw [orbit_closed_iff_exists_balanced]
  exact exists_congr (fun g => momentZero_iff_orbitEnergyCritical (gauge g v))

end KempfNess.Realization
