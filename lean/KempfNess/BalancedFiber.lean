import KempfNess.BalanceUniqueness

/-!
# Compact free unitary fibers on the minimal balanced locus

Compactness follows from the closed minimal orbit and the compact energy
sublevel. The entire balanced transfer fiber is identified with one unitary
orbit; freeness is supplied by the checked minimal realization theorem.
Smoothness of the balanced locus is a separate obligation.
-/

namespace KempfNess.Realization

open Matrix

def balancedOrbitSet {n m p : ℕ} (v : KempfNess.Realization n m p) : Set (Ambient n m p) :=
  {x | x ∈ orbitSet v ∧ ((coordinateEquiv n m p).symm x).MomentZero}

def unitaryOrbitSet {n m p : ℕ} (v : KempfNess.Realization n m p) : Set (Ambient n m p) :=
  Set.range (fun u : Matrix.unitaryGroup (Fin n) ℂ =>
    coordinates (gauge (unitary.toUnits u) v))

theorem orbitSet_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : orbitSet (gauge g v) = orbitSet v := by
  ext x
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q * g, ?_⟩
    simpa only [gauge_mul] using hq
  · rintro ⟨q, hq⟩
    refine ⟨q * g⁻¹, ?_⟩
    simpa only [← gauge_mul, mul_assoc, inv_mul_cancel, mul_one] using hq

theorem balancedOrbitSet_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    balancedOrbitSet (gauge g v) = balancedOrbitSet v := by
  simp only [balancedOrbitSet, orbitSet_gauge]

theorem balancedOrbitSet_eq_minimum_sublevel {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero) :
    balancedOrbitSet v = orbitSet v ∩ {x | energyCoordinates x ≤ v.energy} := by
  ext x
  have hf : x ∈ orbitSet v ↔
      v.rationalTransfer = ((coordinateEquiv n m p).symm x).rationalTransfer :=
    mem_orbitSet_iff_rationalTransfer_eq v ((coordinateEquiv n m p).symm x) hv
  constructor
  · rintro ⟨hx, hmx⟩
    refine ⟨hx, ?_⟩
    exact ((balanced_fiber_iff_equal_energy v ((coordinateEquiv n m p).symm x)
      hv hmu (hf.mp hx)).mp hmx).le
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    apply (balanced_fiber_iff_equal_energy v ((coordinateEquiv n m p).symm x)
      hv hmu (hf.mp hx)).mpr
    exact le_antisymm he (minimal_balanced_fiber_minimum v hv hmu _ (hf.mp hx))

theorem balancedOrbitSet_isCompact_of_balanced {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero) :
    IsCompact (balancedOrbitSet v) := by
  rw [balancedOrbitSet_eq_minimum_sublevel v hv hmu]
  exact (energy_sublevel_isCompact n m p v.energy).inter_left (minimal_closed_orbit v hv)

theorem balancedOrbitSet_isCompact {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    IsCompact (balancedOrbitSet v) := by
  obtain ⟨g, hgm, hmu, _⟩ := minimal_exists_balanced_minimum v hv
  rw [← balancedOrbitSet_gauge v g]
  exact balancedOrbitSet_isCompact_of_balanced (gauge g v) hgm hmu

theorem balanced_transfer_fiber_isCompact {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    IsCompact {x : Ambient n m p |
      v.rationalTransfer = ((coordinateEquiv n m p).symm x).rationalTransfer ∧
        ((coordinateEquiv n m p).symm x).MomentZero} := by
  have he : {x : Ambient n m p |
      v.rationalTransfer = ((coordinateEquiv n m p).symm x).rationalTransfer ∧
        ((coordinateEquiv n m p).symm x).MomentZero} = balancedOrbitSet v := by
    ext x
    exact and_congr_left (fun _ =>
      (mem_orbitSet_iff_rationalTransfer_eq v ((coordinateEquiv n m p).symm x) hv).symm)
  rw [he]
  exact balancedOrbitSet_isCompact v hv

theorem unitaryOrbitSet_eq_balancedOrbitSet {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero) :
    unitaryOrbitSet v = balancedOrbitSet v := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨unitary.toUnits u, rfl⟩, ?_⟩
    change (gauge (unitary.toUnits u) v).MomentZero
    apply (balanced_fiber_iff_equal_energy v (gauge (unitary.toUnits u) v) hv hmu
      (rationalTransfer_gauge v _).symm).mpr
    exact energy_gauge_unitary v (unitary.toUnits u) rfl
  · rintro ⟨hx, hmx⟩
    have hH := (mem_orbitSet_iff_rationalTransfer_eq v
      ((coordinateEquiv n m p).symm x) hv).mp hx
    obtain ⟨g, ⟨hg, hu⟩, _⟩ := balanced_transfer_fiber_unique_unitary v
      ((coordinateEquiv n m p).symm x) hv hmu hmx hH
    have hmem : (g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      change (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) = 1
      rw [hu, Units.inv_mul]
    let u : Matrix.unitaryGroup (Fin n) ℂ := ⟨g, hmem⟩
    have huval : unitary.toUnits u = g := by apply Units.ext; rfl
    refine ⟨u, ?_⟩
    change coordinates (gauge (unitary.toUnits u) v) = x
    rw [huval, hg]
    exact (coordinateEquiv n m p).apply_symm_apply x

theorem unitary_orbit_injective {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Function.Injective (fun u : Matrix.unitaryGroup (Fin n) ℂ =>
      coordinates (gauge (unitary.toUnits u) v)) := by
  intro u q he
  have hEq : gauge (unitary.toUnits u) v = gauge (unitary.toUnits q) v :=
    (coordinateEquiv n m p).injective he
  obtain ⟨g, _, huniq⟩ := existsUnique_gauge_of_rationalTransfer_eq v
    (gauge (unitary.toUnits q) v) hv (rationalTransfer_gauge v _).symm
  apply unitary.toUnits_injective
  exact (huniq (unitary.toUnits u) hEq).trans (huniq (unitary.toUnits q) rfl).symm

end KempfNess.Realization
