import KempfNess.Kalman
import KempfNess.MinimalFiber
import KempfNess.OrbitTopology

/-!
# Minimal gauge orbits are closed Markov fibers

The realization theorem is proved from reachable and observable maps. The
closed-orbit conclusion then follows from continuity of each polynomial
Markov coefficient; no invariant-theoretic closed-orbit theorem is assumed.
This applies to arbitrary state, input, and output dimensions.
-/

namespace KempfNess.Realization

open Matrix

theorem conjugate_pow {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    conjugate g (A ^ k) = (conjugate g A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← conjugate_mul, ih, pow_succ]

theorem markov_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (k : ℕ) :
    (gauge g v).markov k = v.markov k := by
  change (gauge g v).transferAt ((gauge g v).A ^ k) = v.transferAt (v.A ^ k)
  have hA : (gauge g v).A ^ k = conjugate g (v.A ^ k) := (conjugate_pow g v.A k).symm
  rw [hA, transferAt_gauge]

theorem minimal_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : (gauge g v).Minimal :=
  minimal_of_markov_eq v (gauge g v) hv (fun k => (markov_gauge v g k).symm)

theorem existsUnique_gauge_of_minimal_markov_eq {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markov k = w.markov k) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ, gauge g v = w :=
  existsUnique_gauge_of_markov_eq v w hv (minimal_of_markov_eq v w hv h) h

theorem mem_orbitSet_iff_markov_eq {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Minimal) : w.coordinates ∈ orbitSet v ↔ ∀ k, v.markov k = w.markov k := by
  constructor
  · rintro ⟨g, hg⟩
    have he : gauge g v = w := (coordinateEquiv n m p).injective hg
    intro k
    rw [← he, markov_gauge]
  · intro h
    obtain ⟨g, hg, _⟩ := existsUnique_gauge_of_minimal_markov_eq v w hv h
    exact ⟨g, congrArg coordinates hg⟩

theorem orbitSet_eq_markov_fiber {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) :
    orbitSet v = {x : Ambient n m p | ∀ k, v.markov k =
      ((coordinateEquiv n m p).symm x).markov k} := by
  ext x
  exact mem_orbitSet_iff_markov_eq v ((coordinateEquiv n m p).symm x) hv

theorem continuous_markov_coordinates (n m p k : ℕ) :
    Continuous (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).markov k) := by
  change Continuous (fun x : Ambient n m p => x.2.2 * x.1 ^ k * x.2.1)
  exact (continuous_snd.snd.matrix_mul (continuous_fst.pow k)).matrix_mul continuous_snd.fst

theorem minimal_closed_orbit {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) : IsClosed (orbitSet v) := by
  rw [orbitSet_eq_markov_fiber v hv, Set.setOf_forall]
  exact isClosed_iInter (fun k =>
    isClosed_eq continuous_const (continuous_markov_coordinates n m p k))

end KempfNess.Realization
