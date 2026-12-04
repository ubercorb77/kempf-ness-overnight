import KempfNess.RationalMarkov
import KempfNess.TransferEvaluation
import KempfNess.BalanceExistence

/-!
# Minimal rational-transfer fibers and balanced minimizers

These results close the rational-transfer/Markov/orbit identification used in
reference notes §1.1 and transport the actual minimizer to that transfer fiber.
All matrices have the stated arbitrary state, input, and output dimensions.
-/

namespace KempfNess.Realization

open Matrix

theorem rationalTransfer_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : (gauge g v).rationalTransfer = v.rationalTransfer :=
  (rationalTransfer_eq_iff_markov_eq (gauge g v) v).mpr (markov_gauge v g)

theorem minimal_of_rationalTransfer_eq {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Minimal) (h : v.rationalTransfer = w.rationalTransfer) : w.Minimal :=
  minimal_of_markov_eq v w hv ((rationalTransfer_eq_iff_markov_eq v w).mp h)

theorem existsUnique_gauge_of_rationalTransfer_eq {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : v.rationalTransfer = w.rationalTransfer) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ, gauge g v = w :=
  existsUnique_gauge_of_minimal_markov_eq v w hv ((rationalTransfer_eq_iff_markov_eq v w).mp h)

theorem rationalTransfer_eq_iff_existsUnique_gauge {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) :
    v.rationalTransfer = w.rationalTransfer ↔
      ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ, gauge g v = w := by
  constructor
  · exact existsUnique_gauge_of_rationalTransfer_eq v w hv
  · rintro ⟨g, hg, _⟩
    rw [← hg, rationalTransfer_gauge]

theorem mem_orbitSet_iff_rationalTransfer_eq {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) :
    w.coordinates ∈ orbitSet v ↔ v.rationalTransfer = w.rationalTransfer := by
  rw [mem_orbitSet_iff_markov_eq v w hv, rationalTransfer_eq_iff_markov_eq]

theorem rational_transfer_fiber_exists_balanced_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃ w : KempfNess.Realization n m p,
      w.Minimal ∧ v.rationalTransfer = w.rationalTransfer ∧ w.MomentZero ∧
        ∀ u : KempfNess.Realization n m p,
          v.rationalTransfer = u.rationalTransfer → w.energy ≤ u.energy := by
  obtain ⟨w, hw, hd, hmu, hmin⟩ := minimal_markov_fiber_exists_balanced_minimum v hv
  refine ⟨w, hw, (rationalTransfer_eq_iff_markov_eq v w).mpr hd, hmu, ?_⟩
  intro u hu
  exact hmin u ((rationalTransfer_eq_iff_markov_eq v u).mp hu)

theorem offSpectrum_of_isResolvent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (R : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) : v.OffSpectrum z := by
  intro hz
  have h := congrArg Matrix.det hR.1
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h
  exact zero_ne_one h

theorem rationalTransfer_eval_resolvent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : ℂ) (R : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    v.rationalTransfer.map (RatFunc.eval (RingHom.id ℂ) z) = v.transferAt R := by
  have hz := offSpectrum_of_isResolvent v z R hR
  rw [rationalTransfer_eval v z hz, transfer_eq_of_resolvent v z hz R hR]

theorem gauge_rationalTransfer_constant {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (X : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (I : Set ℝ) (hI : Convex ℝ I)
    (hA : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).A i j)
      (((v t).orbitTangent (X t)).A i j) t)
    (hB : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).B i j)
      (((v t).orbitTangent (X t)).B i j) t)
    (hC : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).C i j)
      (((v t).orbitTangent (X t)).C i j) t)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
    (v a).rationalTransfer = (v b).rationalTransfer :=
  (rationalTransfer_eq_iff_markov_eq (v a) (v b)).mpr
    (fun k => gauge_markov_constant v X I hI hA hB hC k a b ha hb)

end KempfNess.Realization
