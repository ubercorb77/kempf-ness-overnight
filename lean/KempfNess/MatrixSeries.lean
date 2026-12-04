import KempfNess.Markov
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The formal resolvent series and its Markov coefficients

All identities here are formal power-series identities. No convergence radius,
numerical approximation, or unproved expansion of a resolvent is used.
-/

namespace KempfNess

open Matrix
open scoped PowerSeries

noncomputable def stateSeries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ⟦X⟧ :=
  fun i j => PowerSeries.mk (fun k => (A ^ k) i j)

theorem stateSeries_coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (stateSeries A).map (PowerSeries.coeff ℂ k) = A ^ k := by
  ext i j : 2
  change PowerSeries.coeff ℂ k (PowerSeries.mk (fun r => (A ^ r) i j)) = (A ^ k) i j
  exact PowerSeries.coeff_mk k _

theorem coeff_constant_matrix_mul {n m p : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (S : Matrix (Fin m) (Fin p) ℂ⟦X⟧) (k : ℕ) :
    (M.map (PowerSeries.C ℂ) * S).map (PowerSeries.coeff ℂ k) =
      M * S.map (PowerSeries.coeff ℂ k) := by
  ext i j : 2
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_C_mul]

theorem coeff_matrix_mul_constant {n m p : ℕ} (S : Matrix (Fin n) (Fin m) ℂ⟦X⟧)
    (M : Matrix (Fin m) (Fin p) ℂ) (k : ℕ) :
    (S * M.map (PowerSeries.C ℂ)).map (PowerSeries.coeff ℂ k) =
      S.map (PowerSeries.coeff ℂ k) * M := by
  ext i j : 2
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul_C]

theorem stateSeries_resolvent_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (1 - (PowerSeries.X : ℂ⟦X⟧) • A.map (PowerSeries.C ℂ)) * stateSeries A = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
      by_cases hij : i = j <;>
        simp [stateSeries, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, hij]
  | succ k =>
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
        (coeff_constant_matrix_mul A (stateSeries A) k)
      simp only [stateSeries_coeff, Matrix.map_apply] at h
      simp only [Matrix.sub_apply, map_sub, Matrix.smul_apply, smul_eq_mul,
        PowerSeries.coeff_succ_X_mul]
      rw [show PowerSeries.coeff ℂ (k + 1) (stateSeries A i j) = (A ^ (k + 1)) i j from
        PowerSeries.coeff_mk _ _, h, ← pow_succ']
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, PowerSeries.coeff_one]

namespace Realization

noncomputable def markovSeries {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix (Fin p) (Fin m) ℂ⟦X⟧ :=
  v.C.map (PowerSeries.C ℂ) * stateSeries v.A * v.B.map (PowerSeries.C ℂ)

theorem markovSeries_coeff {n m p : ℕ} (v : KempfNess.Realization n m p) (k : ℕ) :
    v.markovSeries.map (PowerSeries.coeff ℂ k) = v.markov k := by
  rw [markovSeries, coeff_matrix_mul_constant, coeff_constant_matrix_mul, stateSeries_coeff]
  rfl

theorem markovSeries_eq_iff {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.markovSeries = w.markovSeries ↔ ∀ k, v.markov k = w.markov k := by
  constructor
  · intro h k
    rw [← markovSeries_coeff, h, markovSeries_coeff]
  · intro h
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro k
    have he := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M i j) (h k)
    simpa only [← markovSeries_coeff, Matrix.map_apply] using he

end Realization
end KempfNess
