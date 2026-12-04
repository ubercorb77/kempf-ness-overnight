import KempfNess.ReachVariation
import KempfNess.RationalMarkov

/-!
# Formal series for the actual Markov variation

The state-variation series is proved to equal `t S E S` by its resolvent
identity. Its coefficients are the already defined power variations. This
avoids both convergence assumptions and unchecked formal differentiation.
-/

namespace KempfNess

open Matrix
open scoped PowerSeries

theorem matrix_map_smul {R S α β : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (a : R) (M : Matrix α β R) : (a • M).map f = f a • M.map f := by
  ext i j
  exact f.map_mul a (M i j)

noncomputable def stateVariationSeries {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ⟦X⟧ :=
  fun i j => PowerSeries.mk (fun k => powerVariation A E k i j)

theorem stateVariationSeries_coeff {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (stateVariationSeries A E).map (PowerSeries.coeff ℂ k) = powerVariation A E k := by
  ext i j : 2
  change PowerSeries.coeff ℂ k (PowerSeries.mk (fun r => powerVariation A E r i j)) =
    powerVariation A E k i j
  exact PowerSeries.coeff_mk k _

theorem stateVariationSeries_resolvent_identity {n : ℕ}
    (A E : Matrix (Fin n) (Fin n) ℂ) :
    (1 - (PowerSeries.X : ℂ⟦X⟧) • A.map (PowerSeries.C ℂ)) * stateVariationSeries A E =
      (PowerSeries.X : ℂ⟦X⟧) • (E.map (PowerSeries.C ℂ) * stateSeries A) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
      simp [stateVariationSeries, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  | succ k =>
      have hA := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
        (coeff_constant_matrix_mul A (stateVariationSeries A E) k)
      have hE := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
        (coeff_constant_matrix_mul E (stateSeries A) k)
      simp only [stateVariationSeries_coeff, stateSeries_coeff, Matrix.map_apply] at hA hE
      simp only [Matrix.sub_apply, map_sub, Matrix.smul_apply, smul_eq_mul,
        PowerSeries.coeff_succ_X_mul]
      rw [show PowerSeries.coeff ℂ (k + 1) (stateVariationSeries A E i j) =
        powerVariation A E (k + 1) i j from PowerSeries.coeff_mk _ _, hA, hE,
        powerVariation_succ_left]
      simp only [Matrix.add_apply, add_sub_cancel_right]

theorem stateVariationSeries_eq_resolvent_product {n : ℕ}
    (A E : Matrix (Fin n) (Fin n) ℂ) :
    stateVariationSeries A E =
      (PowerSeries.X : ℂ⟦X⟧) • (stateSeries A * E.map (PowerSeries.C ℂ) * stateSeries A) := by
  have hSP : stateSeries A * (1 - (PowerSeries.X : ℂ⟦X⟧) • A.map (PowerSeries.C ℂ)) = 1 :=
    Matrix.mul_eq_one_comm.mp (stateSeries_resolvent_identity A)
  calc
    _ = stateSeries A * ((1 - (PowerSeries.X : ℂ⟦X⟧) • A.map (PowerSeries.C ℂ)) *
        stateVariationSeries A E) := by rw [← Matrix.mul_assoc, hSP, Matrix.one_mul]
    _ = stateSeries A * ((PowerSeries.X : ℂ⟦X⟧) • (E.map (PowerSeries.C ℂ) * stateSeries A)) := by
      rw [stateVariationSeries_resolvent_identity]
    _ = _ := by rw [Matrix.mul_smul, Matrix.mul_assoc]

namespace Realization

noncomputable def markovVariationSeries {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    Matrix (Fin p) (Fin m) ℂ⟦X⟧ :=
  w.C.map (PowerSeries.C ℂ) * stateSeries v.A * v.B.map (PowerSeries.C ℂ) +
    v.C.map (PowerSeries.C ℂ) * stateVariationSeries v.A w.A * v.B.map (PowerSeries.C ℂ) +
    v.C.map (PowerSeries.C ℂ) * stateSeries v.A * w.B.map (PowerSeries.C ℂ)

theorem markovVariationSeries_coeff {n m p : ℕ} (v w : KempfNess.Realization n m p) (k : ℕ) :
    (v.markovVariationSeries w).map (PowerSeries.coeff ℂ k) = v.markovVariation w k := by
  rw [markovVariationSeries]
  simp only [Matrix.map_add (PowerSeries.coeff ℂ k) (map_add _),
    coeff_matrix_mul_constant, coeff_constant_matrix_mul,
    stateSeries_coeff, stateVariationSeries_coeff]
  rfl

theorem markovVariationSeries_zero_iff {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.markovVariationSeries w = 0 ↔ ∀ k, v.markovVariation w k = 0 := by
  constructor
  · intro h k
    rw [← markovVariationSeries_coeff, h, Matrix.map_zero _ (map_zero _)]
  · intro h
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro k
    have he := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M i j) (h k)
    simpa only [← markovVariationSeries_coeff, Matrix.map_apply, Matrix.zero_apply, map_zero] using he

theorem markovVariationSeries_eq_iff {n m p : ℕ} (v w z : KempfNess.Realization n m p) :
    v.markovVariationSeries w = v.markovVariationSeries z ↔
      ∀ k, v.markovVariation w k = v.markovVariation z k := by
  constructor
  · intro h k
    rw [← markovVariationSeries_coeff, ← markovVariationSeries_coeff, h]
  · intro h
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro k
    have he := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M i j) (h k)
    simpa only [← markovVariationSeries_coeff, Matrix.map_apply] using he

end Realization
end KempfNess
