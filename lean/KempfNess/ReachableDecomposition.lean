import KempfNess.ReachableCompression
import KempfNess.RationalMarkov

/-! Transfer preservation across unequal state dimensions and exact autonomous reconstruction. -/

namespace KempfNess.Realization

open Matrix
open scoped PowerSeries LaurentSeries

theorem markovSeries_eq_iff_any_state_dimension {n r m p : ℕ}
    (v : KempfNess.Realization n m p) (w : KempfNess.Realization r m p) :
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

theorem rationalTransfer_eq_iff_any_state_dimension {n r m p : ℕ}
    (v : KempfNess.Realization n m p) (w : KempfNess.Realization r m p) :
    v.rationalTransfer = w.rationalTransfer ↔ ∀ k, v.markov k = w.markov k := by
  constructor
  · intro h
    apply (markovSeries_eq_iff_any_state_dimension v w).mp
    have he := congrArg (fun M : Matrix (Fin p) (Fin m) (RatFunc ℂ) =>
      M.map rationalInfinityHom) h
    change v.rationalTransfer.map rationalInfinityHom = w.rationalTransfer.map rationalInfinityHom at he
    rw [rationalTransfer_infinity, rationalTransfer_infinity] at he
    apply Matrix.ext
    intro i j
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    have hij := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he
    exact mul_left_cancel₀ laurent_variable_ne_zero hij
  · intro h
    have hs := (markovSeries_eq_iff_any_state_dimension v w).mpr h
    have he : v.rationalTransfer.map rationalInfinityHom = w.rationalTransfer.map rationalInfinityHom := by
      rw [rationalTransfer_infinity, rationalTransfer_infinity, hs]
    apply Matrix.ext
    intro i j
    apply rationalInfinityHom_injective
    exact congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M i j) he

theorem reachableCompression_rationalTransfer {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.reachableCompression.rationalTransfer = v.rationalTransfer :=
  (rationalTransfer_eq_iff_any_state_dimension _ _).mpr (reachableCompression_markov v hv)

noncomputable def reachableAutonomous {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 - subspaceProjection v.euclideanReachable) * v.A *
    (1 - subspaceProjection v.euclideanReachable)

theorem reachableAutonomous_normal {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.reachableAutonomous * v.reachableAutonomousᴴ =
      v.reachableAutonomousᴴ * v.reachableAutonomous :=
  (balanced_reachable_complement_normal v hv).2.2

theorem reachableCompression_reconstruct {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.A = subspaceFrame v.euclideanReachable * v.reachableCompression.A *
        (subspaceFrame v.euclideanReachable)ᴴ + v.reachableAutonomous ∧
      subspaceFrame v.euclideanReachable * v.reachableCompression.B = v.B ∧
      v.reachableCompression.C * (subspaceFrame v.euclideanReachable)ᴴ = v.C := by
  let P := subspaceProjection v.euclideanReachable
  have hPP : P * P = P := subspaceProjection_idempotent _
  obtain ⟨hPA, hCP⟩ := balanced_reachable_projection_reduces v hv
  change P * v.A = v.A * P at hPA
  have hPAP : P * v.A * P = P * v.A := by
    rw [Matrix.mul_assoc, ← hPA, ← Matrix.mul_assoc, hPP]
  have hs : v.A = P * v.A * P + (1 - P) * v.A * (1 - P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPAP, ← hPA]
    abel
  refine ⟨?_, reachableCompression_input v, ?_⟩
  · rw [hs]
    congr 1
    change P * v.A * P = subspaceFrame v.euclideanReachable *
      ((subspaceFrame v.euclideanReachable)ᴴ * v.A * subspaceFrame v.euclideanReachable) *
      (subspaceFrame v.euclideanReachable)ᴴ
    dsimp only [P]
    rw [← subspaceFrame_projection]
    simp only [Matrix.mul_assoc]
  · change (v.C * subspaceFrame v.euclideanReachable) * (subspaceFrame v.euclideanReachable)ᴴ = _
    rw [Matrix.mul_assoc, subspaceFrame_projection]
    exact hCP

theorem reachableAutonomous_annihilates_frame {n m p : ℕ}
    (v : KempfNess.Realization n m p) :
    v.reachableAutonomous * subspaceFrame v.euclideanReachable = 0 ∧
      (subspaceFrame v.euclideanReachable)ᴴ * v.reachableAutonomous = 0 := by
  have hQ : (1 - subspaceProjection v.euclideanReachable) * subspaceFrame v.euclideanReachable = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, subspaceProjection_mul_subspaceFrame, sub_self]
  have hQ' : (subspaceFrame v.euclideanReachable)ᴴ * (1 - subspaceProjection v.euclideanReachable) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, subspaceFrame_conjTranspose_mul_projection, sub_self]
  constructor
  · change ((1 - subspaceProjection v.euclideanReachable) * v.A *
      (1 - subspaceProjection v.euclideanReachable)) * subspaceFrame v.euclideanReachable = 0
    rw [Matrix.mul_assoc, hQ, Matrix.mul_zero]
  · change (subspaceFrame v.euclideanReachable)ᴴ *
      ((1 - subspaceProjection v.euclideanReachable) * v.A * (1 - subspaceProjection v.euclideanReachable)) = 0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ', Matrix.zero_mul, Matrix.zero_mul]

theorem reachableOrder_le {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Module.finrank ℂ v.euclideanReachable ≤ n := by
  simpa using Submodule.finrank_le v.euclideanReachable

end KempfNess.Realization
