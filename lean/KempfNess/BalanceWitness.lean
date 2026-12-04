import KempfNess.BalanceUniqueness
import KempfNess.Dynamics

/-!
# Literal representatives are not unique

The one-state realizations `(0,1,1)` and `(0,-1,-1)` are distinct, minimal,
balanced, and have the same rational transfer. Thus the fiber uniqueness
statement requires unitary equivalence or a fixed positive gauge chart.
-/

namespace KempfNess.Realization

open Matrix

theorem scalar_balanced_minimal : (scalarSystem 1 1).Minimal := by
  constructor
  · apply top_unique
    intro x _
    have h : (scalarSystem 1 1).reachableColumn (0, 0) ∈
        Submodule.span ℂ (Set.range (scalarSystem 1 1).reachableColumn) :=
      Submodule.subset_span ⟨(0, 0), rfl⟩
    have hs := Submodule.smul_mem _ (x 0) h
    convert hs using 1
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi, reachableColumn, scalarSystem]
  · intro x hx
    have h := congrFun (hx 0) 0
    simp [scalarSystem, Matrix.mulVec, dotProduct] at h
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi, Pi.zero_apply] using h

theorem scalar_balanced_momentZero : (scalarSystem 1 1).MomentZero := by
  simp [MomentZero, scalarSystem_moment]
  rfl

theorem scalar_negative_gauge :
    gauge (-1 : (Matrix (Fin 1) (Fin 1) ℂ)ˣ) (scalarSystem 1 1) =
      scalarSystem (-1) (-1) := by
  simp [gauge, conjugate, scalarSystem]
  rfl

theorem scalar_balanced_representatives_distinct : scalarSystem 1 1 ≠ scalarSystem (-1) (-1) := by
  intro h
  have he := congrArg (fun v : KempfNess.Realization 1 1 1 => v.B 0 0) h
  norm_num [scalarSystem] at he

theorem distinct_balanced_minimal_same_transfer :
    ∃ v w : KempfNess.Realization 1 1 1,
      v.Minimal ∧ w.Minimal ∧ v.rationalTransfer = w.rationalTransfer ∧
      v.MomentZero ∧ w.MomentZero ∧ v ≠ w := by
  refine ⟨scalarSystem 1 1, scalarSystem (-1) (-1), scalar_balanced_minimal,
    ?_, ?_, scalar_balanced_momentZero, ?_, scalar_balanced_representatives_distinct⟩
  · rw [← scalar_negative_gauge]
    exact minimal_gauge _ scalar_balanced_minimal _
  · rw [← scalar_negative_gauge, rationalTransfer_gauge]
  · simp [MomentZero, scalarSystem_moment]
    rfl

theorem distinct_critical_minimal_same_transfer :
    ∃ v w : KempfNess.Realization 1 1 1,
      v.Minimal ∧ w.Minimal ∧ v.rationalTransfer = w.rationalTransfer ∧
      v.OrbitEnergyCritical ∧ w.OrbitEnergyCritical ∧ v ≠ w := by
  simpa only [← momentZero_iff_orbitEnergyCritical] using distinct_balanced_minimal_same_transfer

end KempfNess.Realization
