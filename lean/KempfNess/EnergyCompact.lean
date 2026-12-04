import KempfNess.Energy
import KempfNess.OrbitTopology
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-!
# Compact sublevel sets of the actual Frobenius energy

The auxiliary ambient norm is the usual finite-product maximum norm. It has
the same product topology as the ambient matrix space. The source energy is
still the sum of squared Frobenius norms, and its coercive bound is proved
entry by entry, including empty state or port dimensions.
-/

namespace KempfNess

open Matrix
open scoped Matrix.Norms.Elementwise

theorem entry_norm_sq_le_frobenius_self_re {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) (j : Fin m) :
    ‖M i j‖ ^ 2 ≤ (frobenius M M).re := by
  rw [frobenius_self_re_norm]
  exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖M i k‖) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg ‖M k l‖))
      (Finset.mem_univ i))

theorem matrix_norm_le_frobenius_self_re_add_one {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℂ) : ‖M‖ ≤ (frobenius M M).re + 1 := by
  have hr : 0 ≤ (frobenius M M).re + 1 := by
    linarith [frobenius_self_re_nonneg M]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro j
  have h := entry_norm_sq_le_frobenius_self_re M i j
  nlinarith [sq_nonneg (‖M i j‖ - 1)]

namespace Realization

noncomputable def energyCoordinates {n m p : ℕ} (x : Ambient n m p) : ℝ :=
  ((coordinateEquiv n m p).symm x).energy

theorem continuous_energyCoordinates (n m p : ℕ) :
    Continuous (@energyCoordinates n m p) := by
  change Continuous (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).energy)
  simp only [energy_eq_sum_norm_sq]
  change Continuous (fun x : Ambient n m p =>
    (∑ i, ∑ j, ‖x.1 i j‖ ^ 2) + (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) +
      (∑ i, ∑ j, ‖x.2.2 i j‖ ^ 2))
  fun_prop

theorem coordinates_norm_le_energy_add_one {n m p : ℕ}
    (v : KempfNess.Realization n m p) : ‖v.coordinates‖ ≤ v.energy + 1 := by
  have ha := matrix_norm_le_frobenius_self_re_add_one v.A
  have hb := matrix_norm_le_frobenius_self_re_add_one v.B
  have hc := matrix_norm_le_frobenius_self_re_add_one v.C
  have hna := frobenius_self_re_nonneg v.A
  have hnb := frobenius_self_re_nonneg v.B
  have hnc := frobenius_self_re_nonneg v.C
  simp only [energy, frobenius, Complex.add_re]
  change ‖(v.A, v.B, v.C)‖ ≤ _
  rw [norm_prod_le_iff, norm_prod_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem energy_sublevel_isCompact (n m p : ℕ) (c : ℝ) :
    IsCompact {x : Ambient n m p | energyCoordinates x ≤ c} := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_le (continuous_energyCoordinates n m p) continuous_const, ?_⟩
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨c + 1, ?_⟩
  intro x hx
  have h := coordinates_norm_le_energy_add_one ((coordinateEquiv n m p).symm x)
  change ‖x‖ ≤ energyCoordinates x + 1 at h
  exact h.trans (add_le_add_right hx 1)

end Realization
end KempfNess
