import KempfNess.MinimalOpen
import KempfNess.MinimalDuality
import KempfNess.RationalTransfer
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The pole-residue realization in the source gauge B=(1,1)^T.
Distinct poles and nonzero residues imply minimality by two explicit reachability
determinants. The rational transfer is exactly r1/(X-l1)+r2/(X-l2).
-/

namespace KempfNess.OrderTwo

open Matrix Realization

noncomputable def canonical (l₁ l₂ r₁ r₂ : ℂ) : KempfNess.Realization 2 1 1 where
  A := Matrix.diagonal ![l₁, l₂]
  B := !![1; 1]
  C := !![r₁, r₂]

noncomputable def reachTwo : Fin 2 → (ℕ × Fin 1) →₀ ℂ :=
  ![Finsupp.single (0, 0) 1, Finsupp.single (1, 0) 1]

theorem canonical_reach_det (l₁ l₂ r₁ r₂ : ℂ) :
    ((canonical l₁ l₂ r₁ r₂).reachFrame reachTwo).det = l₂ - l₁ := by
  norm_num [Matrix.det_fin_two, reachFrame, reachTwo, reachMap_single,
    reachableColumn, canonical, Matrix.mul_apply, Fin.sum_univ_two]

theorem canonical_transpose_reach_det (l₁ l₂ r₁ r₂ : ℂ) :
    ((Realization.transpose (canonical l₁ l₂ r₁ r₂)).reachFrame reachTwo).det =
      r₁ * r₂ * (l₂ - l₁) := by
  norm_num [Matrix.det_fin_two, reachFrame, reachTwo, reachMap_single,
    reachableColumn, canonical, Realization.transpose, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem canonical_minimal (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) : (canonical l₁ l₂ r₁ r₂).Minimal := by
  constructor
  · apply controllable_of_reachFrame_det_ne_zero _ reachTwo
    rw [canonical_reach_det]
    exact sub_ne_zero.mpr hl.symm
  · apply (observable_iff_transpose_controllable _).mpr
    apply controllable_of_reachFrame_det_ne_zero _ reachTwo
    rw [canonical_transpose_reach_det]
    exact mul_ne_zero (mul_ne_zero hr₁ hr₂) (sub_ne_zero.mpr hl.symm)

theorem canonical_pencil (l₁ l₂ r₁ r₂ : ℂ) :
    rationalPencil (canonical l₁ l₂ r₁ r₂).A =
      Matrix.diagonal ![(RatFunc.X - RatFunc.C l₁ : RatFunc ℂ),
        RatFunc.X - RatFunc.C l₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rationalPencil, canonical, Matrix.scalar_apply]

theorem canonical_transfer (l₁ l₂ r₁ r₂ : ℂ) :
    (canonical l₁ l₂ r₁ r₂).rationalTransfer 0 0 =
      RatFunc.C r₁ / (RatFunc.X - RatFunc.C l₁) +
      RatFunc.C r₂ / (RatFunc.X - RatFunc.C l₂) := by
  have hn := (isUnit_iff_ne_zero).mp
    (rationalPencil_det_isUnit (canonical l₁ l₂ r₁ r₂).A)
  rw [canonical_pencil, Matrix.det_diagonal] at hn
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hn
  have hi : (rationalPencil (canonical l₁ l₂ r₁ r₂).A)⁻¹ =
      Matrix.diagonal ![(RatFunc.X - RatFunc.C l₁)⁻¹,
        (RatFunc.X - RatFunc.C l₂)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [canonical_pencil]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn]
  unfold rationalTransfer
  rw [hi]
  simp [canonical, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

end KempfNess.OrderTwo
