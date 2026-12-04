import KempfNess.Symmetric
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Rank bounds for the symmetric commutator equation

The bound is `2m` for reciprocal `m`-port systems and specializes to two in SISO.
It is an upper bound; zero port data need not have rank exactly two.
-/

namespace KempfNess

open Matrix

theorem outer_difference_rank_le {n m : ℕ}
    (U V : Matrix (Fin n) (Fin m) ℝ) : (V * Uᵀ - U * Vᵀ).rank ≤ 2 * m := by
  have he : V * Uᵀ - U * Vᵀ =
      Matrix.fromCols V U * Matrix.fromRows Uᵀ (-Vᵀ) := by
    simp [Matrix.fromCols_mul_fromRows, Matrix.mul_neg, sub_eq_add_neg]
  rw [he]
  have h := (Matrix.rank_mul_le_left (Matrix.fromCols V U)
    (Matrix.fromRows Uᵀ (-Vᵀ))).trans (Matrix.rank_le_card_width (Matrix.fromCols V U))
  simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using h

theorem symmetric_commutator_rank_le {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin m) ℝ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (hmu : (realSymmetricSystem X Y U V).MomentZero) :
    (X * Y - Y * X).rank ≤ 2 * m := by
  rw [(realSymmetricSystem_momentZero_iff X Y U V hX hY).mp hmu]
  exact outer_difference_rank_le U V

theorem siso_commutator_rank_le_two {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin 1) ℝ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (hmu : (realSymmetricSystem X Y U V).MomentZero) :
    (X * Y - Y * X).rank ≤ 2 := by
  simpa using symmetric_commutator_rank_le X Y U V hX hY hmu

end KempfNess
