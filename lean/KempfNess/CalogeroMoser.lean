import KempfNess.Symmetric
import Mathlib.Tactic.FieldSimp

/-!
# Forward Calogero–Moser construction

Source: `RESULTS.md:130-134`. The conclusion is moment-map vanishing, for all
dimensions. Minimality, chart coverage and uniqueness remain separate claims.
-/

namespace KempfNess

open Matrix

noncomputable def cmY {n : ℕ} (x y u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then y i else (v i * u j - u i * v j) / (x i - x j)

theorem cm_commutator {n : ℕ} (x y u v : Fin n → ℝ)
    (hx : Function.Injective x) :
    diagonal x * cmY x y u v - cmY x y u v * diagonal x =
      fun i j => v i * u j - u i * v j := by
  ext i j
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  by_cases hij : i = j
  · subst j
    simp [cmY, mul_comm]
  · have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx h))
    simp only [cmY, if_neg hij]
    field_simp
    ring

theorem cm_symmetric {n : ℕ} (x y u v : Fin n → ℝ) :
    (cmY x y u v)ᵀ = cmY x y u v := by
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [cmY, if_neg hij, if_neg (Ne.symm hij)]
    calc
      (v j * u i - u j * v i) / (x j - x i) =
          (-(v i * u j - u i * v j)) / (-(x i - x j)) := by
        congr 1 <;> ring
      _ = _ := neg_div_neg_eq _ _

def column {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ := fun i _ => u i

@[simp] theorem column_outer {n : ℕ} (u v : Fin n → ℝ) :
    column u * (column v)ᵀ = fun i j => u i * v j := by
  ext i j
  simp [column, Matrix.mul_apply]

noncomputable def cmRealization {n : ℕ} (x y u v : Fin n → ℝ) : Realization n 1 1 :=
  realSymmetricSystem (diagonal x) (cmY x y u v) (column u) (column v)

theorem cmRealization_transpose {n : ℕ} (x y u v : Fin n → ℝ) :
    (cmRealization x y u v).transpose = cmRealization x y u v :=
  realSymmetricSystem_transpose _ _ _ _ (Matrix.diagonal_transpose x)
    (cm_symmetric x y u v)

theorem cm_momentZero {n : ℕ} (x y u v : Fin n → ℝ)
    (hx : Function.Injective x) : (cmRealization x y u v).MomentZero := by
  rw [cmRealization, realSymmetricSystem_momentZero_iff _ _ _ _
    (Matrix.diagonal_transpose x) (cm_symmetric x y u v)]
  simpa only [column_outer] using cm_commutator x y u v hx

/-- In the fixed diagonal chart, the commutator equation determines every
off-diagonal entry. This does not assert global unitary chart coverage. -/
theorem cmY_unique {n : ℕ} (x y u v : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hx : Function.Injective x)
    (hdiag : ∀ i, Y i i = y i)
    (hcomm : diagonal x * Y - Y * diagonal x =
      fun i j => v i * u j - u i * v j) : Y = cmY x y u v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [cmY, hdiag]
  · have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx h))
    have he := congrFun (congrFun hcomm i) j
    simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal] at he
    simp only [cmY, if_neg hij]
    apply (eq_div_iff hgap).2
    nlinarith [he]

end KempfNess
