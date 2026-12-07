import KempfNess.DualBalance
import KempfNess.BalancedDimension
import Mathlib.Tactic

/-!
# The actual real orbit operator on skew-Hermitian matrices

Reference notes Theorem 4.2 and Corollary 8.7. The restriction and its determinant are explicit.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def skewOrbitOperator {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) : KempfNess.SkewHermitianMatrix n →ₗ[ℝ] KempfNess.SkewHermitianMatrix n where
  toFun X := ⟨v.orbitOperator X, orbitOperator_preserves_skewHermitian v hv X X.property⟩
  map_add' X Y := by
    apply Subtype.ext
    exact ((orbitOperatorLinearMap v).restrictScalars ℝ).map_add X Y
  map_smul' a X := by
    apply Subtype.ext
    exact ((orbitOperatorLinearMap v).restrictScalars ℝ).map_smul a X

theorem skewOrbitOperator_dual {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) :
    skewOrbitOperator v.dual ((momentZero_dual_iff v).mpr hv) = skewOrbitOperator v hv := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  exact orbitOperator_dual_eq v hv X

theorem skewOrbitOperator_det_dual {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) :
    LinearMap.det (skewOrbitOperator v.dual ((momentZero_dual_iff v).mpr hv)) =
      LinearMap.det (skewOrbitOperator v hv) :=
  congrArg LinearMap.det (skewOrbitOperator_dual v hv)

theorem skewOrbitOperator_injective {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (hc : v.Controllable) : Function.Injective (skewOrbitOperator v hv) := by
  intro X Y h
  apply Subtype.ext
  exact orbitOperator_injective v hc (congrArg Subtype.val h)

theorem skewOrbitOperator_det_ne_zero {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (hc : v.Controllable) : LinearMap.det (skewOrbitOperator v hv) ≠ 0 := by
  intro h
  have hr := LinearMap.range_lt_top_of_det_eq_zero h
  have he : LinearMap.range (skewOrbitOperator v hv) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (skewOrbitOperator_injective v hv hc))
  rw [he] at hr
  exact lt_irrefl _ hr

end KempfNess.Realization
