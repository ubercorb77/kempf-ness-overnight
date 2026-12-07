import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! Explicit nodal weights, their moments and the one-dimensional truncated Vandermonde kernel. -/

namespace KempfNess.Escape
open Matrix Polynomial

theorem lagrange_top_coefficient {K : Type*} [Field K] {n : ℕ}
    (u : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (Lagrange.basis Finset.univ u i).coeff n = Lagrange.nodalWeight Finset.univ u i := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i), Polynomial.coeff_C_mul]
  have hd : (Lagrange.nodal (Finset.univ.erase i) u).natDegree = n := by
    simp [Lagrange.natDegree_nodal]
  have hc := (Lagrange.nodal_monic (s := Finset.univ.erase i) (v := u)).coeff_natDegree
  rw [hd] at hc
  rw [hc, mul_one]

theorem nodal_weight_moment {K : Type*} [Field K] {n : ℕ}
    (u : Fin (n + 1) → K) (hu : Function.Injective u) (k : ℕ) (hk : k ≤ n) :
    (∑ i, u i ^ k * Lagrange.nodalWeight Finset.univ u i) = if k = n then 1 else 0 := by
  have hd : ((X : K[X]) ^ k).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    simpa using (show (k : WithBot ℕ) < (n + 1 : ℕ) from by exact_mod_cast Nat.lt_succ_of_le hk)
  have h := congrArg (fun p : K[X] => p.coeff n)
    (Lagrange.eq_interpolate (s := Finset.univ) hu.injOn hd)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
    Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, lagrange_top_coefficient,
    Polynomial.coeff_X_pow, eq_comm] using h.symm

theorem nodal_weight_denominator {K : Type*} [Field K] {n : ℕ}
    (u : Fin (n + 1) → K) (i : Fin (n + 1)) :
    Lagrange.nodalWeight Finset.univ u i =
      1 / ∏ j ∈ Finset.univ.erase i, (u i - u j) := by
  simp [Lagrange.nodalWeight, Finset.prod_inv_distrib]

theorem truncated_vandermonde_kernel {K : Type*} [Field K] {n : ℕ}
    (u : Fin (n + 1) → K) (hu : Function.Injective u) (a : Fin (n + 1) → K)
    (ha : ∀ k : ℕ, k < n → ∑ i, u i ^ k * a i = 0) :
    a = fun i => (∑ j, u j ^ n * a j) * Lagrange.nodalWeight Finset.univ u i := by
  let t : K := ∑ j, u j ^ n * a j
  have hunit : IsUnit (Matrix.vandermonde u)ᵀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hu)
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  ext k
  change (∑ i, u i ^ k.val * a i) =
    ∑ i, u i ^ k.val * (t * Lagrange.nodalWeight Finset.univ u i)
  simp_rw [mul_left_comm (u _ ^ k.val) t _, ← Finset.mul_sum]
  rw [nodal_weight_moment u hu k.val (by omega)]
  by_cases hk : k.val = n
  · simp [hk, t]
  · simp [hk, ha k.val (by omega)]

end KempfNess.Escape
