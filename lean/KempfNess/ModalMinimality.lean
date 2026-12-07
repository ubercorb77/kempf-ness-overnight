import KempfNess.MinimalDuality
import KempfNess.ConformalEnergy
import Mathlib.LinearAlgebra.Lagrange

/-! Distinct diagonal poles and nonzero modal residues imply minimality by Lagrange interpolation. -/

namespace KempfNess.Realization

open Matrix Polynomial

theorem diagonal_reachableColumn {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (k : ℕ) (a : Fin m) (i : Fin n) :
    v.reachableColumn (k, a) i = l i ^ k * v.B i a := by
  change (v.A ^ k * v.B) i a = _
  rw [hA, Matrix.diagonal_pow, Matrix.diagonal_mul]
  rfl

theorem diagonal_polynomial_reachable_mem {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (q : ℂ[X]) (a : Fin m) :
    (fun i => q.eval (l i) * v.B i a) ∈ Submodule.span ℂ (Set.range v.reachableColumn) := by
  let S := Submodule.span ℂ (Set.range v.reachableColumn)
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simpa only [Polynomial.eval_add, add_mul, Pi.add_apply] using S.add_mem hq hr
  | monomial k c =>
    have hm := S.smul_mem c (Submodule.subset_span (Set.mem_range_self (k, a)))
    have he : (fun i => (Polynomial.monomial k c).eval (l i) * v.B i a) =
        c • v.reachableColumn (k, a) := by
      funext i
      simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul,
        diagonal_reachableColumn v l hA, mul_assoc]
    rw [he]
    exact hm

theorem diagonal_controllable_of_nonzero_rows {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hl : Function.Injective l)
    (hB : ∀ i, ∃ a, v.B i a ≠ 0) : v.Controllable := by
  classical
  let S := Submodule.span ℂ (Set.range v.reachableColumn)
  have hs : ∀ i : Fin n, (Pi.single i (1 : ℂ) : Fin n → ℂ) ∈ S := by
    intro i
    obtain ⟨a, ha⟩ := hB i
    have hq := diagonal_polynomial_reachable_mem v l hA (Lagrange.basis Finset.univ l i) a
    have hm := S.smul_mem (v.B i a)⁻¹ hq
    have he : (v.B i a)⁻¹ • (fun k => (Lagrange.basis Finset.univ l i).eval (l k) * v.B k a) =
        (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
      funext k
      by_cases hk : i = k
      · subst k
        simp [Lagrange.eval_basis_self hl.injOn (Finset.mem_univ i), ha]
      · simp [Lagrange.eval_basis_of_ne hk (Finset.mem_univ k), hk]
    rw [he] at hm
    exact hm
  change S = ⊤
  apply top_unique
  intro x _
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro i _
  have he : (Pi.single i (x i) : Fin n → ℂ) = x i • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    ext k
    by_cases hk : k = i <;> simp [Pi.single_apply, hk]
  rw [he]
  exact S.smul_mem (x i) (hs i)

theorem diagonal_minimal_of_nonzero_ports {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hl : Function.Injective l)
    (hB : ∀ i, ∃ a, v.B i a ≠ 0) (hC : ∀ i, ∃ b, v.C b i ≠ 0) : v.Minimal := by
  refine ⟨diagonal_controllable_of_nonzero_rows v l hA hl hB,
    (observable_iff_transpose_controllable v).mpr ?_⟩
  apply diagonal_controllable_of_nonzero_rows v.transpose l ?_ hl hC
  change v.Aᵀ = Matrix.diagonal l
  rw [hA, Matrix.diagonal_transpose]

theorem diagonal_minimal_of_nonzero_residues {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hl : Function.Injective l)
    (hR : ∀ i, Conformal.modalResidue v i ≠ 0) : v.Minimal := by
  classical
  apply diagonal_minimal_of_nonzero_ports v l hA hl
  · intro i
    by_contra h
    push_neg at h
    apply hR i
    ext a b
    simp only [Conformal.modalResidue, h, mul_zero, Matrix.zero_apply]
  · intro i
    by_contra h
    push_neg at h
    apply hR i
    ext a b
    simp only [Conformal.modalResidue, h, zero_mul, Matrix.zero_apply]

end KempfNess.Realization
