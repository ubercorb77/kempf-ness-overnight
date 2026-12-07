import KempfNess.EscapeVandermonde
import Mathlib.Data.Complex.Basic

/-! The two-dimensional truncated Vandermonde kernel forces every column cross product to vanish at five nodes. -/

namespace KempfNess.Escape
open Matrix Polynomial

theorem truncated_vandermonde_kernel_two {K : Type*} [Field K] {n : ℕ}
    (u : Fin (n+2) → K) (hu : Function.Injective u) (a : Fin (n+2) → K)
    (ha : ∀ k : ℕ, k < n → ∑ i, u i ^ k * a i = 0) :
    ∃ c d : K, ∀ i, a i = (c * u i + d) * Lagrange.nodalWeight Finset.univ u i := by
  let c : K := ∑ i, u i ^ n * a i
  let b : Fin (n+2) → K := fun i => a i - c * (u i * Lagrange.nodalWeight Finset.univ u i)
  have hb : ∀ k : ℕ, k < n+1 → ∑ i, u i ^ k * b i = 0 := by
    intro k hk
    simp only [b, mul_sub, Finset.sum_sub_distrib]
    have he : (∑ i, u i ^ k * (c * (u i * Lagrange.nodalWeight Finset.univ u i))) =
        c * ∑ i, u i ^ (k+1) * Lagrange.nodalWeight Finset.univ u i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [he, nodal_weight_moment u hu (k+1) (by omega)]
    by_cases hkn : k = n
    · simp [hkn,c]
    · simp [hkn, ha k (by omega)]
  have he := truncated_vandermonde_kernel u hu b hb
  refine ⟨c, ∑ j, u j ^ (n+1) * b j, ?_⟩
  intro i
  have hi := congrFun he i
  dsimp only [b] at hi ⊢
  linear_combination hi

theorem quadratic_zero_from_five_values {K : Type*} [Field K]
    (u : Fin 5 → K) (hu : Function.Injective u) (A B C : K)
    (hz : ∀ i, A * u i ^ 2 + B * u i + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  let p : K[X] := Polynomial.C A * X ^ 2 + Polynomial.C B * X + Polynomial.C C
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hu
    · intro i
      simpa [p] using hz i
    · have hd : p.natDegree ≤ 2 := by dsimp [p]; compute_degree
      simpa using (show p.natDegree < 5 by omega)
  have h0 := congrArg (fun p : K[X] => p.coeff 0) hp
  have h1 := congrArg (fun p : K[X] => p.coeff 1) hp
  have h2 := congrArg (fun p : K[X] => p.coeff 2) hp
  simpa [p] using And.intro h2 (And.intro h1 h0)

theorem five_node_cross_product_identity (u : Fin 5 → ℂ) (hu : Function.Injective u)
    (x y : Fin 5 → ℂ)
    (hxx : ∀ k : ℕ, k < 3 → ∑ i, u i ^ k * x i ^ 2 = 0)
    (hyy : ∀ k : ℕ, k < 3 → ∑ i, u i ^ k * y i ^ 2 = 0)
    (hxy : ∀ k : ℕ, k < 3 → ∑ i, u i ^ k * (x i * y i) = 0) :
    ∀ i j, x i * y j = y i * x j := by
  obtain ⟨a,b,hab⟩ := truncated_vandermonde_kernel_two u hu (fun i => x i ^ 2) hxx
  obtain ⟨c,d,hcd⟩ := truncated_vandermonde_kernel_two u hu (fun i => y i ^ 2) hyy
  obtain ⟨e,f,hef⟩ := truncated_vandermonde_kernel_two u hu (fun i => x i * y i) hxy
  have hvalues : ∀ i, (a*c-e^2) * u i ^ 2 + (a*d+b*c-2*e*f) * u i + (b*d-f^2) = 0 := by
    intro i
    have hw := Lagrange.nodalWeight_ne_zero hu.injOn (Finset.mem_univ i)
    have hz : ((a*c-e^2) * u i ^ 2 + (a*d+b*c-2*e*f) * u i + (b*d-f^2)) *
        Lagrange.nodalWeight Finset.univ u i ^ 2 = 0 := by
      calc
        _ = x i ^ 2 * y i ^ 2 - (x i * y i) ^ 2 := by rw [hab,hcd,hef]; ring
        _ = 0 := by ring
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 hw)
  obtain ⟨hA,hB,hC⟩ := quadratic_zero_from_five_values u hu _ _ _ hvalues
  intro i j
  apply sub_eq_zero.mp
  apply pow_eq_zero (n := 2)
  calc
    (x i * y j - y i * x j) ^ 2 =
        x i ^ 2 * y j ^ 2 + y i ^ 2 * x j ^ 2 - 2 * (x i * y i) * (x j * y j) := by ring
    _ = ((2*(a*c-e^2)) * u i * u j + (a*d+b*c-2*e*f) * (u i + u j) +
        2*(b*d-f^2)) * Lagrange.nodalWeight Finset.univ u i *
        Lagrange.nodalWeight Finset.univ u j := by rw [hab,hab,hcd,hcd,hef,hef]; ring
    _ = 0 := by rw [hA,hB,hC]; ring

end KempfNess.Escape
