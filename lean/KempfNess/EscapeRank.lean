import KempfNess.EscapeVandermonde
import Mathlib.Data.Complex.Basic

/-! Native weighted matrix moments force an outer-product factorization through the Vandermonde kernel. -/

namespace KempfNess.Escape
open Matrix

theorem square_moment_kernel {n : ℕ} (u : Fin (n+1) → ℂ)
    (hu : Function.Injective u) (x : Fin (n+1) → ℂ) (hx : x ≠ 0)
    (hm : ∀ k : ℕ, k < n → ∑ i, u i ^ k * x i ^ 2 = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ i, x i ^ 2 = c * Lagrange.nodalWeight Finset.univ u i) ∧
      ∀ i, x i ≠ 0 := by
  let c : ℂ := ∑ j, u j ^ n * x j ^ 2
  have hs : ∀ i, x i ^ 2 = c * Lagrange.nodalWeight Finset.univ u i :=
    fun i => congrFun (truncated_vandermonde_kernel u hu (fun i => x i ^ 2) hm) i
  have hc : c ≠ 0 := by
    intro hc
    apply hx
    ext i
    apply pow_eq_zero (n := 2)
    simpa [hc] using hs i
  refine ⟨c, hc, hs, ?_⟩
  intro i hi
  have hw := Lagrange.nodalWeight_ne_zero hu.injOn (Finset.mem_univ i)
  exact mul_ne_zero hc hw (by simpa [hi] using (hs i).symm)

theorem diagonal_sandwich_entry {n m : ℕ} (u : Fin n → ℂ)
    (F : Matrix (Fin n) (Fin m) ℂ) (k : ℕ) (a b : Fin m) :
    (Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F) a b =
      ∑ i, u i ^ k * (F i a * F i b) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem isotropic_moments_outer_factor {n m : ℕ} (u : Fin (n+1) → ℂ)
    (hu : Function.Injective u) (F : Matrix (Fin (n+1)) (Fin m) ℂ) (hF : F ≠ 0)
    (hm : ∀ k : ℕ, k < n → Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0) :
    ∃ x : Fin (n+1) → ℂ, ∃ y : Fin m → ℂ,
      (∀ i, x i ≠ 0) ∧ y ≠ 0 ∧ F = Matrix.vecMulVec x y := by
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, F i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF (by ext i j; exact h i j)
  let x : Fin (n+1) → ℂ := fun i => F i j₀
  have hx : x ≠ 0 := fun h => hij (congrFun h i₀)
  have hs : ∀ k : ℕ, k < n → ∑ i, u i ^ k * x i ^ 2 = 0 := by
    intro k hk
    have h := congrArg (fun A => A j₀ j₀) (hm k hk)
    simpa only [diagonal_sandwich_entry, Matrix.zero_apply, x, pow_two] using h
  obtain ⟨c,hc,hcxi,hxi⟩ := square_moment_kernel u hu x hx hs
  let d : Fin m → ℂ := fun j => ∑ i, u i ^ n * (x i * F i j)
  have hd : ∀ i j, x i * F i j = d j * Lagrange.nodalWeight Finset.univ u i := by
    intro i j
    apply congrFun (truncated_vandermonde_kernel u hu (fun i => x i * F i j) ?_) i
    intro k hk
    have h := congrArg (fun A => A j₀ j) (hm k hk)
    simpa only [diagonal_sandwich_entry, Matrix.zero_apply, x] using h
  let y : Fin m → ℂ := fun j => d j / c
  have heq : F = Matrix.vecMulVec x y := by
    ext i j
    apply mul_left_cancel₀ (hxi i)
    change x i * F i j = x i * (x i * (d j / c))
    rw [hd, ← mul_assoc, ← pow_two, hcxi]
    field_simp
    ring
  refine ⟨x,y,hxi,?_,heq⟩
  intro hy
  apply hF
  rw [heq,hy]
  ext i j
  simp [Matrix.vecMulVec_apply]

theorem outer_factor_square_moments {n m : ℕ} (u : Fin n → ℂ)
    (x : Fin n → ℂ) (y : Fin m → ℂ) (hy : y ≠ 0) (k : ℕ)
    (hm : (Matrix.vecMulVec x y)ᵀ * Matrix.diagonal (fun i => u i ^ k) *
      Matrix.vecMulVec x y = 0) : ∑ i, u i ^ k * x i ^ 2 = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  have h := congrArg (fun A => A j j) hm
  dsimp only at h
  rw [diagonal_sandwich_entry] at h
  have heq : (∑ i, u i ^ k *
      ((Matrix.vecMulVec x y) i j * (Matrix.vecMulVec x y) i j)) =
      (∑ i, u i ^ k * x i ^ 2) * y j ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.vecMulVec_apply]
    ring
  rw [heq] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hj)

end KempfNess.Escape
