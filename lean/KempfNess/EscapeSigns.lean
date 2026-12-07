import KempfNess.EscapeRank
import KempfNess.SpectralResidues
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Signed square-root factors with explicit nonzero global scaling and the native rank-one conclusion. -/

namespace KempfNess.Escape
open Matrix

def signedRootVector {n : ℕ} (r : Fin (n+1) → ℂ) (s : Fin n → Bool) : Fin (n+1) → ℂ :=
  Fin.cons (r 0) (fun i => if s i then r i.succ else -r i.succ)

theorem nodal_square_roots {n : ℕ} (u : Fin (n+1) → ℂ) :
    ∃ r : Fin (n+1) → ℂ, ∀ i, r i ^ 2 = Lagrange.nodalWeight Finset.univ u i := by
  choose r hr using (fun i => IsAlgClosed.exists_pow_nat_eq
    (Lagrange.nodalWeight Finset.univ u i) (by decide : 0 < (2 : ℕ)))
  exact ⟨r, hr⟩

theorem nodal_square_roots_ne_zero {n : ℕ} (u : Fin (n+1) → ℂ)
    (hu : Function.Injective u) (r : Fin (n+1) → ℂ)
    (hr : ∀ i, r i ^ 2 = Lagrange.nodalWeight Finset.univ u i) : ∀ i, r i ≠ 0 := by
  intro i hi
  exact Lagrange.nodalWeight_ne_zero hu.injOn (Finset.mem_univ i)
    (by simpa [hi] using (hr i).symm)

theorem signed_root_vector_ne_zero {n : ℕ} (r : Fin (n+1) → ℂ)
    (hr : r 0 ≠ 0) (s : Fin n → Bool) : signedRootVector r s ≠ 0 := by
  intro h
  exact hr (by simpa [signedRootVector] using congrFun h 0)

theorem square_moments_signed_root {n : ℕ} (u : Fin (n+1) → ℂ)
    (hu : Function.Injective u) (r : Fin (n+1) → ℂ)
    (hr : ∀ i, r i ^ 2 = Lagrange.nodalWeight Finset.univ u i)
    (x : Fin (n+1) → ℂ) (hx : x ≠ 0)
    (hm : ∀ k : ℕ, k < n → ∑ i, u i ^ k * x i ^ 2 = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ s : Fin n → Bool, x = a • signedRootVector r s := by
  obtain ⟨c,hc,hxs,hxi⟩ := square_moment_kernel u hu x hx hm
  have hri := nodal_square_roots_ne_zero u hu r hr
  let a : ℂ := x 0 / r 0
  have ha : a ≠ 0 := div_ne_zero (hxi 0) (hri 0)
  have ha2 : a ^ 2 = c := by
    dsimp [a]
    rw [div_pow, hxs 0, hr 0]
    exact mul_div_cancel_right₀ _ (Lagrange.nodalWeight_ne_zero hu.injOn (Finset.mem_univ 0))
  have hfirst : x 0 = a * r 0 := (div_mul_cancel₀ (x 0) (hri 0)).symm
  have hs : ∀ i : Fin n, ∃ b : Bool, x i.succ = a * (if b then r i.succ else -r i.succ) := by
    intro i
    have hsq : x i.succ ^ 2 = (a * r i.succ) ^ 2 := by
      rw [mul_pow, ha2, hr, hxs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
    · exact ⟨true, by simpa using he⟩
    · exact ⟨false, by simpa using he⟩
  choose s hs using hs
  refine ⟨a,ha,s,?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [signedRootVector] using hfirst
  · simpa [signedRootVector] using hs j

theorem isotropic_moments_rank_one {n m : ℕ} (u : Fin (n+1) → ℂ)
    (hu : Function.Injective u) (F : Matrix (Fin (n+1)) (Fin m) ℂ) (hF : F ≠ 0)
    (hm : ∀ k : ℕ, k < n → Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0) :
    F.rank = 1 := by
  obtain ⟨x,y,hx,hy,rfl⟩ := isotropic_moments_outer_factor u hu F hF hm
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  exact KempfNess.Realization.vecMulVec_rank_one_of_nonzero_entry x y 0 j (hx 0) hj

theorem bilateral_moments_signed_outer {n : ℕ} (u v : Fin (n+1) → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (r q : Fin (n+1) → ℂ)
    (hr : ∀ i, r i ^ 2 = Lagrange.nodalWeight Finset.univ u i)
    (hq : ∀ i, q i ^ 2 = Lagrange.nodalWeight Finset.univ v i)
    (F : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hF : F ≠ 0)
    (hm : ∀ k : ℕ, k < n →
      Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0 ∧
      F * Matrix.diagonal (fun i => v i ^ k) * Fᵀ = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ s t : Fin n → Bool,
      F = a • Matrix.vecMulVec (signedRootVector r s) (signedRootVector q t) := by
  obtain ⟨x,y,hxi,hy,hxy⟩ := isotropic_moments_outer_factor u hu F hF
    (fun k hk => (hm k hk).1)
  have hx : x ≠ 0 := fun h => hxi 0 (congrFun h 0)
  have hmx : ∀ k : ℕ, k < n → ∑ i, u i ^ k * x i ^ 2 = 0 := by
    intro k hk
    apply outer_factor_square_moments u x y hy k
    rw [← hxy]
    exact (hm k hk).1
  have hmy : ∀ k : ℕ, k < n → ∑ i, v i ^ k * y i ^ 2 = 0 := by
    intro k hk
    apply outer_factor_square_moments v y x hx k
    have ht : Matrix.vecMulVec y x = Fᵀ := by rw [hxy]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [ht, Matrix.transpose_transpose]
    exact (hm k hk).2
  obtain ⟨a,ha,s,hxs⟩ := square_moments_signed_root u hu r hr x hx hmx
  obtain ⟨b,hb,t,hyt⟩ := square_moments_signed_root v hv q hq y hy hmy
  refine ⟨a*b,mul_ne_zero ha hb,s,t,?_⟩
  rw [hxy,hxs,hyt]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

end KempfNess.Escape
