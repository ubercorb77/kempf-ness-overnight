import KempfNess.EscapeFiveKernel
import KempfNess.EscapeSigns
import KempfNess.EscapeMoments

/-! Actual normalized escape limits in dimensions four and five have rank one and both factors satisfy the exact moment equations. -/

namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem five_isotropic_moments_rank_one {m : ℕ} (u : Fin 5 → ℂ)
    (hu : Function.Injective u) (F : Matrix (Fin 5) (Fin m) ℂ) (hF : F ≠ 0)
    (hm : ∀ k : ℕ, k < 3 → Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0) :
    F.rank = 1 := by
  have hcross : ∀ a b : Fin m, ∀ i j, F i a * F j b = F i b * F j a := by
    intro a b
    apply five_node_cross_product_identity u hu (fun i => F i a) (fun i => F i b)
    · intro k hk
      have h := congrArg (fun A => A a a) (hm k hk)
      simpa only [diagonal_sandwich_entry, Matrix.zero_apply, pow_two] using h
    · intro k hk
      have h := congrArg (fun A => A b b) (hm k hk)
      simpa only [diagonal_sandwich_entry, Matrix.zero_apply, pow_two] using h
    · intro k hk
      have h := congrArg (fun A => A a b) (hm k hk)
      simpa only [diagonal_sandwich_entry, Matrix.zero_apply] using h
  obtain ⟨i₀,j₀,hij⟩ : ∃ i j, F i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF (by ext i j; exact h i j)
  let x : Fin 5 → ℂ := fun i => F i j₀
  let y : Fin m → ℂ := fun j => F i₀ j / F i₀ j₀
  have he : F = Matrix.vecMulVec x y := by
    ext i j
    change F i j = F i j₀ * (F i₀ j / F i₀ j₀)
    rw [← mul_div_assoc]
    exact (eq_div_iff hij).mpr (hcross j₀ j i i₀).symm
  rw [he]
  apply KempfNess.Realization.vecMulVec_rank_one_of_nonzero_entry x y i₀ j₀ hij
  dsimp [y]
  exact div_ne_zero hij hij

theorem rank_one_bilateral_moment_factors {n : ℕ} (u v : Fin n → ℂ)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.rank = 1) (d : ℕ)
    (hm : ∀ k : ℕ, k ≤ d →
      Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0 ∧
      F * Matrix.diagonal (fun i => v i ^ k) * Fᵀ = 0) :
    ∃ x y : Fin n → ℂ, x ≠ 0 ∧ y ≠ 0 ∧ F = Matrix.vecMulVec x y ∧
      ∀ k : ℕ, k ≤ d → (∑ i, u i ^ k * x i ^ 2 = 0) ∧
        (∑ i, v i ^ k * y i ^ 2 = 0) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := KempfNess.Modal.rank_one_exists_factors F hF
  have he : F = Matrix.vecMulVec x y := by ext i j; exact hxy i j
  refine ⟨x,y,hx,hy,he,?_⟩
  intro k hk
  constructor
  · apply outer_factor_square_moments u x y hy k
    rw [← he]
    exact (hm k hk).1
  · apply outer_factor_square_moments v y x hx k
    have ht : Matrix.vecMulVec y x = Fᵀ := by
      rw [he]
      ext i j
      simp [Matrix.vecMulVec_apply, mul_comm]
    rw [ht,Matrix.transpose_transpose]
    exact (hm k hk).2

theorem escape_direction_rank_one_four_or_five {n : ℕ} (hn : n = 4 ∨ n = 5)
    {α : Type*} {l : Filter α} [l.NeBot]
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin n) ℂ)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t))
    (hF : Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) • E t) l (𝓝 F)) :
    F.rank = 1 ∧ ∃ x y : Fin n → ℂ, x ≠ 0 ∧ y ≠ 0 ∧ F = Matrix.vecMulVec x y ∧
      ∀ k : ℕ, k ≤ 2 → (∑ i, u i ^ k * x i ^ 2 = 0) ∧
        (∑ i, v i ^ k * y i ^ 2 = 0) := by
  obtain ⟨hnorm,hm⟩ := escape_direction_moments u v hu hv b epsilon E F hepsilon hescape hc hF
  have hFne : F ≠ 0 := by intro hz; simp [hz] at hnorm
  have hrank : F.rank = 1 := by
    rcases hn with rfl | rfl
    · apply isotropic_moments_rank_one u hu F hFne
      intro k hk
      exact (hm k (by omega)).1
    · apply five_isotropic_moments_rank_one u hu F hFne
      intro k hk
      exact (hm k (by omega)).1
  exact ⟨hrank, rank_one_bilateral_moment_factors u v F hrank 2 hm⟩

end KempfNess.Escape
