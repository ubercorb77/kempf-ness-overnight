import KempfNess.EscapeSigns
import KempfNess.EscapeMoments
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Data.Set.Card

/-! The finite set of native projective moment directions and its 64-point bound for actual four-dimensional escape limits. -/

namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem signed_outer_ne_zero {n : ℕ} (r q : Fin (n+1) → ℂ)
    (hr : r 0 ≠ 0) (hq : q 0 ≠ 0) (s t : Fin n → Bool) :
    Matrix.vecMulVec (signedRootVector r s) (signedRootVector q t) ≠ 0 := by
  intro h
  exact mul_ne_zero hr hq (by simpa [Matrix.vecMulVec_apply, signedRootVector] using congrArg (fun A => A 0 0) h)

def momentDirections {n : ℕ} (u v : Fin (n+1) → ℂ) :
    Set (Projectivization ℂ (Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) :=
  {p | ∃ (F : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hF : F ≠ 0),
    p = Projectivization.mk ℂ F hF ∧ ∀ k : ℕ, k < n →
      Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0 ∧
      F * Matrix.diagonal (fun i => v i ^ k) * Fᵀ = 0}

noncomputable def signedOuterDirection {n : ℕ} (r q : Fin (n+1) → ℂ)
    (hr : r 0 ≠ 0) (hq : q 0 ≠ 0) (s t : Fin n → Bool) :
    Projectivization ℂ (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :=
  Projectivization.mk ℂ (Matrix.vecMulVec (signedRootVector r s) (signedRootVector q t))
    (signed_outer_ne_zero r q hr hq s t)

theorem moment_directions_covered_by_signs {n : ℕ} (u v : Fin (n+1) → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (r q : Fin (n+1) → ℂ)
    (hr : ∀ i, r i ^ 2 = Lagrange.nodalWeight Finset.univ u i)
    (hq : ∀ i, q i ^ 2 = Lagrange.nodalWeight Finset.univ v i) :
    momentDirections u v ⊆ Set.range (fun st : (Fin n → Bool) × (Fin n → Bool) =>
      signedOuterDirection r q (nodal_square_roots_ne_zero u hu r hr 0)
        (nodal_square_roots_ne_zero v hv q hq 0) st.1 st.2) := by
  rintro p ⟨F,hF,rfl,hm⟩
  obtain ⟨a,ha,s,t,he⟩ := bilateral_moments_signed_outer u v hu hv r q hr hq F hF hm
  refine ⟨(s,t),?_⟩
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨a,he.symm⟩

theorem moment_directions_finite_bound {n : ℕ} (u v : Fin (n+1) → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (momentDirections u v).Finite ∧ (momentDirections u v).ncard ≤ 2 ^ n * 2 ^ n := by
  classical
  obtain ⟨r,hr⟩ := nodal_square_roots u
  obtain ⟨q,hq⟩ := nodal_square_roots v
  let f : ((Fin n → Bool) × (Fin n → Bool)) →
      Projectivization ℂ (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := fun st =>
    signedOuterDirection r q (nodal_square_roots_ne_zero u hu r hr 0)
      (nodal_square_roots_ne_zero v hv q hq 0) st.1 st.2
  have hsub : momentDirections u v ⊆ Set.range f :=
    moment_directions_covered_by_signs u v hu hv r q hr hq
  have hfinite : (Set.range f).Finite := Set.finite_range f
  refine ⟨hfinite.subset hsub,?_⟩
  calc
    (momentDirections u v).ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub hfinite
    _ ≤ Fintype.card ((Fin n → Bool) × (Fin n → Bool)) := by
      simpa only [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card] using
        (Set.ncard_image_le (s := Set.univ) (f := f))
    _ = 2 ^ n * 2 ^ n := by simp

theorem four_dimensional_moment_directions_finite_bound (u v : Fin 4 → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (momentDirections u v).Finite ∧ (momentDirections u v).ncard ≤ 64 := by
  simpa using moment_directions_finite_bound (n := 3) u v hu hv

theorem escape_direction_four_rank_and_classification {α : Type*} {l : Filter α} [l.NeBot]
    (u v : Fin 4 → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin 4) (Fin 4) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin 4) (Fin 4) ℂ) (F : Matrix (Fin 4) (Fin 4) ℂ)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin 4) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t))
    (hF : Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) • E t) l (𝓝 F)) :
    F.rank = 1 ∧ ∃ hFne : F ≠ 0, Projectivization.mk ℂ F hFne ∈ momentDirections u v := by
  obtain ⟨hn,hm⟩ := escape_direction_moments u v hu hv b epsilon E F hepsilon hescape hc hF
  have hFne : F ≠ 0 := by intro hz; simp [hz] at hn
  have hm' : ∀ k : ℕ, k < 3 →
      Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0 ∧
      F * Matrix.diagonal (fun i => v i ^ k) * Fᵀ = 0 := by
    intro k hk
    exact hm k (by omega)
  exact ⟨isotropic_moments_rank_one u hu F hFne (fun k hk => (hm' k hk).1),
    hFne,F,hFne,rfl,hm'⟩

end KempfNess.Escape
