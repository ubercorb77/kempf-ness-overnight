import KempfNess.HankelFlow

/-!
The infinite Hankel mode update has cardinal rank at most two, including actual MIMO residue derivatives.
-/

namespace KempfNess.SpectralHankel
open Matrix Realization
open scoped Topology

noncomputable def twoTermMap {m p : ℕ}
    (U dU : ℕ → Fin p → ℂ) (V dV : ℕ → Fin m → ℂ) :
    ((ℕ × Fin m) →₀ ℂ) →ₗ[ℂ] (ℕ → Fin p → ℂ) :=
  Finsupp.linearCombination ℂ (fun bj => fun a i =>
    dU a i * V bj.1 bj.2 + U a i * dV bj.1 bj.2)

theorem twoTermMap_range_le {m p : ℕ}
    (U dU : ℕ → Fin p → ℂ) (V dV : ℕ → Fin m → ℂ) :
    LinearMap.range (twoTermMap U dU V dV) ≤
      Submodule.span ℂ ({U,dU} : Set (ℕ → Fin p → ℂ)) := by
  rw [twoTermMap, Finsupp.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨bj,rfl⟩
  dsimp only
  have he : (fun a i => dU a i * V bj.1 bj.2 + U a i * dV bj.1 bj.2) =
      V bj.1 bj.2 • dU + dV bj.1 bj.2 • U := by
    funext a i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [he]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem twoTermMap_rank_le_two {m p : ℕ}
    (U dU : ℕ → Fin p → ℂ) (V dV : ℕ → Fin m → ℂ) :
    Module.rank ℂ (LinearMap.range (twoTermMap U dU V dV)) ≤ 2 := by
  classical
  have hs : Module.rank ℂ (Submodule.span ℂ ({U,dU} : Set (ℕ → Fin p → ℂ))) ≤
      (({U,dU} : Finset (ℕ → Fin p → ℂ)).card : Cardinal) := by
    have hset : (({U,dU} : Finset (ℕ → Fin p → ℂ)) : Set (ℕ → Fin p → ℂ)) = {U,dU} := by
      ext x
      simp
    have hh := rank_span_finset_le (R := ℂ) ({U,dU} : Finset (ℕ → Fin p → ℂ))
    rw [hset] at hh
    exact hh
  have hc : (({U,dU} : Finset (ℕ → Fin p → ℂ)).card : Cardinal) ≤ 2 := by
    have hn : ({U,dU} : Finset (ℕ → Fin p → ℂ)).card ≤ 2 := by
      calc
        _ ≤ ({dU} : Finset (ℕ → Fin p → ℂ)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    exact_mod_cast hn
  apply (Submodule.rank_mono (twoTermMap_range_le U dU V dV)).trans
  exact hs.trans hc

noncomputable def modeMap {m p : ℕ} (l dl : ℂ)
    (R dR : Matrix (Fin p) (Fin m) ℂ) :
    ((ℕ × Fin m) →₀ ℂ) →ₗ[ℂ] (ℕ → Fin p → ℂ) :=
  Finsupp.linearCombination ℂ (fun bj => fun a i =>
    dl * ((a : ℂ) * l ^ (a-1) * R i bj.2 * l ^ bj.1 +
      l ^ a * R i bj.2 * ((bj.1 : ℂ) * l ^ (bj.1-1))) +
      l ^ a * dR i bj.2 * l ^ bj.1)

theorem modeMap_twoTerm {m p : ℕ} (l dl : ℂ)
    (R dR : Matrix (Fin p) (Fin m) ℂ)
    (c dc : Fin p → ℂ) (b db : Fin m → ℂ)
    (hR : ∀ i j, R i j = c i * b j)
    (hdR : ∀ i j, dR i j = dc i * b j + c i * db j) :
    modeMap l dl R dR = twoTermMap
      (fun a i => l ^ a * c i)
      (fun a i => (a : ℂ) * l ^ (a-1) * dl * c i + l ^ a * dc i)
      (fun a j => l ^ a * b j)
      (fun a j => (a : ℂ) * l ^ (a-1) * dl * b j + l ^ a * db j) := by
  unfold modeMap twoTermMap
  congr 1
  funext bj a i
  rw [hR, hdR]
  ring

theorem modeMap_rank_le_two_of_factors {m p : ℕ} (l dl : ℂ)
    (R dR : Matrix (Fin p) (Fin m) ℂ)
    (c dc : Fin p → ℂ) (b db : Fin m → ℂ)
    (hR : ∀ i j, R i j = c i * b j)
    (hdR : ∀ i j, dR i j = dc i * b j + c i * db j) :
    Module.rank ℂ (LinearMap.range (modeMap l dl R dR)) ≤ 2 := by
  rw [modeMap_twoTerm l dl R dR c dc b db hR hdR]
  exact twoTermMap_rank_le_two _ _ _ _

theorem rank_one_curve_factor_derivative {m p : ℕ}
    (R : ℝ → Matrix (Fin p) (Fin m) ℂ) (dR : Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hR : ∀ᶠ u in 𝓝 t, (R u).rank = 1)
    (hd : ∀ i j, HasDerivAt (fun u => R u i j) (dR i j) t) :
    ∃ c dc : Fin p → ℂ, ∃ b db : Fin m → ℂ,
      (∀ i j, R t i j = c i * b j) ∧
      (∀ i j, dR i j = dc i * b j + c i * db j) := by
  classical
  have hrt := hR.self_of_nhds
  have hne : R t ≠ 0 := by
    intro hz
    have hzrank : (0 : ℕ) = 1 := by simpa only [hz, Matrix.rank_zero] using hrt
    exact Nat.zero_ne_one hzrank
  obtain ⟨a,b,hentry⟩ : ∃ a b, R t a b ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hne (by ext i j; exact hn i j)
  let c : Fin p → ℂ := fun i => R t i b
  let q : Fin m → ℂ := fun j => R t a j / R t a b
  let dc : Fin p → ℂ := fun i => dR i b
  let dq : Fin m → ℂ := fun j =>
    (dR a j * R t a b - R t a j * dR a b) / (R t a b) ^ 2
  refine ⟨c,dc,q,dq,?_,?_⟩
  · intro i j
    exact rank_one_reconstruct_from_entry (R t) hrt a b hentry i j
  · intro i j
    have he : HasDerivAt (fun u => R u i j) (dc i * q j + c i * dq j) t := by
      apply ((hd i b).mul ((hd a j).fun_div (hd a b) hentry)).congr_of_eventuallyEq
      filter_upwards [hR, (hd a b).continuousAt.eventually_ne hentry] with u hu hnonzero
      exact rank_one_reconstruct_from_entry (R u) hu a b hnonzero i j
    exact (hd i j).unique he

theorem modeMap_rank_le_two {m p : ℕ}
    (R : ℝ → Matrix (Fin p) (Fin m) ℂ) (dR : Matrix (Fin p) (Fin m) ℂ)
    (t : ℝ) (l dl : ℂ) (hR : ∀ᶠ u in 𝓝 t, (R u).rank = 1)
    (hd : ∀ i j, HasDerivAt (fun u => R u i j) (dR i j) t) :
    Module.rank ℂ (LinearMap.range (modeMap l dl (R t) dR)) ≤ 2 := by
  obtain ⟨c,dc,b,db,he,hde⟩ := rank_one_curve_factor_derivative R dR t hR hd
  exact modeMap_rank_le_two_of_factors l dl (R t) dR c dc b db he hde

theorem modeMap_single {m p : ℕ} (l dl : ℂ) (R dR : Matrix (Fin p) (Fin m) ℂ)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    modeMap l dl R dR (Finsupp.single (b,j) 1) a i =
      dl * ((a : ℂ) * l ^ (a-1) * R i j * l ^ b +
        l ^ a * R i j * ((b : ℂ) * l ^ (b-1))) +
        l ^ a * dR i j * l ^ b := by
  simp only [modeMap, Finsupp.linearCombination_single, one_smul]

theorem variation_eq_sum_modes {n m p : ℕ} (l dl : Fin n → ℂ)
    (R dR : Fin n → Matrix (Fin p) (Fin m) ℂ)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    variation l R dl dR a b i j =
      (∑ s, modeMap (l s) (dl s) (R s) (dR s)) (Finsupp.single (b,j) 1) a i := by
  simp only [LinearMap.sum_apply, Finset.sum_apply, modeMap_single, variation,
    Finset.sum_add_distrib]

theorem modal_modeMap_rank_le_two {n m p : ℕ} (v : ℝ → Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : ℝ → Fin n → ℂ)
    (dl : Fin n → ℂ) (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hv : ∀ᶠ u in 𝓝 t, (v u).Minimal)
    (hA : ∀ᶠ u in 𝓝 t, (gauge (g u)⁻¹ (v u)).A = Matrix.diagonal (l u))
    (hd : ∀ s i j, HasDerivAt
      (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)) s i j) (dR s i j) t)
    (s : Fin n) :
    Module.rank ℂ (LinearMap.range (modeMap (l t s) (dl s)
      (Conformal.modalResidue (gauge (g t)⁻¹ (v t)) s) (dR s))) ≤ 2 := by
  apply modeMap_rank_le_two (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)) s)
    (dR s) t (l t s) (dl s) _ (hd s)
  filter_upwards [hv,hA] with u hu ha
  exact diagonal_minimal_residues_rank_one _ (minimal_gauge (v u) hu (g u)⁻¹) (l u) ha s

end KempfNess.SpectralHankel
