import KempfNess.HankelRank
import KempfNess.ReachVariation

/-!
The native infinite Hankel variation is exactly the sum of the pole-indexed rank-two updates.
-/

namespace KempfNess.SpectralHankel
open Matrix Realization
open scoped Topology

theorem native_variation_single {n m p : ℕ} (v w : Realization n m p)
    (a b : ℕ) (i : Fin p) (j : Fin m) (c : ℂ) :
    v.hankelVariationMap w (Finsupp.single (b,j) c) a i =
      c * v.markovVariation w (a+b) i j := by
  simp only [hankelVariationMap, LinearMap.add_apply, LinearMap.comp_apply,
    reachMap_single, reachVariationMap_single, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ← mul_add]
  have he := congrFun (observation_variation_reachable v w (b,j) a) i
  change v.observeVariationMap w (v.reachableColumn (b,j)) a i +
    v.observeMap (v.reachableVariation w (b,j)) a i = _ at he
  rw [he]
  rfl

theorem native_variation_eq_modes {n m p : ℕ} (v w : Realization n m p)
    (l dl : Fin n → ℂ) (R dR : Fin n → Matrix (Fin p) (Fin m) ℂ)
    (h : ∀ a b i j, v.markovVariation w (a+b) i j = variation l R dl dR a b i j) :
    v.hankelVariationMap w = ∑ s, modeMap (l s) (dl s) (R s) (dR s) := by
  apply Finsupp.lhom_ext
  rintro ⟨b,j⟩ c
  ext a i
  rw [native_variation_single, h]
  simp only [LinearMap.sum_apply, Finset.sum_apply, modeMap,
    Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, variation, Finset.sum_add_distrib]

theorem native_hankel_decomposition {n m p : ℕ} (v : ℝ → Realization n m p)
    (w : Realization n m p) (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : ℝ → Fin n → ℂ) (dl : Fin n → ℂ)
    (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hA : ∀ᶠ u in 𝓝 t, (gauge (g u)⁻¹ (v u)).A = Matrix.diagonal (l u))
    (hvA : ∀ i j, HasDerivAt (fun u => (v u).A i j) (w.A i j) t)
    (hvB : ∀ i j, HasDerivAt (fun u => (v u).B i j) (w.B i j) t)
    (hvC : ∀ i j, HasDerivAt (fun u => (v u).C i j) (w.C i j) t)
    (hl : ∀ s, HasDerivAt (fun u => l u s) (dl s) t)
    (hR : ∀ s i j, HasDerivAt
      (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)) s i j) (dR s i j) t) :
    (v t).hankelVariationMap w = ∑ s, modeMap (l t s) (dl s)
      (Conformal.modalResidue (gauge (g t)⁻¹ (v t)) s) (dR s) := by
  apply native_variation_eq_modes
  intro a b i j
  apply (markov_hasDerivAt_entry v w t hvA hvB hvC (a+b) i j).unique
  simpa only [block] using local_eigenframe_block_hasDerivAt v g l dl dR t hA hl hR a b i j

theorem native_hankel_rank_two_decomposition {n m p : ℕ} (v : ℝ → Realization n m p)
    (w : Realization n m p) (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : ℝ → Fin n → ℂ) (dl : Fin n → ℂ)
    (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hv : ∀ᶠ u in 𝓝 t, (v u).Minimal)
    (hA : ∀ᶠ u in 𝓝 t, (gauge (g u)⁻¹ (v u)).A = Matrix.diagonal (l u))
    (hvA : ∀ i j, HasDerivAt (fun u => (v u).A i j) (w.A i j) t)
    (hvB : ∀ i j, HasDerivAt (fun u => (v u).B i j) (w.B i j) t)
    (hvC : ∀ i j, HasDerivAt (fun u => (v u).C i j) (w.C i j) t)
    (hl : ∀ s, HasDerivAt (fun u => l u s) (dl s) t)
    (hR : ∀ s i j, HasDerivAt
      (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)) s i j) (dR s i j) t) :
    ∃ P : Fin n → (((ℕ × Fin m) →₀ ℂ) →ₗ[ℂ] (ℕ → Fin p → ℂ)),
      (v t).hankelVariationMap w = ∑ s, P s ∧
      (∀ s, Module.rank ℂ (LinearMap.range (P s)) ≤ 2) ∧
      ∀ s a b i j, P s (Finsupp.single (b,j) 1) a i =
        dl s * ((a : ℂ) * l t s ^ (a-1) *
          Conformal.modalResidue (gauge (g t)⁻¹ (v t)) s i j * l t s ^ b +
          l t s ^ a * Conformal.modalResidue (gauge (g t)⁻¹ (v t)) s i j *
            ((b : ℂ) * l t s ^ (b-1))) + l t s ^ a * dR s i j * l t s ^ b := by
  refine ⟨fun s => modeMap (l t s) (dl s)
    (Conformal.modalResidue (gauge (g t)⁻¹ (v t)) s) (dR s),
    native_hankel_decomposition v w g l dl dR t hA hvA hvB hvC hl hR,
    modal_modeMap_rank_le_two v g l dl dR t hv hA hR, ?_⟩
  intro s a b i j
  exact modeMap_single _ _ _ _ a b i j

end KempfNess.SpectralHankel
