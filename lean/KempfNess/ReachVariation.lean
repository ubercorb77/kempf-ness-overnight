import KempfNess.RealizationHankel

/-!
# Variations of reachability, observation and the Hankel map

These are the actual power and Markov variations already identified with
derivatives. Vanishing of all Markov variations forces the reachable-state
variation to vanish on the reachability kernel, by observability.
-/

namespace KempfNess

open Matrix

theorem powerVariation_add {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (k l : ℕ) :
    powerVariation A E (k + l) = powerVariation A E k * A ^ l +
      A ^ k * powerVariation A E l := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [Nat.add_succ, powerVariation_succ, ih, powerVariation_succ, pow_succ, pow_add]
      noncomm_ring

theorem powerVariation_succ_left {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    powerVariation A E (k + 1) = E * A ^ k + A * powerVariation A E k := by
  rw [show k + 1 = 1 + k by omega, powerVariation_add]
  simp [powerVariation_succ]

theorem powerVariation_add_direction {n : ℕ} (A E F : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    powerVariation A (E + F) k = powerVariation A E k + powerVariation A F k := by
  simp [powerVariation, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem powerVariation_smul_direction {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ)
    (a : ℂ) (k : ℕ) : powerVariation A (a • E) k = a • powerVariation A E k := by
  simp [powerVariation, Finset.smul_sum]

namespace Realization

theorem markovVariation_add {n m p : ℕ} (v w z : KempfNess.Realization n m p) (k : ℕ) :
    v.markovVariation (w.add z) k = v.markovVariation w k + v.markovVariation z k := by
  simp only [markovVariation, add, powerVariation_add_direction, Matrix.add_mul, Matrix.mul_add]
  abel

theorem markovVariation_smul {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (a : ℂ) (k : ℕ) : v.markovVariation (w.smul a) k = a • v.markovVariation w k := by
  simp only [markovVariation, smul, powerVariation_smul_direction,
    Matrix.smul_mul, Matrix.mul_smul, smul_add]

noncomputable def reachableVariation {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (index : ℕ × Fin m) : Fin n → ℂ :=
  (powerVariation v.A w.A index.1 * v.B + v.A ^ index.1 * w.B).col index.2

noncomputable def reachVariationMap {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    ((ℕ × Fin m) →₀ ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Finsupp.linearCombination ℂ (v.reachableVariation w)

noncomputable def observeVariationMap {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    (Fin n → ℂ) →ₗ[ℂ] (ℕ → Fin p → ℂ) :=
  LinearMap.pi (fun k => (w.C * v.A ^ k + v.C * powerVariation v.A w.A k).mulVecLin)

noncomputable def hankelVariationMap {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    ((ℕ × Fin m) →₀ ℂ) →ₗ[ℂ] (ℕ → Fin p → ℂ) :=
  (v.observeVariationMap w).comp v.reachMap + v.observeMap.comp (v.reachVariationMap w)

@[simp] theorem reachVariationMap_single {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (index : ℕ × Fin m) (a : ℂ) :
    v.reachVariationMap w (Finsupp.single index a) = a • v.reachableVariation w index :=
  Finsupp.linearCombination_single ℂ a index

@[simp] theorem observeVariationMap_apply {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (x : Fin n → ℂ) (k : ℕ) :
    v.observeVariationMap w x k =
      (w.C * v.A ^ k + v.C * powerVariation v.A w.A k) *ᵥ x := rfl

theorem observation_variation_reachable {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (index : ℕ × Fin m) (k : ℕ) :
    v.observeVariationMap w (v.reachableColumn index) k +
      v.observeMap (v.reachableVariation w index) k =
        (v.markovVariation w (k + index.1)).col index.2 := by
  change (((w.C * v.A ^ k + v.C * powerVariation v.A w.A k) * (v.A ^ index.1 * v.B)) +
      (v.C * v.A ^ k) * (powerVariation v.A w.A index.1 * v.B + v.A ^ index.1 * w.B)).col
        index.2 = _
  apply congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M.col index.2)
  rw [markovVariation, pow_add, powerVariation_add]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem hankelVariationMap_zero_of_markovVariation_zero {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (h : ∀ k, v.markovVariation w k = 0) :
    v.hankelVariationMap w = 0 := by
  apply Finsupp.lhom_ext
  intro index a
  ext k i
  simp only [hankelVariationMap, LinearMap.add_apply, LinearMap.comp_apply,
    reachMap_single, reachVariationMap_single, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.zero_apply, Pi.zero_apply, ← mul_add]
  have he := congrFun (observation_variation_reachable v w index k) i
  change v.observeVariationMap w (v.reachableColumn index) k i +
    v.observeMap (v.reachableVariation w index) k i = _ at he
  rw [he, h]
  simp

theorem reachMap_ker_le_reachVariationMap_ker {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Observable)
    (h : ∀ k, v.markovVariation w k = 0) :
    LinearMap.ker v.reachMap ≤ LinearMap.ker (v.reachVariationMap w) := by
  intro c hc
  change v.reachMap c = 0 at hc
  change v.reachVariationMap w c = 0
  apply (observable_iff_observeMap_injective v).mp hv
  have hh := LinearMap.congr_fun (hankelVariationMap_zero_of_markovVariation_zero v w h) c
  change v.observeVariationMap w (v.reachMap c) + v.observeMap (v.reachVariationMap w c) = 0 at hh
  simpa only [hc, map_zero, zero_add] using hh

theorem reachableVariation_zero {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (j : Fin m) : v.reachableVariation w (0, j) = w.B.col j := by
  simp [reachableVariation]

theorem reachableVariation_succ {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (index : ℕ × Fin m) :
    v.reachableVariation w (index.1 + 1, index.2) =
      w.A *ᵥ v.reachableColumn index + v.A *ᵥ v.reachableVariation w index := by
  change (powerVariation v.A w.A (index.1 + 1) * v.B + v.A ^ (index.1 + 1) * w.B).col index.2 =
    (w.A * (v.A ^ index.1 * v.B) +
      v.A * (powerVariation v.A w.A index.1 * v.B + v.A ^ index.1 * w.B)).col index.2
  apply congrArg (fun M : Matrix (Fin n) (Fin m) ℂ => M.col index.2)
  rw [powerVariation_succ_left, pow_succ']
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

end Realization
end KempfNess
