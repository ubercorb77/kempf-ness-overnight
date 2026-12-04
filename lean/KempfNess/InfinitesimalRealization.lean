import KempfNess.ReachVariation
import KempfNess.OrbitMatrix

/-!
# Infinitesimal uniqueness of a minimal realization

If every Markov variation is zero, the reachable-state variation descends to
an actual state endomorphism. The resulting matrix gives precisely the native
gauge tangent, uniquely. Controllability and observability are both used.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def variationGeneratorLinearMap {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  ((LinearMap.ker v.reachMap).liftQ (v.reachVariationMap w)
    (reachMap_ker_le_reachVariationMap_ker v w hv.2 h)).comp
      (v.reachMap.quotKerEquivOfSurjective
        ((controllable_iff_reachMap_surjective v).mp hv.1)).symm.toLinearMap

theorem variationGenerator_reachMap {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) (c : (ℕ × Fin m) →₀ ℂ) :
    variationGeneratorLinearMap v w hv h (v.reachMap c) = v.reachVariationMap w c := by
  let e := v.reachMap.quotKerEquivOfSurjective ((controllable_iff_reachMap_surjective v).mp hv.1)
  have he : e.symm (v.reachMap c) = Submodule.Quotient.mk c := e.symm_apply_eq.mpr rfl
  change (LinearMap.ker v.reachMap).liftQ (v.reachVariationMap w)
    (reachMap_ker_le_reachVariationMap_ker v w hv.2 h) (e.symm (v.reachMap c)) = _
  rw [he]
  rfl

theorem variationGenerator_reachable {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) (index : ℕ × Fin m) :
    variationGeneratorLinearMap v w hv h (v.reachableColumn index) =
      v.reachableVariation w index := by
  simpa only [reachMap_single, reachVariationMap_single, one_smul] using
    variationGenerator_reachMap v w hv h (Finsupp.single index 1)

theorem variationGenerator_A {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) :
    (variationGeneratorLinearMap v w hv h).comp v.A.mulVecLin =
      w.A.mulVecLin + v.A.mulVecLin.comp (variationGeneratorLinearMap v w hv h) := by
  apply LinearMap.ext_on_range hv.1
  intro index
  change variationGeneratorLinearMap v w hv h (v.A *ᵥ v.reachableColumn index) =
    w.A *ᵥ v.reachableColumn index +
      v.A *ᵥ variationGeneratorLinearMap v w hv h (v.reachableColumn index)
  rw [state_reachable_succ, variationGenerator_reachable, variationGenerator_reachable,
    reachableVariation_succ]

theorem variationGenerator_B {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) (j : Fin m) :
    variationGeneratorLinearMap v w hv h (v.B.col j) = w.B.col j := by
  simpa only [reachableColumn, pow_zero, Matrix.one_mul, reachableVariation_zero] using
    variationGenerator_reachable v w hv h (0, j)

theorem variationGenerator_C {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) :
    v.C.mulVecLin.comp (variationGeneratorLinearMap v w hv h) = -w.C.mulVecLin := by
  apply LinearMap.ext_on_range hv.1
  intro index
  change v.C *ᵥ variationGeneratorLinearMap v w hv h (v.reachableColumn index) =
    -(w.C *ᵥ v.reachableColumn index)
  rw [variationGenerator_reachable]
  apply eq_neg_of_add_eq_zero_right
  have he := observation_variation_reachable v w index 0
  simpa only [observeVariationMap_apply, observeMap_apply, pow_zero, Matrix.mul_one,
    powerVariation_zero, Matrix.mul_zero, add_zero, zero_add, h, Matrix.replicateCol_zero] using he

noncomputable def variationGenerator {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix' (variationGeneratorLinearMap v w hv h)

theorem variationGenerator_mulVec {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) (x : Fin n → ℂ) :
    variationGenerator v w hv h *ᵥ x = variationGeneratorLinearMap v w hv h x :=
  LinearMap.toMatrix'_mulVec _ x

theorem variationGenerator_tangent {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (h : ∀ k, v.markovVariation w k = 0) :
    v.orbitTangent (variationGenerator v w hv h) = w := by
  let X := variationGenerator v w hv h
  have hA : X * v.A = w.A + v.A * X := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, variationGenerator_mulVec, X]
    exact LinearMap.congr_fun (variationGenerator_A v w hv h) (Pi.single j 1)
  have hB : X * v.B = w.B := by
    ext i j
    change (X *ᵥ v.B.col j) i = w.B.col j i
    rw [show X = variationGenerator v w hv h from rfl, variationGenerator_mulVec,
      variationGenerator_B]
  have hC : v.C * X = -w.C := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, X, variationGenerator_mulVec]
    exact LinearMap.congr_fun (variationGenerator_C v w hv h) (Pi.single j 1)
  change v.orbitTangent X = w
  have hA' : X * v.A - v.A * X = w.A := by rw [hA]; abel
  cases w
  simp only [orbitTangent, hA', hB, hC, neg_neg]

theorem markovVariation_zero_iff_existsUnique_tangent {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) :
    (∀ k, v.markovVariation w k = 0) ↔ ∃! X, v.orbitTangent X = w := by
  constructor
  · intro h
    refine ⟨variationGenerator v w hv h, variationGenerator_tangent v w hv h, ?_⟩
    intro Y hY
    exact orbitTangent_injective v hv.1 (hY.trans (variationGenerator_tangent v w hv h).symm)
  · rintro ⟨X, hX, _⟩ k
    rw [← hX]
    exact markovVariation_orbitTangent v X k

end KempfNess.Realization
