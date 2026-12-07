import KempfNess.SISOFrameFamily

/-! The native pole/residue derivative is bijective onto the actual quotient tangent space in every dimension. -/

namespace KempfNess.SISOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def sourcePoint {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    MinimalLocus n 1 1 :=
  ⟨(gauge g (SISOGram.canonical l r)).coordinates,
    minimal_gauge _ (SISOGram.canonical_minimal l r hl hr) g⟩

noncomputable def parameterMap {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ((Fin n ⊕ Fin n) → ℂ) →ₗ[ℂ] TransferModel n 1 1 :=
  (quotientDerivative (sourcePoint g l r hl hr)).toLinearMap.comp (parameterLift g)

theorem horizontal_parameterMap {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (x : (Fin n ⊕ Fin n) → ℂ) :
    quotientHorizontalLiftLinearMap (sourcePoint g l r hl hr) (parameterMap g l r hl hr x) =
      ∑ i, x i • ((gauge g (SISOGram.canonical l r)).horizontalProjection
        (sourcePoint g l r hl hr).property.1 (gauge g (lifts i))).coordinates := by
  change quotientHorizontalLiftLinearMap (sourcePoint g l r hl hr)
    (quotientDerivative (sourcePoint g l r hl hr)
      (∑ i, x i • (gauge g (lifts i)).coordinates)) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  change x i • (quotientHorizontalLift (sourcePoint g l r hl hr)
    (quotientDerivative (sourcePoint g l r hl hr) (gauge g (lifts i)).coordinates)).coordinates = _
  rw [quotientHorizontalLift_eq_projection]
  rfl

theorem horizontal_gram_det_ne_zero {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ((liftMatrix (fun i => (gauge g (SISOGram.canonical l r)).horizontalProjection
        (sourcePoint g l r hl hr).property.1 (gauge g (lifts i))))ᴴ *
      liftMatrix (fun i => (gauge g (SISOGram.canonical l r)).horizontalProjection
        (sourcePoint g l r hl hr).property.1 (gauge g (lifts i)))).det ≠ 0 := by
  have hnorm : ‖(Matrix.vandermonde l).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hl)
  have hc : ((‖(Matrix.vandermonde l).det‖ ^ 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 hnorm)
  have he := gauged_horizontal_determinant g l r (sourcePoint g l r hl hr).property.1
  intro hzero
  rw [hzero, mul_zero] at he
  exact hc he.symm

theorem parameterMap_injective {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    Function.Injective (parameterMap g l r hl hr) := by
  intro x y hxy
  have he := congrArg (quotientHorizontalLiftLinearMap (sourcePoint g l r hl hr)) hxy
  rw [horizontal_parameterMap, horizontal_parameterMap] at he
  let H := liftMatrix (fun i => (gauge g (SISOGram.canonical l r)).horizontalProjection
    (sourcePoint g l r hl hr).property.1 (gauge g (lifts i)))
  have hM : H *ᵥ x = H *ᵥ y := by
    funext a
    rcases a with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩)
    · simpa [H, liftMatrix, Matrix.mulVec, dotProduct, vector, coordinates,
        Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, mul_comm] using congrArg (fun z : Ambient n 1 1 => z.1 i j) he
    · simpa [H, liftMatrix, Matrix.mulVec, dotProduct, vector, coordinates,
        Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, mul_comm] using congrArg (fun z : Ambient n 1 1 => z.2.1 i j) he
    · simpa [H, liftMatrix, Matrix.mulVec, dotProduct, vector, coordinates,
        Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, mul_comm] using congrArg (fun z : Ambient n 1 1 => z.2.2 i j) he
  have hG : (Hᴴ * H) *ᵥ (x - y) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hM, sub_self, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero
    (horizontal_gram_det_ne_zero g l r hl hr) hG)

theorem parameterMap_bijective {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    Function.Bijective (parameterMap g l r hl hr) := by
  refine ⟨parameterMap_injective g l r hl hr, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ ((Fin n ⊕ Fin n) → ℂ) = Module.finrank ℂ (TransferModel n 1 1) by
      rw [transferModel_finrank]
      simp [Nat.mul_two])).mp
  exact parameterMap_injective g l r hl hr

end KempfNess.SISOFrame
