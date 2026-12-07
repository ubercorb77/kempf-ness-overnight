import KempfNess.HorizontalBundleFrame

/-! Explicit smooth inverse frames identify actual adjoint-kernel fibers. -/

namespace KempfNess.Realization

open Bundle
open scoped Topology Manifold Matrix.Norms.Elementwise

def horizontalBundleFrameDomain {n m p : ℕ} (v₀ : BalancedLocus n m p) :
    Set (BalancedLocus n m p) := {v | (horizontalBundleFramePair v₀ v).IsInvertible}

theorem horizontalBundleFrameDomain_open {n m p : ℕ} (v₀ : BalancedLocus n m p) :
    IsOpen (horizontalBundleFrameDomain v₀) :=
  ContinuousLinearEquiv.isOpen.preimage (horizontalBundleFramePair_contMDiff v₀).continuous

theorem horizontalBundleFrameDomain_self {n m p : ℕ} (v : BalancedLocus n m p) :
    v ∈ horizontalBundleFrameDomain v := by
  change (horizontalBundleFramePair v v).IsInvertible
  rw [horizontalBundleFramePair_self]
  exact ⟨ContinuousLinearEquiv.refl ℝ (TransferModel n m p), rfl⟩

noncomputable def horizontalBundleFrameInverse {n m p : ℕ} (v₀ v : BalancedLocus n m p) :
    TransferModel n m p →L[ℝ] Ambient n m p :=
  (horizontalBundleFrame v₀ v).comp (horizontalBundleFramePair v₀ v).inverse

theorem horizontalBundleFrameInverse_mem {n m p : ℕ} (v₀ v : BalancedLocus n m p)
    (x : TransferModel n m p) :
    horizontalBundleFrameInverse v₀ v x ∈ quotientHorizontalSpace (balancedToMinimal v) :=
  horizontalBundleProjection_mem v _

theorem horizontalBundleFrameInverse_contMDiffAt {n m p : ℕ} (v₀ v : BalancedLocus n m p)
    (hv : v ∈ horizontalBundleFrameDomain v₀) :
    ContMDiffAt (𝓘(ℝ, BalancedModel n m p))
      (𝓘(ℝ, TransferModel n m p →L[ℝ] Ambient n m p)) ⊤
      (horizontalBundleFrameInverse v₀) v := by
  have hi := (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hv).contMDiffAt.comp v
    (horizontalBundleFramePair_contMDiff v₀).contMDiffAt
  exact (horizontalBundleFrame_contMDiff v₀).contMDiffAt.clm_comp hi

noncomputable def horizontalBundleCoordinate {n m p : ℕ} (v₀ v : BalancedLocus n m p) :
    HorizontalFiber v →L[ℝ] TransferModel n m p :=
  (horizontalBundleReferenceCoordinate v₀).comp
    ((quotientHorizontalSpace (balancedToMinimal v)).subtypeL.restrictScalars ℝ)

noncomputable def horizontalBundleInverseFiber {n m p : ℕ} (v₀ v : BalancedLocus n m p) :
    TransferModel n m p →L[ℝ] HorizontalFiber v where
  toFun x := ⟨horizontalBundleFrameInverse v₀ v x, horizontalBundleFrameInverse_mem v₀ v x⟩
  map_add' x y := Subtype.ext ((horizontalBundleFrameInverse v₀ v).map_add x y)
  map_smul' a x := Subtype.ext ((horizontalBundleFrameInverse v₀ v).map_smul a x)
  cont := (horizontalBundleFrameInverse v₀ v).continuous.subtype_mk _

theorem horizontalBundleCoordinate_inverse {n m p : ℕ} (v₀ v : BalancedLocus n m p)
    (hv : v ∈ horizontalBundleFrameDomain v₀) (x : TransferModel n m p) :
    horizontalBundleCoordinate v₀ v (horizontalBundleInverseFiber v₀ v x) = x := by
  change horizontalBundleFramePair v₀ v ((horizontalBundleFramePair v₀ v).inverse x) = x
  obtain ⟨e, he⟩ := hv
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply x

theorem horizontalBundleCoordinate_bijective {n m p : ℕ} (v₀ v : BalancedLocus n m p)
    (hv : v ∈ horizontalBundleFrameDomain v₀) :
    Function.Bijective (horizontalBundleCoordinate v₀ v) := by
  have hs : Function.Surjective (horizontalBundleCoordinate v₀ v) :=
    fun x => ⟨horizontalBundleInverseFiber v₀ v x, horizontalBundleCoordinate_inverse v₀ v hv x⟩
  have hd : Module.finrank ℝ (HorizontalFiber v) = Module.finrank ℝ (TransferModel n m p) :=
    ((quotientHorizontalTangentEquiv (balancedToMinimal v)).toLinearEquiv.restrictScalars ℝ).finrank_eq.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

theorem horizontalBundleInverse_coordinate {n m p : ℕ} (v₀ v : BalancedLocus n m p)
    (hv : v ∈ horizontalBundleFrameDomain v₀) (x : HorizontalFiber v) :
    horizontalBundleInverseFiber v₀ v (horizontalBundleCoordinate v₀ v x) = x := by
  apply (horizontalBundleCoordinate_bijective v₀ v hv).injective
  exact horizontalBundleCoordinate_inverse v₀ v hv _

noncomputable def horizontalBundleFrameEquiv {n m p : ℕ} (v₀ v : BalancedLocus n m p)
    (hv : v ∈ horizontalBundleFrameDomain v₀) : HorizontalFiber v ≃L[ℝ] TransferModel n m p :=
  ContinuousLinearEquiv.equivOfInverse' (horizontalBundleCoordinate v₀ v)
    (horizontalBundleInverseFiber v₀ v)
    (by apply ContinuousLinearMap.ext; intro x; exact horizontalBundleCoordinate_inverse v₀ v hv x)
    (by apply ContinuousLinearMap.ext; intro x; exact horizontalBundleInverse_coordinate v₀ v hv x)

end KempfNess.Realization
