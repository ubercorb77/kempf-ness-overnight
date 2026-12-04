import KempfNess.BalancedManifold
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The balanced manifold is immersed in the ambient realization space

The derivative used here is mathlib's manifold derivative of the actual
subtype inclusion. It is injective and its image is exactly the kernel of
the actual moment derivative. The resulting continuous linear equivalence
identifies the manifold tangent space with that concrete matrix subspace.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

def balancedRealization {n m p : ℕ} (v : BalancedLocus n m p) : KempfNess.Realization n m p :=
  (coordinateEquiv n m p).symm v.val

theorem balancedRealization_coordinates {n m p : ℕ} (v : BalancedLocus n m p) :
    (balancedRealization v).coordinates = v.val := rfl

noncomputable def balancedInclusionDerivative {n m p : ℕ} (v : BalancedLocus n m p) :
    BalancedModel n m p →L[ℝ] Ambient n m p :=
  mfderiv (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, Ambient n m p)) Subtype.val v

theorem balancedInclusionDerivative_eq_fderiv {n m p : ℕ} (v : BalancedLocus n m p) :
    balancedInclusionDerivative v =
      fderiv ℝ (fun y => ((balancedChart v).symm y).val) 0 := by
  have hd := (balanced_inclusion_contMDiff n m p).mdifferentiableAt (x := v) (by simp)
  change mfderiv (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, Ambient n m p)) Subtype.val v = _
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, balanced_chartAt, balancedChart_self,
    fderivWithin_univ]
  rfl

theorem balancedChart_zero_mem_target {n m p : ℕ} (v : BalancedLocus n m p) :
    (0 : BalancedModel n m p) ∈ (balancedChart v).target := by
  simpa only [balancedChart_self] using
    (balancedChart v).map_source (balancedChart_mem_source v)

theorem balancedChart_symm_zero {n m p : ℕ} (v : BalancedLocus n m p) :
    (balancedChart v).symm 0 = v := by
  rw [← balancedChart_self v]
  exact (balancedChart v).left_inv (balancedChart_mem_source v)

theorem balancedChart_inv_hasFDerivAt {n m p : ℕ} (v : BalancedLocus n m p) :
    HasFDerivAt (fun y => ((balancedChart v).symm y).val)
      (balancedInclusionDerivative v) 0 := by
  rw [balancedInclusionDerivative_eq_fderiv]
  have hs := (balancedChart_inv_contDiff v).contDiffAt
    ((balancedChart v).open_target.mem_nhds (balancedChart_zero_mem_target v))
  exact (hs.differentiableAt (by simp)).hasFDerivAt

theorem balancedInclusionDerivative_left_inverse {n m p : ℕ} (v : BalancedLocus n m p) :
    (fderiv ℝ (fun x => (balancedAmbientChart v x).2) v.val).comp
      (balancedInclusionDerivative v) = ContinuousLinearMap.id ℝ (BalancedModel n m p) := by
  let f : BalancedModel n m p → Ambient n m p := fun y => ((balancedChart v).symm y).val
  let g : Ambient n m p → BalancedModel n m p := fun x => (balancedAmbientChart v x).2
  have hg : HasFDerivAt g (fderiv ℝ g v.val) (f 0) := by
    change HasFDerivAt g (fderiv ℝ g v.val) ((balancedChart v).symm 0).val
    rw [balancedChart_symm_zero]
    exact ((balancedAmbientChart_spec v).2.2.2.2.1.snd.differentiable (by simp) v.val).hasFDerivAt
  have hd := hg.comp 0 (balancedChart_inv_hasFDerivAt v)
  have he : g ∘ f =ᶠ[𝓝 (0 : BalancedModel n m p)] id := by
    filter_upwards [(balancedChart v).open_target.mem_nhds (balancedChart_zero_mem_target v)]
      with y hy
    change balancedChart v ((balancedChart v).symm y) = y
    exact (balancedChart v).right_inv hy
  exact (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id _)

theorem balancedInclusionDerivative_injective {n m p : ℕ} (v : BalancedLocus n m p) :
    Function.Injective (balancedInclusionDerivative v) := by
  intro x y hxy
  have h := congrArg (fderiv ℝ (fun z => (balancedAmbientChart v z).2) v.val) hxy
  simpa only [← ContinuousLinearMap.comp_apply, balancedInclusionDerivative_left_inverse,
    ContinuousLinearMap.id_apply] using h

theorem momentDerivative_comp_balancedInclusionDerivative {n m p : ℕ}
    (v : BalancedLocus n m p) :
    (balancedRealization v).momentDerivative.comp (balancedInclusionDerivative v) = 0 := by
  let f : BalancedModel n m p → Ambient n m p := fun y => ((balancedChart v).symm y).val
  have hm : HasFDerivAt momentHermitian (balancedRealization v).momentDerivative (f 0) := by
    change HasFDerivAt momentHermitian _ ((balancedChart v).symm 0).val
    rw [balancedChart_symm_zero]
    exact momentHermitian_hasFDerivAt (balancedRealization v)
  have hd := hm.comp 0 (balancedChart_inv_hasFDerivAt v)
  have he : momentHermitian ∘ f = (fun _ : BalancedModel n m p => (0 : HermitianMatrix n)) := by
    funext y
    exact (momentHermitian_zero_iff _).mpr ((balancedChart v).symm y).property.2
  rw [he] at hd
  exact hd.unique (hasFDerivAt_const _ _)

theorem balancedInclusionDerivative_range_le {n m p : ℕ} (v : BalancedLocus n m p) :
    LinearMap.range (balancedInclusionDerivative v) ≤
      LinearMap.ker (balancedRealization v).momentDerivative := by
  rintro x ⟨y, rfl⟩
  exact congrArg (fun L => L y) (momentDerivative_comp_balancedInclusionDerivative v)

theorem balancedInclusionDerivative_range {n m p : ℕ} (v : BalancedLocus n m p) :
    LinearMap.range (balancedInclusionDerivative v) =
      LinearMap.ker (balancedRealization v).momentDerivative := by
  apply Submodule.eq_of_le_of_finrank_eq (balancedInclusionDerivative_range_le v)
  change Module.finrank ℝ (LinearMap.range (balancedInclusionDerivative v).toLinearMap) = _
  rw [LinearMap.finrank_range_of_inj (balancedInclusionDerivative_injective v)]
  exact (balancedModel_finrank n m p).trans
    (momentDerivative_kernel_finrank (balancedRealization v) v.property.1.1).symm

noncomputable def balancedTangentEquiv {n m p : ℕ} (v : BalancedLocus n m p) :
    TangentSpace (𝓘(ℝ, BalancedModel n m p)) v ≃L[ℝ]
      LinearMap.ker (balancedRealization v).momentDerivative := by
  let J : BalancedModel n m p →ₗ[ℝ] LinearMap.ker (balancedRealization v).momentDerivative :=
    (balancedInclusionDerivative v).toLinearMap.codRestrict _
      (fun y => balancedInclusionDerivative_range_le v ⟨y, rfl⟩)
  have hJ : Function.Bijective J := by
    constructor
    · intro x y hxy
      exact balancedInclusionDerivative_injective v (congrArg Subtype.val hxy)
    · intro w
      have hw : w.val ∈ LinearMap.range (balancedInclusionDerivative v) := by
        rw [balancedInclusionDerivative_range]
        exact w.property
      obtain ⟨y, hy⟩ := hw
      exact ⟨y, Subtype.ext hy⟩
  exact (LinearEquiv.ofBijective J hJ).toContinuousLinearEquiv

theorem balancedTangentEquiv_coe {n m p : ℕ} (v : BalancedLocus n m p)
    (x : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedTangentEquiv v x : Ambient n m p) = balancedInclusionDerivative v x := rfl

end KempfNess.Realization
