import KempfNess.HorizontalBundleInverse

/-! Local vector-bundle trivializations retain the inherited ambient total-space topology. -/

namespace KempfNess.Realization

open Bundle Topology
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable abbrev HorizontalTotalSpace (n m p : ℕ) :=
  TotalSpace (TransferModel n m p) (@HorizontalFiber n m p)

def horizontalBundleAmbient {n m p : ℕ} (z : HorizontalTotalSpace n m p) :
    BalancedLocus n m p × Ambient n m p := (z.proj, z.2.val)

noncomputable def horizontalBundleTopology (n m p : ℕ) :
    TopologicalSpace (HorizontalTotalSpace n m p) :=
  TopologicalSpace.induced horizontalBundleAmbient inferInstance

attribute [instance] horizontalBundleTopology

theorem horizontalBundleAmbient_isInducing (n m p : ℕ) :
    IsInducing (@horizontalBundleAmbient n m p) := .induced _

theorem horizontalBundleAmbient_injective (n m p : ℕ) :
    Function.Injective (@horizontalBundleAmbient n m p) := by
  rintro ⟨v, x⟩ ⟨w, y⟩ h
  have hv : v = w := congrArg Prod.fst h
  subst w
  have hx : x = y := Subtype.ext (congrArg Prod.snd h)
  subst y
  rfl

theorem horizontalBundleAmbient_isEmbedding (n m p : ℕ) :
    IsEmbedding (@horizontalBundleAmbient n m p) :=
  ⟨horizontalBundleAmbient_isInducing n m p, horizontalBundleAmbient_injective n m p⟩

theorem horizontalBundleProjection_continuous (n m p : ℕ) :
    Continuous (fun z : HorizontalTotalSpace n m p => z.proj) :=
  (horizontalBundleAmbient_isInducing n m p).continuous.fst

theorem horizontalBundleCoordinates_continuous (n m p : ℕ) :
    Continuous (fun z : HorizontalTotalSpace n m p => z.2.val) :=
  (horizontalBundleAmbient_isInducing n m p).continuous.snd

theorem horizontalBundleMk_isInducing {n m p : ℕ} (v : BalancedLocus n m p) :
    IsInducing (TotalSpace.mk v : HorizontalFiber v → HorizontalTotalSpace n m p) := by
  apply (horizontalBundleAmbient_isInducing n m p).of_comp_iff.mp
  exact isInducing_const_prod.mpr IsInducing.subtypeVal

noncomputable def horizontalBundleTrivialization {n m p : ℕ} (v₀ : BalancedLocus n m p) :
    Trivialization (TransferModel n m p) (π (TransferModel n m p) (@HorizontalFiber n m p)) where
  toFun z := (z.proj, horizontalBundleCoordinate v₀ z.proj z.2)
  invFun z := ⟨z.1, horizontalBundleInverseFiber v₀ z.1 z.2⟩
  source := (π (TransferModel n m p) (@HorizontalFiber n m p)) ⁻¹'
    horizontalBundleFrameDomain v₀
  target := horizontalBundleFrameDomain v₀ ×ˢ Set.univ
  map_source' _ hz := ⟨hz, trivial⟩
  map_target' _ hz := hz.1
  left_inv' z hz := by
    change TotalSpace.mk z.proj
      (horizontalBundleInverseFiber v₀ z.proj (horizontalBundleCoordinate v₀ z.proj z.2)) = z
    rw [horizontalBundleInverse_coordinate v₀ z.proj hz]
  right_inv' z hz := by
    apply Prod.ext
    · rfl
    · exact horizontalBundleCoordinate_inverse v₀ z.1 hz.1 z.2
  open_source := (horizontalBundleFrameDomain_open v₀).preimage
    (horizontalBundleProjection_continuous n m p)
  open_target := (horizontalBundleFrameDomain_open v₀).prod isOpen_univ
  continuousOn_toFun := ((horizontalBundleProjection_continuous n m p).prodMk
    ((horizontalBundleReferenceCoordinate v₀).continuous.comp
      (horizontalBundleCoordinates_continuous n m p))).continuousOn
  continuousOn_invFun := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply (horizontalBundleAmbient_isInducing n m p).continuousAt_iff.mpr
    exact continuousAt_fst.prodMk
      (((horizontalBundleFrameInverse_contMDiffAt v₀ z.1 hz.1).continuousAt.comp
        continuousAt_fst).clm_apply continuousAt_snd)
  baseSet := horizontalBundleFrameDomain v₀
  open_baseSet := horizontalBundleFrameDomain_open v₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

noncomputable def horizontalFiberBundle (n m p : ℕ) :
    FiberBundle (TransferModel n m p) (@HorizontalFiber n m p) where
  totalSpaceMk_isInducing' := horizontalBundleMk_isInducing
  trivializationAtlas' := Set.range horizontalBundleTrivialization
  trivializationAt' := horizontalBundleTrivialization
  mem_baseSet_trivializationAt' := horizontalBundleFrameDomain_self
  trivialization_mem_atlas' v := ⟨v, rfl⟩

attribute [instance] horizontalFiberBundle

end KempfNess.Realization
