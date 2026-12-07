import KempfNess.HorizontalBundlePullback

/-! Invertible local operators prove the native horizontal lift smooth in pullback charts. -/

namespace KempfNess.Realization

open Bundle Topology
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def horizontalPullbackMatrix {n m p : ℕ} (v₀ v : BalancedLocus n m p) :
    TransferModel n m p →L[ℝ] TransferModel n m p :=
  ((trivializationAt (TransferModel n m p) (HorizontalQuotientPullback n m p) v₀).continuousLinearMapAt ℝ v).comp
      ((horizontalPullbackFiberEquiv v).toContinuousLinearMap.comp
        (horizontalBundleInverseFiber v₀ v))

theorem horizontalPullbackMatrix_contMDiffAt {n m p : ℕ} (v₀ : BalancedLocus n m p) :
    ContMDiffAt (𝓘(ℝ, BalancedModel n m p))
      (𝓘(ℝ, TransferModel n m p →L[ℝ] TransferModel n m p)) ⊤
      (horizontalPullbackMatrix v₀) v₀ := by
  apply contMDiffAt_clm_of_apply (𝓘(ℝ, BalancedModel n m p))
  intro ξ
  let f : BalancedLocus n m p → HorizontalTotalSpace n m p :=
    fun v => ⟨v, horizontalBundleInverseFiber v₀ v ξ⟩
  have hf : ContMDiffAt (𝓘(ℝ, BalancedModel n m p))
      ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p))) ⊤ f v₀ := by
    apply (horizontalBundle_contMDiffAt_iff _).mpr
    exact ⟨contMDiffAt_id, (horizontalBundleFrameInverse_contMDiffAt v₀ v₀
      (horizontalBundleFrameDomain_self v₀)).clm_apply contMDiffAt_const⟩
  have ht := (horizontalToPullback_contMDiff n m p).contMDiffAt.comp v₀ hf
  have hc := (Bundle.contMDiffAt_totalSpace.mp ht).2
  let e := trivializationAt (TransferModel n m p) (HorizontalQuotientPullback n m p) v₀
  have he : v₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ v₀
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  change e.continuousLinearMapAt ℝ v
    (horizontalPullbackFiberEquiv v (horizontalBundleInverseFiber v₀ v ξ)) =
      (e ⟨v, horizontalPullbackFiberEquiv v (horizontalBundleInverseFiber v₀ v ξ)⟩).2
  rw [Trivialization.continuousLinearMapAt_apply, e.coe_linearMapAt_of_mem hv]

theorem horizontalPullbackMatrix_isInvertible {n m p : ℕ} (v₀ v : BalancedLocus n m p)
    (hvH : v ∈ horizontalBundleFrameDomain v₀)
    (hvQ : v ∈ (trivializationAt (TransferModel n m p)
      (HorizontalQuotientPullback n m p) v₀).baseSet) :
    (horizontalPullbackMatrix v₀ v).IsInvertible := by
  let e := trivializationAt (TransferModel n m p) (HorizontalQuotientPullback n m p) v₀
  refine ⟨((horizontalBundleFrameEquiv v₀ v hvH).symm.trans
    (horizontalPullbackFiberEquiv v)).trans (e.continuousLinearEquivAt ℝ v hvQ), ?_⟩
  apply ContinuousLinearMap.ext
  intro ξ
  exact congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hvQ)
    (horizontalPullbackFiberEquiv v (horizontalBundleInverseFiber v₀ v ξ))

theorem horizontalPullbackMatrix_inverse_coordinates {n m p : ℕ} (v₀ : BalancedLocus n m p)
    (z : HorizontalQuotientPullbackTotal n m p)
    (hzH : z.proj ∈ horizontalBundleFrameDomain v₀)
    (hzQ : z.proj ∈ (trivializationAt (TransferModel n m p)
      (HorizontalQuotientPullback n m p) v₀).baseSet) :
    horizontalBundleCoordinate v₀ z.proj (horizontalFromPullback z).2 =
      (horizontalPullbackMatrix v₀ z.proj).inverse
        ((trivializationAt (TransferModel n m p) (HorizontalQuotientPullback n m p) v₀) z).2 := by
  symm
  apply (horizontalPullbackMatrix_isInvertible v₀ z.proj hzH hzQ).inverse_apply_eq.mpr
  symm
  change (trivializationAt (TransferModel n m p) (HorizontalQuotientPullback n m p) v₀).continuousLinearMapAt ℝ z.proj
      (horizontalPullbackFiberEquiv z.proj (horizontalBundleInverseFiber v₀ z.proj
        (horizontalBundleCoordinate v₀ z.proj (horizontalFromPullback z).2))) = _
  rw [horizontalBundleInverse_coordinate v₀ z.proj hzH]
  change (trivializationAt (TransferModel n m p) (HorizontalQuotientPullback n m p) v₀).continuousLinearMapAt ℝ z.proj
      (horizontalPullbackFiberEquiv z.proj ((horizontalPullbackFiberEquiv z.proj).symm z.2)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ hzQ]

theorem horizontalFromPullback_contMDiff (n m p : ℕ) :
    ContMDiff ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p))) ⊤
      (@horizontalFromPullback n m p) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace.mpr
  have hp := Bundle.contMDiffAt_proj (IB := 𝓘(ℝ, BalancedModel n m p)) (n := ⊤)
    (F := TransferModel n m p) (HorizontalQuotientPullback n m p) (p := z)
  refine ⟨hp, ?_⟩
  have hc := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id (I := (𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      (x := z) (n := ⊤))).2
  let e := trivializationAt (TransferModel n m p) (HorizontalQuotientPullback n m p) z.proj
  have he : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ z.proj
  have ha := (horizontalPullbackMatrix_contMDiffAt z.proj).comp z hp
  have hi := (horizontalPullbackMatrix_isInvertible z.proj z.proj
    (horizontalBundleFrameDomain_self z.proj) he).contDiffAt_map_inverse.contMDiffAt.comp z ha
  apply (hi.clm_apply hc).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.preimage_mem_nhds
      ((horizontalBundleFrameDomain_open z.proj).mem_nhds
        (horizontalBundleFrameDomain_self z.proj)),
    hp.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with w hwH hwQ
  exact horizontalPullbackMatrix_inverse_coordinates z.proj w hwH hwQ

theorem horizontalFromPullback_native {n m p : ℕ} (z : HorizontalQuotientPullbackTotal n m p) :
    (horizontalFromPullback z).2.val =
      (quotientHorizontalLift (balancedToMinimal z.proj) z.2).coordinates := by
  have hd : quotientDerivative (balancedToMinimal z.proj) (horizontalFromPullback z).2.val = z.2 :=
    (horizontalPullbackFiberEquiv z.proj).apply_symm_apply z.2
  exact (congrArg coordinates (quotientHorizontalLift_eq_of_lift (balancedToMinimal z.proj) z.2
    ((coordinateEquiv n m p).symm (horizontalFromPullback z).2.val) hd
      (horizontalFromPullback z).2.property)).symm

end KempfNess.Realization
