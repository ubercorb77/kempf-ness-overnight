import KempfNess.HorizontalBundleEmbedding

/-! The actual balanced projection derivative gives a smooth horizontal-to-pullback map. -/

namespace KempfNess.Realization

open Bundle Topology
open scoped Topology Manifold Matrix.Norms.Elementwise

def horizontalBalancedProjectionMap (n m p : ℕ) :
    ContMDiffMap (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, TransferModel n m p))
      (BalancedLocus n m p) (TransferQuotient n m p) ⊤ :=
  ⟨balancedProjection, balancedProjection_contMDiff n m p⟩

noncomputable abbrev HorizontalQuotientPullback (n m p : ℕ) : BalancedLocus n m p → Type :=
  (horizontalBalancedProjectionMap n m p) *ᵖ
    (TangentSpace (𝓘(ℝ, TransferModel n m p)) (M := TransferQuotient n m p))

noncomputable abbrev HorizontalQuotientPullbackTotal (n m p : ℕ) :=
  TotalSpace (TransferModel n m p) (HorizontalQuotientPullback n m p)

theorem horizontalQuotientPullback_smoothBundle (n m p : ℕ) :
    ContMDiffVectorBundle ⊤ (TransferModel n m p) (HorizontalQuotientPullback n m p)
      (𝓘(ℝ, BalancedModel n m p)) := inferInstance

noncomputable def horizontalPullbackFiberEquiv {n m p : ℕ} (v : BalancedLocus n m p) :
    HorizontalFiber v ≃L[ℝ] HorizontalQuotientPullback n m p v :=
  horizontalBundleFrameEquiv v v (horizontalBundleFrameDomain_self v)

theorem horizontalPullbackFiberEquiv_apply {n m p : ℕ} (v : BalancedLocus n m p)
    (x : HorizontalFiber v) :
    horizontalPullbackFiberEquiv v x = quotientDerivative (balancedToMinimal v) x.val := rfl

theorem horizontalPullbackFiberEquiv_derivative {n m p : ℕ} (v : BalancedLocus n m p)
    (x : HorizontalFiber v) :
    horizontalPullbackFiberEquiv v x = balancedProjectionDerivative v (horizontalToBalancedCLM v x) := by
  rw [balancedProjectionDerivative_apply]
  change quotientDerivative (balancedToMinimal v) x.val =
    quotientDerivative (balancedToMinimal v)
      (balancedInclusionDerivative v (horizontalToBalancedCLM v x))
  rw [horizontalToBalancedCLM_coordinates]

noncomputable def horizontalToPullback {n m p : ℕ} (z : HorizontalTotalSpace n m p) :
    HorizontalQuotientPullbackTotal n m p := ⟨z.proj, horizontalPullbackFiberEquiv z.proj z.2⟩

noncomputable def horizontalFromPullback {n m p : ℕ} (z : HorizontalQuotientPullbackTotal n m p) :
    HorizontalTotalSpace n m p := ⟨z.proj, (horizontalPullbackFiberEquiv z.proj).symm z.2⟩

theorem horizontalFromPullback_toPullback {n m p : ℕ} (z : HorizontalTotalSpace n m p) :
    horizontalFromPullback (horizontalToPullback z) = z := by
  change TotalSpace.mk z.proj
    ((horizontalPullbackFiberEquiv z.proj).symm (horizontalPullbackFiberEquiv z.proj z.2)) = z
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem horizontalToPullback_fromPullback {n m p : ℕ} (z : HorizontalQuotientPullbackTotal n m p) :
    horizontalToPullback (horizontalFromPullback z) = z := by
  change TotalSpace.mk z.proj
    (horizontalPullbackFiberEquiv z.proj ((horizontalPullbackFiberEquiv z.proj).symm z.2)) = z
  rw [ContinuousLinearEquiv.apply_symm_apply]

noncomputable def horizontalPullbackEquiv (n m p : ℕ) :
    HorizontalTotalSpace n m p ≃ HorizontalQuotientPullbackTotal n m p where
  toFun := horizontalToPullback
  invFun := horizontalFromPullback
  left_inv := horizontalFromPullback_toPullback
  right_inv := horizontalToPullback_fromPullback

theorem horizontalToPullback_lift {n m p : ℕ} (z : HorizontalTotalSpace n m p) :
    Pullback.lift (horizontalBalancedProjectionMap n m p) (horizontalToPullback z) =
      tangentMap (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, TransferModel n m p))
        balancedProjection (horizontalToBalanced z) := by
  change TotalSpace.mk (balancedProjection z.proj) (horizontalPullbackFiberEquiv z.proj z.2) =
    TotalSpace.mk (balancedProjection z.proj)
      (balancedProjectionDerivative z.proj (horizontalToBalancedCLM z.proj z.2))
  rw [horizontalPullbackFiberEquiv_derivative]

theorem horizontalToPullback_contMDiff (n m p : ℕ) :
    ContMDiff ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p)))
      ((𝓘(ℝ, BalancedModel n m p)).prod (𝓘(ℝ, TransferModel n m p))) ⊤
      (@horizontalToPullback n m p) := by
  have ht := ((balancedProjection_contMDiff n m p).contMDiff_tangentMap
    (m := ⊤) (by simp)).comp (horizontalToBalanced_contMDiff n m p)
  intro z
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨Bundle.contMDiffAt_proj _, ?_⟩
  have h := (Bundle.contMDiffAt_totalSpace.mp (ht.contMDiffAt (x := z))).2
  convert h using 1
  funext w
  change (trivializationAt (TransferModel n m p)
    (TangentSpace (𝓘(ℝ, TransferModel n m p)) (M := TransferQuotient n m p))
    (balancedProjection z.proj)
    (Pullback.lift (horizontalBalancedProjectionMap n m p) (horizontalToPullback w))).2 = _
  rw [horizontalToPullback_lift]
  rfl

end KempfNess.Realization
