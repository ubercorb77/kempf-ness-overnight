import KempfNess.LocalHorizontalBundle
import KempfNess.TangentBundleLocalCalculus

/-!
# Horizontal lifting in the original quotient tangent bundle

Local balanced sections are defined on the quotient and smooth on their
specified neighborhoods. Their actual derivatives yield the unique horizontal
lift there. The resulting lift is smooth at every tangent vector over that
neighborhood, with the original quotient tangent-bundle topology.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem balancedSectionFunction_derivative_rightInverse {n m p : ℕ}
    (v : BalancedLocus n m p) (q : TransferQuotient n m p) (hq : q ∈ balancedSectionDomain v) :
    (balancedProjectionDerivative (balancedSectionFunction v q)).comp
      (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p))
        (balancedSectionFunction v) q) = ContinuousLinearMap.id ℝ (TransferModel n m p) := by
  have hs := (balancedSection_spec v).2.2.1.contMDiffAt
    ((balancedSectionDomain v).isOpen.mem_nhds hq)
  have he : balancedProjection ∘ balancedSectionFunction v =ᶠ[𝓝 q] id := by
    filter_upwards [(balancedSectionDomain v).isOpen.mem_nhds hq] with y hy
    exact (balancedSection_spec v).2.2.2 y hy
  have hd := mfderiv_comp q
    ((balancedProjection_contMDiff n m p).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_id] at hd
  exact hd.symm

theorem balancedSectionFunction_horizontalLift {n m p : ℕ}
    (v : BalancedLocus n m p) (q : TransferQuotient n m p) (hq : q ∈ balancedSectionDomain v)
    (ζ : TransferModel n m p) :
    quotientHorizontalLift (balancedToMinimal (balancedSectionFunction v q)) ζ =
      (balancedRealization (balancedSectionFunction v q)).horizontalProjection
        (balancedSectionFunction v q).property.1.1
        (balancedTangentVector (balancedSectionFunction v q)
          (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p))
            (balancedSectionFunction v) q ζ)) := by
  let w := balancedSectionFunction v q
  let η := mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p))
    (balancedSectionFunction v) q ζ
  have hd : quotientDerivative (balancedToMinimal w) (balancedTangentVector w η).coordinates = ζ :=
    (balancedProjectionDerivative_apply w η).symm.trans
      (congrArg (fun L : TransferModel n m p →L[ℝ] TransferModel n m p => L ζ)
        (balancedSectionFunction_derivative_rightInverse v q hq))
  exact (congrArg (quotientHorizontalLift (balancedToMinimal w)) hd.symm).trans
    (quotientHorizontalLift_eq_projection (balancedToMinimal w) (balancedTangentVector w η))

theorem balancedSectionFunction_horizontalLift_contMDiffAt {n m p : ℕ}
    (v : BalancedLocus n m p)
    (z : TangentBundle (𝓘(ℝ, TransferModel n m p)) (TransferQuotient n m p))
    (hz : z.proj ∈ balancedSectionDomain v) :
    ContMDiffAt (𝓘(ℝ, TransferModel n m p)).tangent (𝓘(ℝ, Ambient n m p)) ⊤
      (fun w : TangentBundle (𝓘(ℝ, TransferModel n m p)) (TransferQuotient n m p) =>
        (quotientHorizontalLift (balancedToMinimal (balancedSectionFunction v w.proj))
          w.2).coordinates) z := by
  have hs := (balancedSection_spec v).2.2.1.contMDiffAt
    ((balancedSectionDomain v).isOpen.mem_nhds hz)
  have ht := contMDiffAt_tangentMap_of_analytic (𝓘(ℝ, TransferModel n m p))
    (𝓘(ℝ, BalancedModel n m p)) z hs
  have hi := (balanced_inclusion_contMDiff n m p).contMDiff_tangentMap (m := ⊤) (by simp)
  have hd : ContMDiffAt (𝓘(ℝ, TransferModel n m p)).tangent (𝓘(ℝ, Ambient n m p)) ⊤
      (fun w : TangentBundle (𝓘(ℝ, TransferModel n m p)) (TransferQuotient n m p) =>
        (balancedTangentVector (balancedSectionFunction v w.proj)
          (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p))
            (balancedSectionFunction v) w.proj w.2)).coordinates) z :=
    ((contMDiff_snd_tangentBundle_modelSpace (Ambient n m p)
      (𝓘(ℝ, Ambient n m p))).comp hi).contMDiffAt.comp z ht
  have hp := Bundle.contMDiff_proj (IB := 𝓘(ℝ, TransferModel n m p)) (n := ⊤)
    (F := TransferModel n m p)
    (TangentSpace (𝓘(ℝ, TransferModel n m p)) (M := TransferQuotient n m p))
  have hb : ContMDiffAt (𝓘(ℝ, TransferModel n m p)).tangent (𝓘(ℝ, Ambient n m p)) ⊤
      (fun w : TangentBundle (𝓘(ℝ, TransferModel n m p)) (TransferQuotient n m p) =>
        (balancedSectionFunction v w.proj).val) z :=
    (balanced_inclusion_contMDiff n m p).contMDiffAt.comp z (hs.comp z hp.contMDiffAt)
  have hP := (horizontalCoordinates_contDiffAt
    (balancedRealization (balancedSectionFunction v z.proj))
    (balancedSectionFunction v z.proj).property.1.1
    ((balancedTangentVector (balancedSectionFunction v z.proj)
      (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p))
        (balancedSectionFunction v) z.proj z.2)).coordinates)).contMDiffAt
  have h := hP.comp z (hb.prodMk_space hd)
  apply h.congr_of_eventuallyEq
  filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds
    ((balancedSectionDomain v).isOpen.mem_nhds hz)] with w hw
  rw [balancedSectionFunction_horizontalLift v w.proj hw]
  exact (horizontalCoordinates_eq_projection
    (balancedRealization (balancedSectionFunction v w.proj)) _
    (balancedSectionFunction v w.proj).property.1.1).symm

end KempfNess.Realization
