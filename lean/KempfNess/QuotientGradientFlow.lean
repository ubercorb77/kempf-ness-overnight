import KempfNess.QuotientGradient
import KempfNess.MinimalLossCoordinates

/-!
# The closed quotient evolution equation

For a trajectory in the open minimal locus, the Euclidean learning equation
is expressed by its actual manifold derivative in ambient coordinates.
The moment is constant along that equation. A balanced initial point
therefore remains balanced, and the actual derivative of the projected
trajectory is exactly minus the quotient metric gradient. The final
statement allows every smooth real loss, not only analytic losses.

These statements concern trajectories on their intervals of definition;
they do not assert existence for all time or convergence of the flow.
-/

namespace KempfNess.Realization

open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

theorem minimalCurve_hasDerivAt_coordinates {n m p : ℕ} (v : ℝ → MinimalLocus n m p)
    (t : ℝ) (hv : MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t) :
    HasDerivAt (fun s => (v s).val)
      (mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ)) t := by
  have hi := (contMDiff_subtype_val (I := 𝓘(ℝ, Ambient n m p)) (n := ⊤)
    (U := minimalOpenSet n m p)).mdifferentiableAt (x := v t) (by simp)
  have hid : HasMFDerivAt (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, Ambient n m p))
      (Subtype.val : MinimalLocus n m p → Ambient n m p) (v t)
        (ContinuousLinearMap.id ℝ (Ambient n m p)) := by
    convert hi.hasMFDerivAt using 1
    exact (openInclusion_mfderiv (𝕜 := ℝ) (minimalOpenSet n m p) (v t)).symm
  exact (hid.comp t hv.hasMFDerivAt).hasFDerivAt.hasDerivAt

theorem minimalGradientFlow_moment_hasDerivAt_zero {n m p : ℕ}
    (E : TransferQuotient n m p → ℝ) (v : ℝ → MinimalLocus n m p) (t : ℝ)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk (v t)))
    (hv : MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t)
    (hflow : mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) = -(minimalLossGradient E (v t)).coordinates) :
    HasDerivAt (fun s => (minimalRealization (v s)).moment) 0 t := by
  have hc := minimalCurve_hasDerivAt_coordinates v t hv
  rw [hflow] at hc
  have hd := ((momentCoordinates_contDiff n m p).differentiable (by simp)
    (v t).val).hasFDerivAt.comp_hasDerivAt t hc
  have hz : fderiv ℝ momentCoordinates (v t).val (-(minimalLossGradient E (v t)).coordinates) = 0 := by
    rw [map_neg]
    change -fderiv ℝ momentCoordinates (minimalRealization (v t)).coordinates
      (minimalLossGradient E (v t)).coordinates = 0
    rw [moment_fderiv_apply, minimalLossGradient_momentVariation_zero E (v t) hE, neg_zero]
  rw [hz] at hd
  exact hd

theorem minimalGradientFlow_moment_constant {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : ℝ → MinimalLocus n m p) (I : Set ℝ) (hI : Convex ℝ I)
    (hE : ∀ t ∈ I, MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk (v t)))
    (hv : ∀ t ∈ I, MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t)
    (hflow : ∀ t ∈ I, mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) =
      -(minimalLossGradient E (v t)).coordinates)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
    (minimalRealization (v a)).moment = (minimalRealization (v b)).moment := by
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun s => (minimalRealization (v s)).moment) 0 I t :=
    fun t ht => (minimalGradientFlow_moment_hasDerivAt_zero E v t (hE t ht) (hv t ht)
      (hflow t ht)).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => (show ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ (0 : ℝ) by simp)) hI ha hb
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))).symm

theorem minimalGradientFlow_stays_balanced {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : ℝ → MinimalLocus n m p) (I : Set ℝ) (hI : Convex ℝ I)
    (hE : ∀ t ∈ I, MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk (v t)))
    (hv : ∀ t ∈ I, MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t)
    (hflow : ∀ t ∈ I, mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) =
      -(minimalLossGradient E (v t)).coordinates)
    (a : ℝ) (ha : a ∈ I) (hbal : (minimalRealization (v a)).MomentZero)
    (t : ℝ) (ht : t ∈ I) : (minimalRealization (v t)).MomentZero := by
  change (minimalRealization (v t)).moment = 0
  rw [← minimalGradientFlow_moment_constant E v I hI hE hv hflow a t ha ht]
  exact hbal

theorem minimalGradientFlow_projects_at {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (v : ℝ → MinimalLocus n m p) (t : ℝ)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk (v t)))
    (hv : MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t)
    (hflow : mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) = -(minimalLossGradient E (v t)).coordinates)
    (hbal : (minimalRealization (v t)).MomentZero) :
    mfderiv (𝓘(ℝ)) (𝓘(ℝ, TransferModel n m p)) (transferQuotientMk ∘ v) t (1 : ℝ) =
      -quotientGradient E (transferQuotientMk (v t)) := by
  let w : BalancedLocus n m p := ⟨(v t).val, (v t).property, hbal⟩
  have hg := quotientGradient_projection E w hE
  rw [mfderiv_comp t ((transferQuotientMk_real_contMDiff n m p).mdifferentiableAt (by simp)) hv,
    transferQuotientMk_real_mfderiv]
  change quotientDerivative (v t) (mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ)) = _
  rw [hflow, map_neg]
  exact congrArg Neg.neg hg

theorem smooth_quotient_gradient_flow {n m p : ℕ} (E : TransferQuotient n m p → ℝ)
    (hE : ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) ∞ E)
    (v : ℝ → MinimalLocus n m p) (I : Set ℝ) (hI : Convex ℝ I)
    (hv : ∀ t ∈ I, MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t)
    (hflow : ∀ t ∈ I, mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) =
      -(minimalLossGradient E (v t)).coordinates)
    (a : ℝ) (ha : a ∈ I) (hbal : (minimalRealization (v a)).MomentZero) :
    (∀ t ∈ I, (minimalRealization (v t)).MomentZero) ∧
      ∀ t ∈ I, mfderiv (𝓘(ℝ)) (𝓘(ℝ, TransferModel n m p)) (transferQuotientMk ∘ v) t (1 : ℝ) =
        -quotientGradient E (transferQuotientMk (v t)) := by
  have he : ∀ t ∈ I, MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk (v t)) :=
    fun _ _ => hE.mdifferentiableAt (by simp)
  have hb := minimalGradientFlow_stays_balanced E v I hI he hv hflow a ha hbal
  exact ⟨hb, fun t ht => minimalGradientFlow_projects_at E v t (he t ht) (hv t ht) (hflow t ht) (hb t ht)⟩

end KempfNess.Realization
