import KempfNess.BalancedSections
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth horizontal lifting along local balanced sections

The domain is the actual tangent bundle of an open quotient neighborhood.
Its fiber coordinates are not treated as a globally trivial bundle. Instead,
the tangent maps of the balanced section and inclusion give a smooth ambient
variation; the native horizontal projector then gives the unique lift.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem balancedSection_tangentCoordinates_contMDiff {n m p : ℕ}
    (v : BalancedLocus n m p) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)).tangent (𝓘(ℝ, Ambient n m p)) ⊤
      (fun z : TangentBundle (𝓘(ℝ, TransferModel n m p)) (balancedSectionDomain v) =>
        (balancedTangentVector (balancedSection v z.proj)
          (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, BalancedModel n m p))
            (balancedSection v) z.proj z.2)).coordinates) := by
  have hs := (balancedSection_contMDiff v).contMDiff_tangentMap (m := ⊤) (by simp)
  have hi := (balanced_inclusion_contMDiff n m p).contMDiff_tangentMap (m := ⊤) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace (Ambient n m p)
    (𝓘(ℝ, Ambient n m p))).comp (hi.comp hs)

theorem balancedSection_horizontalLift_contMDiff {n m p : ℕ}
    (v : BalancedLocus n m p) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)).tangent (𝓘(ℝ, Ambient n m p)) ⊤
      (fun z : TangentBundle (𝓘(ℝ, TransferModel n m p)) (balancedSectionDomain v) =>
        (quotientHorizontalLift (balancedToMinimal (balancedSection v z.proj)) z.2).coordinates) := by
  have hb : ContMDiff (𝓘(ℝ, TransferModel n m p)).tangent (𝓘(ℝ, Ambient n m p)) ⊤
      (fun z : TangentBundle (𝓘(ℝ, TransferModel n m p)) (balancedSectionDomain v) =>
        (balancedSection v z.proj).val) :=
    (balanced_inclusion_contMDiff n m p).comp
      ((balancedSection_contMDiff v).comp (Bundle.contMDiff_proj _))
  have h := horizontalCoordinates_contMDiff (𝓘(ℝ, TransferModel n m p)).tangent
    _ _ hb (balancedSection_tangentCoordinates_contMDiff v)
    (fun z => (balancedSection v z.proj).property.1.1)
  convert h using 1
  funext z
  rw [balancedSection_horizontalLift]
  exact (horizontalCoordinates_eq_projection (balancedRealization (balancedSection v z.proj))
    _ (balancedSection v z.proj).property.1.1).symm

end KempfNess.Realization
