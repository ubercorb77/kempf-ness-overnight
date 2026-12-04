import KempfNess.BalancedEmbedding
import KempfNess.UnitaryTangent
import KempfNess.TransferLifts
import KempfNess.BalancedFiber

/-!
# Horizontal and vertical vectors in the actual balanced tangent space

The ambient derivative identifies the manifold tangent space with native
realization variations. In this identification, vertical vectors are exactly
actual unitary-orbit velocities and the kernel of the transfer variation.
Horizontal vectors are exactly their real Frobenius orthogonal complement,
and every transfer variation has a unique horizontal manifold tangent lift.
This does not yet construct the transfer quotient manifold or its metric tensor.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def balancedTangentVector {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) : KempfNess.Realization n m p :=
  (coordinateEquiv n m p).symm (balancedInclusionDerivative v ξ)

theorem balancedTangentVector_coordinates {n m p : ℕ} (v : BalancedLocus n m p)
    (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedTangentVector v ξ).coordinates = balancedInclusionDerivative v ξ := rfl

theorem balancedTangentVector_injective {n m p : ℕ} (v : BalancedLocus n m p) :
    Function.Injective (balancedTangentVector v) := by
  intro ξ η h
  exact balancedInclusionDerivative_injective v (congrArg coordinates h)

theorem balancedTangentVector_momentVariation_zero {n m p : ℕ}
    (v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedRealization v).momentVariation (balancedTangentVector v ξ) = 0 := by
  apply (momentDerivative_zero_iff _ _).mp
  change (balancedRealization v).momentDerivative (balancedInclusionDerivative v ξ) = 0
  exact congrArg (fun L => L ξ) (momentDerivative_comp_balancedInclusionDerivative v)

theorem exists_balancedTangentVector_iff {n m p : ℕ}
    (v : BalancedLocus n m p) (w : KempfNess.Realization n m p) :
    (∃ ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v, balancedTangentVector v ξ = w) ↔
      (balancedRealization v).momentVariation w = 0 := by
  constructor
  · rintro ⟨ξ, rfl⟩
    exact balancedTangentVector_momentVariation_zero v ξ
  · intro hw
    let z : LinearMap.ker (balancedRealization v).momentDerivative :=
      ⟨w.coordinates, (momentDerivative_zero_iff _ _).mpr hw⟩
    refine ⟨(balancedTangentEquiv v).symm z, ?_⟩
    apply (coordinateEquiv n m p).injective
    exact congrArg Subtype.val ((balancedTangentEquiv v).apply_symm_apply z)

theorem balanced_vertical_iff_transferVariation_zero {n m p : ℕ}
    (v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedRealization v).IsUnitaryOrbitVelocity (balancedTangentVector v ξ) ↔
      (balancedRealization v).rationalTransferVariation (balancedTangentVector v ξ) = 0 := by
  rw [unitaryOrbitVelocity_iff, rationalTransferVariation_zero_iff_existsUnique_tangent
    (balancedRealization v) (balancedTangentVector v ξ) v.property.1]
  constructor
  · rintro ⟨X, _, hX⟩
    refine ⟨X, hX, ?_⟩
    intro Y hY
    exact orbitTangent_injective (balancedRealization v) v.property.1.1 (hY.trans hX.symm)
  · rintro ⟨X, hX, _⟩
    refine ⟨X, ?_, hX⟩
    apply (momentVariation_tangent_zero_iff (balancedRealization v) v.property.1.1
      v.property.2 X).mp
    rw [hX]
    exact balancedTangentVector_momentVariation_zero v ξ

theorem balanced_horizontal_iff_orthogonal_unitary {n m p : ℕ}
    (v : BalancedLocus n m p) (ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v) :
    (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0 ↔
      ∀ w : KempfNess.Realization n m p,
        (balancedRealization v).IsUnitaryOrbitVelocity w →
          (w.frobenius (balancedTangentVector v ξ)).re = 0 := by
  rw [adjoint_zero_iff_level_kernel_orthogonal_skew, moment_fderiv_apply,
    balancedTangentVector_momentVariation_zero]
  simp only [true_and]
  constructor
  · intro h w hw
    obtain ⟨X, hX, rfl⟩ := (unitaryOrbitVelocity_iff _ _).mp hw
    exact h X hX
  · intro h X hX
    exact h _ ((unitaryOrbitVelocity_iff _ _).mpr ⟨X, hX, rfl⟩)

theorem balanced_existsUnique_horizontal_transfer_lift {n m p : ℕ}
    (v : BalancedLocus n m p) (w : KempfNess.Realization n m p) :
    ∃! ξ : TangentSpace (𝓘(ℝ, BalancedModel n m p)) v,
      (balancedRealization v).rationalTransferVariation (balancedTangentVector v ξ) =
        (balancedRealization v).rationalTransferVariation w ∧
      (balancedRealization v).orbitAdjoint (balancedTangentVector v ξ) = 0 := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_horizontal_transfer_lift (balancedRealization v) w
    v.property.1
  have hm : (balancedRealization v).momentVariation u = 0 := by
    simp only [momentVariation, hu.2, Matrix.conjTranspose_zero, zero_add]
  obtain ⟨ξ, hξ⟩ := (exists_balancedTangentVector_iff v u).mpr hm
  refine ⟨ξ, ?_, ?_⟩
  · simpa only [hξ] using hu
  · intro η hη
    apply balancedTangentVector_injective v
    exact (huniq _ hη).trans hξ.symm

theorem balanced_manifold_compact_free_fibers (n m p : ℕ) :
    IsManifold (𝓘(ℝ, BalancedModel n m p)) ⊤ (BalancedLocus n m p) ∧
      ∀ v : BalancedLocus n m p,
        IsCompact (balancedOrbitSet (balancedRealization v)) ∧
        unitaryOrbitSet (balancedRealization v) = balancedOrbitSet (balancedRealization v) ∧
        Function.Injective (fun u : Matrix.unitaryGroup (Fin n) ℂ =>
          (gauge (unitary.toUnits u) (balancedRealization v)).coordinates) := by
  refine ⟨balanced_isManifold n m p, ?_⟩
  intro v
  exact ⟨balancedOrbitSet_isCompact_of_balanced _ v.property.1 v.property.2,
    unitaryOrbitSet_eq_balancedOrbitSet _ v.property.1 v.property.2,
    unitary_orbit_injective _ v.property.1⟩

end KempfNess.Realization
