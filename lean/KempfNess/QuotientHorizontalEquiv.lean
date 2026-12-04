import KempfNess.QuotientTangentEnergy
import KempfNess.Learning

/-!
# Linear identification of quotient tangents and horizontal lifts

The unique horizontal lift is complex linear. Its coordinate map gives a
continuous linear equivalence between the actual quotient tangent space and
the concrete adjoint kernel, of dimension n(m+p). This is a proved pointwise
equivalence; smooth variation over the base is still a separate obligation.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem orbitAdjoint_add {n m p : ℕ} (v w z : KempfNess.Realization n m p) :
    v.orbitAdjoint (w.add z) = v.orbitAdjoint w + v.orbitAdjoint z := by
  simp only [orbitAdjoint, add, Matrix.add_mul, Matrix.mul_add]
  abel

theorem quotientHorizontalLift_add {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ η : TransferModel n m p) :
    quotientHorizontalLift v (ξ + η) = (quotientHorizontalLift v ξ).add (quotientHorizontalLift v η) := by
  apply quotientHorizontalLift_eq_of_lift
  · change quotientDerivative v
      ((quotientHorizontalLift v ξ).coordinates + (quotientHorizontalLift v η).coordinates) = ξ + η
    rw [map_add, (quotientHorizontalLift_spec v ξ).1, (quotientHorizontalLift_spec v η).1]
  · rw [orbitAdjoint_add, (quotientHorizontalLift_spec v ξ).2,
      (quotientHorizontalLift_spec v η).2, add_zero]

theorem quotientHorizontalLift_smul {n m p : ℕ} (v : MinimalLocus n m p)
    (a : ℂ) (ξ : TransferModel n m p) :
    quotientHorizontalLift v (a • ξ) = (quotientHorizontalLift v ξ).smul a := by
  apply quotientHorizontalLift_eq_of_lift
  · change quotientDerivative v (a • (quotientHorizontalLift v ξ).coordinates) = a • ξ
    rw [map_smul, (quotientHorizontalLift_spec v ξ).1]
  · rw [orbitAdjoint_smul, (quotientHorizontalLift_spec v ξ).2, smul_zero]

noncomputable def quotientHorizontalLiftLinearMap {n m p : ℕ} (v : MinimalLocus n m p) :
    TransferModel n m p →ₗ[ℂ] Ambient n m p where
  toFun ξ := (quotientHorizontalLift v ξ).coordinates
  map_add' ξ η := congrArg coordinates (quotientHorizontalLift_add v ξ η)
  map_smul' a ξ := congrArg coordinates (quotientHorizontalLift_smul v a ξ)

noncomputable def quotientHorizontalLiftCLM {n m p : ℕ} (v : MinimalLocus n m p) :
    TransferModel n m p →L[ℂ] Ambient n m p :=
  (quotientHorizontalLiftLinearMap v).toContinuousLinearMap

theorem quotientHorizontalLiftCLM_apply {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TransferModel n m p) :
    quotientHorizontalLiftCLM v ξ = (quotientHorizontalLift v ξ).coordinates := rfl

theorem quotientDerivative_comp_horizontalLift {n m p : ℕ} (v : MinimalLocus n m p) :
    (quotientDerivative v).comp (quotientHorizontalLiftCLM v) =
      ContinuousLinearMap.id ℂ (TransferModel n m p) := by
  apply ContinuousLinearMap.ext
  intro ξ
  exact (quotientHorizontalLift_spec v ξ).1

noncomputable def orbitAdjointCoordinatesLinearMap {n m p : ℕ}
    (v : KempfNess.Realization n m p) : Ambient n m p →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := v.orbitAdjoint ((coordinateEquiv n m p).symm x)
  map_add' x y := orbitAdjoint_add v ((coordinateEquiv n m p).symm x) ((coordinateEquiv n m p).symm y)
  map_smul' a x := orbitAdjoint_smul v ((coordinateEquiv n m p).symm x) a

noncomputable def quotientHorizontalSpace {n m p : ℕ} (v : MinimalLocus n m p) :
    Submodule ℂ (Ambient n m p) := LinearMap.ker (orbitAdjointCoordinatesLinearMap (minimalRealization v))

noncomputable def quotientHorizontalTangentEquiv {n m p : ℕ} (v : MinimalLocus n m p) :
    TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v) ≃L[ℂ]
      quotientHorizontalSpace v := by
  let J : TransferModel n m p →ₗ[ℂ] quotientHorizontalSpace v :=
    (quotientHorizontalLiftLinearMap v).codRestrict _ (fun ξ => (quotientHorizontalLift_spec v ξ).2)
  have hJ : Function.Bijective J := by
    constructor
    · intro ξ η he
      have h := congrArg (fun x : quotientHorizontalSpace v => quotientDerivative v x.val) he
      exact ((quotientHorizontalLift_spec v ξ).1).symm.trans
        (h.trans (quotientHorizontalLift_spec v η).1)
    · intro w
      refine ⟨quotientDerivative v w.val, ?_⟩
      apply Subtype.ext
      exact congrArg coordinates (quotientHorizontalLift_eq_of_lift v _
        ((coordinateEquiv n m p).symm w.val) rfl w.property)
  exact (LinearEquiv.ofBijective J hJ).toContinuousLinearEquiv

theorem quotientHorizontalTangentEquiv_coe {n m p : ℕ} (v : MinimalLocus n m p)
    (ξ : TangentSpace (𝓘(ℂ, TransferModel n m p)) (transferQuotientMk v)) :
    (quotientHorizontalTangentEquiv v ξ : Ambient n m p) =
      (quotientHorizontalLift v ξ).coordinates := rfl

theorem quotientHorizontalSpace_finrank {n m p : ℕ} (v : MinimalLocus n m p) :
    Module.finrank ℂ (quotientHorizontalSpace v) = n * (m + p) :=
  (quotientHorizontalTangentEquiv v).toLinearEquiv.finrank_eq.symm.trans (transferModel_finrank n m p)

end KempfNess.Realization
