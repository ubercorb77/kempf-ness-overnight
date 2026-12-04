import KempfNess.MomentRegularity
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The moment map as a submersion onto Hermitian matrices

The codomain is the actual finite-dimensional real space of Hermitian
matrices. The smooth moment map has a surjective derivative at every
controllable realization. The implicit function theorem provides local
coordinates whose first component is exactly the moment map.
-/

namespace KempfNess

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev HermitianMatrix (n : ℕ) :=
  ↥(selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))

noncomputable def hermitianProjection (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] HermitianMatrix n := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  exact (show Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] HermitianMatrix n from
    selfAdjointPart ℝ).toContinuousLinearMap

theorem hermitianProjection_coe {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : Hᴴ = H) : (hermitianProjection n H : Matrix (Fin n) (Fin n) ℂ) = H := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  change (selfAdjointPart ℝ H : Matrix (Fin n) (Fin n) ℂ) = H
  exact IsSelfAdjoint.coe_selfAdjointPart_apply ℝ hH

namespace Realization

noncomputable def momentHermitian {n m p : ℕ} (x : Ambient n m p) : HermitianMatrix n :=
  hermitianProjection n (momentCoordinates x)

theorem momentHermitian_coe {n m p : ℕ} (x : Ambient n m p) :
    (momentHermitian x : Matrix (Fin n) (Fin n) ℂ) = momentCoordinates x :=
  hermitianProjection_coe _ (moment_hermitian _)

theorem momentHermitian_zero_iff {n m p : ℕ} (x : Ambient n m p) :
    momentHermitian x = 0 ↔ ((coordinateEquiv n m p).symm x).MomentZero := by
  constructor
  · intro h
    have hc := congrArg (fun H : HermitianMatrix n => (H : Matrix (Fin n) (Fin n) ℂ)) h
    simpa only [momentHermitian_coe, ZeroMemClass.coe_zero] using hc
  · intro h
    apply Subtype.ext
    rw [momentHermitian_coe]
    exact h

theorem momentHermitian_contDiff (n m p : ℕ) :
    ContDiff ℝ ⊤ (@momentHermitian n m p) :=
  (hermitianProjection n).contDiff.comp (momentCoordinates_contDiff n m p)

noncomputable def momentDerivative {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Ambient n m p →L[ℝ] HermitianMatrix n :=
  (hermitianProjection n).comp (fderiv ℝ momentCoordinates v.coordinates)

theorem momentHermitian_hasFDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p) :
    HasFDerivAt momentHermitian v.momentDerivative v.coordinates :=
  (hermitianProjection n).hasFDerivAt.comp v.coordinates
    ((momentCoordinates_contDiff n m p).differentiable (by simp) v.coordinates).hasFDerivAt

theorem momentDerivative_apply {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    (v.momentDerivative w.coordinates : Matrix (Fin n) (Fin n) ℂ) =
      v.momentVariation w := by
  change (hermitianProjection n (fderiv ℝ momentCoordinates v.coordinates w.coordinates) :
    Matrix (Fin n) (Fin n) ℂ) = _
  rw [moment_fderiv_apply]
  exact hermitianProjection_coe _ (momentVariation_hermitian v w)

theorem momentDerivative_surjective {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Function.Surjective v.momentDerivative := by
  intro H
  obtain ⟨w, hw⟩ := momentVariation_surjective_hermitian v hv H H.property
  refine ⟨w.coordinates, Subtype.ext ?_⟩
  rw [momentDerivative_apply, hw]

theorem momentDerivative_range {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : LinearMap.range v.momentDerivative = ⊤ :=
  LinearMap.range_eq_top.mpr (momentDerivative_surjective v hv)

theorem momentDerivative_zero_iff {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.momentDerivative w.coordinates = 0 ↔ v.momentVariation w = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun H : HermitianMatrix n => (H : Matrix (Fin n) (Fin n) ℂ)) h
    simpa only [momentDerivative_apply, ZeroMemClass.coe_zero] using hc
  · intro h
    apply Subtype.ext
    rw [momentDerivative_apply]
    exact h

theorem momentHermitian_hasStrictFDerivAt {n m p : ℕ}
    (v : KempfNess.Realization n m p) :
    HasStrictFDerivAt momentHermitian v.momentDerivative v.coordinates := by
  rw [← (momentHermitian_hasFDerivAt v).fderiv]
  exact (momentHermitian_contDiff n m p).hasStrictFDerivAt (by simp)

noncomputable def momentChart {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) :
    PartialHomeomorph (Ambient n m p) (HermitianMatrix n × LinearMap.ker v.momentDerivative) :=
  (momentHermitian_hasStrictFDerivAt v).implicitToPartialHomeomorph
    momentHermitian v.momentDerivative (momentDerivative_range v hv)

theorem momentChart_fst {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (x : Ambient n m p) :
    (v.momentChart hv x).1 = momentHermitian x := rfl

theorem momentChart_self {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : v.momentChart hv v.coordinates = (momentHermitian v.coordinates, 0) :=
  (momentHermitian_hasStrictFDerivAt v).implicitToPartialHomeomorph_self
    (momentDerivative_range v hv)

theorem momentChart_mem_source {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : v.coordinates ∈ (v.momentChart hv).source :=
  (momentHermitian_hasStrictFDerivAt v).mem_implicitToPartialHomeomorph_source
    (momentDerivative_range v hv)

theorem momentChart_level_zero_iff {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (x : Ambient n m p) :
    (v.momentChart hv x).1 = 0 ↔ ((coordinateEquiv n m p).symm x).MomentZero :=
  momentHermitian_zero_iff x

end Realization
end KempfNess
