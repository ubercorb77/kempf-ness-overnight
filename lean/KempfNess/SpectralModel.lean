import KempfNess.SpectralSlice
import KempfNess.QuotientVariation
import Mathlib.Tactic

/-!
# Free complex spectral coordinates and their actual quotient derivative
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

def spectralInputEvaluation {n m : ℕ} (pivot : Fin n → Fin m) :
    Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin n → ℂ) where
  toFun B i := B i (pivot i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spectralInputEvaluation_surjective {n m : ℕ} (pivot : Fin n → Fin m) :
    Function.Surjective (spectralInputEvaluation pivot) := by
  intro u
  refine ⟨fun i a => if a = pivot i then u i else 0, ?_⟩
  ext i
  simp [spectralInputEvaluation]

abbrev SpectralModel {n m : ℕ} (p : ℕ) (pivot : Fin n → Fin m) :=
  (Fin n → ℂ) × LinearMap.ker (spectralInputEvaluation pivot) ×
    Matrix (Fin p) (Fin n) ℂ

theorem spectralModel_finrank {n m p : ℕ} (pivot : Fin n → Fin m) :
    Module.finrank ℂ (SpectralModel p pivot) = n * (m + p) := by
  have h := LinearMap.finrank_range_add_finrank_ker (spectralInputEvaluation pivot)
  rw [LinearMap.range_eq_top.mpr (spectralInputEvaluation_surjective pivot),
    finrank_top] at h
  simp [Matrix, Module.finrank_pi_fintype] at h
  simp [SpectralModel, Module.finrank_prod, Matrix, Module.finrank_pi_fintype]
  nlinarith [h]

def spectralDirection {n m p : ℕ} (pivot : Fin n → Fin m) :
    SpectralModel p pivot →ₗ[ℂ] Ambient n m p where
  toFun x := (Matrix.diagonal x.1, x.2.1.val, x.2.2)
  map_add' x y := Prod.ext (Matrix.diagonal_add x.1 y.1).symm (Prod.ext rfl rfl)
  map_smul' c x := Prod.ext (Matrix.diagonal_smul c x.1) (Prod.ext rfl rfl)

theorem spectralDirection_injective {n m p : ℕ} (pivot : Fin n → Fin m) :
    Function.Injective (spectralDirection (p := p) pivot) := by
  intro x y h
  apply Prod.ext
  · funext i
    have hi := congrArg (fun z : Ambient n m p => z.1 i i) h
    simpa [spectralDirection] using hi
  · apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : Ambient n m p => z.2.1) h
    · exact congrArg (fun z : Ambient n m p => z.2.2) h

def spectralInputBase {n m : ℕ} (pivot : Fin n → Fin m) :
    Matrix (Fin n) (Fin m) ℂ := fun i a => if a = pivot i then 1 else 0

def spectralCoordinates {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) : Ambient n m p :=
  (0, spectralInputBase pivot, 0) + spectralDirection pivot x

def spectralRealization {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) : KempfNess.Realization n m p :=
  (coordinateEquiv n m p).symm (spectralCoordinates pivot x)

theorem spectralRealization_A {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) : (spectralRealization pivot x).A = Matrix.diagonal x.1 := by
  simp [spectralRealization, coordinateEquiv, spectralCoordinates, spectralDirection]

theorem spectralRealization_pivot {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (i : Fin n) :
    (spectralRealization pivot x).B i (pivot i) = 1 := by
  have h := congrFun x.2.1.property i
  change x.2.1.val i (pivot i) = 0 at h
  simp [spectralRealization, coordinateEquiv, spectralCoordinates, spectralDirection,
    spectralInputBase, h]

theorem spectralCoordinates_contDiff {n m p : ℕ} (pivot : Fin n → Fin m) :
    ContDiff ℂ ⊤ (spectralCoordinates (p := p) pivot) :=
  contDiff_const.add (spectralDirection pivot).toContinuousLinearMap.contDiff

theorem spectralCoordinates_hasFDerivAt {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) :
    HasFDerivAt (spectralCoordinates pivot) (spectralDirection pivot).toContinuousLinearMap x := by
  exact ((spectralDirection (p := p) pivot).toContinuousLinearMap.hasFDerivAt (x := x)).const_add
    (0, spectralInputBase pivot, 0)

theorem spectralDirection_A_offdiag {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (i j : Fin n) (hij : i ≠ j) :
    ((coordinateEquiv n m p).symm (spectralDirection pivot x)).A i j = 0 := by
  simp [coordinateEquiv, spectralDirection, Matrix.diagonal, hij]

theorem spectralDirection_B_pivot {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (i : Fin n) :
    ((coordinateEquiv n m p).symm (spectralDirection pivot x)).B i (pivot i) = 0 := by
  exact congrFun x.2.1.property i

def spectralMinimalPoint {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (hx : (spectralRealization pivot x).Minimal) :
    MinimalLocus n m p := ⟨spectralCoordinates pivot x, hx⟩

theorem spectralQuotientDerivative_injective {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (hx : (spectralRealization pivot x).Minimal)
    (hl : Function.Injective x.1) :
    Function.Injective ((quotientDerivative (spectralMinimalPoint pivot x hx)).comp
      (spectralDirection pivot).toContinuousLinearMap) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  let w := (coordinateEquiv n m p).symm (spectralDirection pivot u)
  have hz : (spectralRealization pivot x).rationalTransferVariation w = 0 :=
    (quotientDerivative_zero_iff_rationalTransferVariation_zero
      (spectralMinimalPoint pivot x hx) w).mp hu
  have hw := diagonal_slice_transferVariation_zero (spectralRealization pivot x) w hx
    x.1 (spectralRealization_A pivot x) hl pivot (spectralRealization_pivot pivot x)
    (spectralDirection_A_offdiag pivot u) (spectralDirection_B_pivot pivot u) hz
  apply spectralDirection_injective pivot
  simpa [w] using hw

theorem spectralQuotientDerivative_bijective {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (hx : (spectralRealization pivot x).Minimal)
    (hl : Function.Injective x.1) :
    Function.Bijective ((quotientDerivative (spectralMinimalPoint pivot x hx)).comp
      (spectralDirection pivot).toContinuousLinearMap) := by
  have hi := spectralQuotientDerivative_injective pivot x hx hl
  refine ⟨hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((spectralModel_finrank pivot).trans (transferModel_finrank n m p).symm)).mp hi

end KempfNess.Realization
