import KempfNess.QuotientHorizontalEquiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The real Frobenius bilinear form in ambient coordinates

The existing ambient norm is an entrywise product norm. A continuous linear
equivalence to a separate Euclidean space realizes the Frobenius pairing
without changing that norm or its topology.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def vectorCoordinatesEquiv (n m p : ℕ) :
    Ambient n m p ≃L[ℂ] (RealizationIndex n m p → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => ((coordinateEquiv n m p).symm x).vector
    invFun := fun x => (ofVector x).coordinates
    left_inv := fun x => by
      change (ofVector (((coordinateEquiv n m p).symm x).vector)).coordinates = x
      rw [ofVector_vector]
      rfl
    right_inv := fun x => vector_ofVector x
    map_add' := fun x y => by
      funext a
      rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl
    map_smul' := fun a x => by
      funext i
      rcases i with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl }

noncomputable def frobeniusCoordinatesEquiv (n m p : ℕ) :
    Ambient n m p ≃L[ℂ] EuclideanSpace ℂ (RealizationIndex n m p) :=
  (vectorCoordinatesEquiv n m p).trans (EuclideanSpace.equiv (RealizationIndex n m p) ℂ).symm

theorem frobeniusCoordinatesEquiv_pairing {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    inner ℂ (frobeniusCoordinatesEquiv n m p v.coordinates)
      (frobeniusCoordinatesEquiv n m p w.coordinates) = v.frobenius w := by
  rw [PiLp.inner_apply, ← vector_pairing]
  change (∑ i, inner ℂ (v.vector i) (w.vector i)) = _
  simp only [RCLike.inner_apply', dotProduct, Pi.star_apply, Complex.star_def]

noncomputable def ambientRealPairing (n m p : ℕ) :
    Ambient n m p →L[ℝ] Ambient n m p →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    ((frobeniusCoordinatesEquiv n m p).restrictScalars ℝ).toContinuousLinearMap
    ((frobeniusCoordinatesEquiv n m p).restrictScalars ℝ).toContinuousLinearMap

theorem ambientRealPairing_apply {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    ambientRealPairing n m p v.coordinates w.coordinates = (v.frobenius w).re := by
  change inner ℝ (frobeniusCoordinatesEquiv n m p v.coordinates)
    (frobeniusCoordinatesEquiv n m p w.coordinates) = _
  rw [PiLp.inner_apply, ← vector_pairing, dotProduct, Complex.re_sum]
  change (∑ i, inner ℝ (v.vector i) (w.vector i)) = _
  simp only [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply', Pi.star_apply,
    Complex.star_def]
  rfl

theorem ambientRealPairing_symm {n m p : ℕ} (x y : Ambient n m p) :
    ambientRealPairing n m p x y = ambientRealPairing n m p y x := by
  change inner ℝ (frobeniusCoordinatesEquiv n m p x) (frobeniusCoordinatesEquiv n m p y) =
    inner ℝ (frobeniusCoordinatesEquiv n m p y) (frobeniusCoordinatesEquiv n m p x)
  exact real_inner_comm _ _

theorem ambientRealPairing_self {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ambientRealPairing n m p v.coordinates v.coordinates = v.energy :=
  ambientRealPairing_apply v v

theorem ambientRealPairing_contDiff (n m p : ℕ) :
    ContDiff ℝ ⊤ (fun z : Ambient n m p × Ambient n m p =>
      ambientRealPairing n m p z.1 z.2) :=
  ((ambientRealPairing n m p).contDiff.comp contDiff_fst).clm_apply contDiff_snd

end KempfNess.Realization
