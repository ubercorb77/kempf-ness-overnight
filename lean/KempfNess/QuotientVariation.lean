import KempfNess.QuotientDifferential
import KempfNess.TransferLifts

/-!
# Quotient derivatives are the actual transfer variations

The manifold chain rule identifies the differentials of the quotient Markov
coefficients with the native Markov variations. Thus the kernel of the actual
quotient projection is exactly the native gauge-tangent image, equivalently
the kernel of the actual rational transfer variation.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def markovDerivative {n m p : ℕ} (v : KempfNess.Realization n m p) (k : ℕ) :
    Ambient n m p →L[ℂ] Matrix (Fin p) (Fin m) ℂ :=
  fderiv ℂ (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).markov k) v.coordinates

theorem markovCoordinates_hasFDerivAt {n m p : ℕ}
    (v : KempfNess.Realization n m p) (k : ℕ) :
    HasFDerivAt (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).markov k)
      (markovDerivative v k) v.coordinates :=
  ((complex_contDiff_markov_coordinates n m p k).differentiable (by simp) v.coordinates).hasFDerivAt

theorem markovDerivative_apply {n m p : ℕ} (v w : KempfNess.Realization n m p) (k : ℕ) :
    markovDerivative v k w.coordinates = v.markovVariation w k := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have hp := markov_hasDerivAt_entry
    (fun t : ℝ => (coordinateEquiv n m p).symm (v.coordinates + t • w.coordinates)) w 0
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.A i j)).const_add (v.A i j))
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.B i j)).const_add (v.B i j))
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.C i j)).const_add (v.C i j)) k
  have hline : HasDerivAt (fun t : ℝ => v.coordinates + t • w.coordinates) w.coordinates 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w.coordinates).const_add v.coordinates
  have hd := ((markovCoordinates_hasFDerivAt v k).restrictScalars ℝ).comp_hasDerivAt_of_eq
    0 hline (by simp)
  have hp' := hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hp i))
  simpa only [zero_smul, add_zero, Equiv.symm_apply_apply] using hd.unique hp'

noncomputable def quotientMarkovDerivative {n m p : ℕ} (q : TransferQuotient n m p) (k : ℕ) :
    TransferModel n m p →L[ℂ] Matrix (Fin p) (Fin m) ℂ :=
  mfderiv (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Matrix (Fin p) (Fin m) ℂ))
    (fun r => quotientMarkov r k) q

theorem quotientMarkovDerivative_comp {n m p : ℕ} (v : MinimalLocus n m p) (k : ℕ) :
    (quotientMarkovDerivative (transferQuotientMk v) k).comp (quotientDerivative v) =
      markovDerivative (minimalRealization v) k := by
  have hq := mfderiv_comp v
    ((quotientMarkov_coefficient_contMDiff n m p k).mdifferentiableAt (by simp))
    ((transferQuotientMk_contMDiff n m p).mdifferentiableAt (by simp))
  have hm := mfderiv_comp v
    ((complex_contDiff_markov_coordinates n m p k).contMDiff.mdifferentiableAt (by simp))
    ((minimalLocus_inclusion_contMDiff n m p).mdifferentiableAt (by simp))
  rw [minimalLocus_inclusion_mfderiv, mfderiv_eq_fderiv] at hm
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : Ambient n m p →L[ℂ] Matrix (Fin p) (Fin m) ℂ => L x)
    (hq.symm.trans hm)

theorem quotientMarkovDerivative_apply_quotientDerivative {n m p : ℕ}
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) (k : ℕ) :
    quotientMarkovDerivative (transferQuotientMk v) k (quotientDerivative v w.coordinates) =
      (minimalRealization v).markovVariation w k := by
  rw [← ContinuousLinearMap.comp_apply, quotientMarkovDerivative_comp, markovDerivative_apply]

theorem quotientDerivative_zero_iff_markovVariation_zero {n m p : ℕ}
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) :
    quotientDerivative v w.coordinates = 0 ↔
      ∀ k, (minimalRealization v).markovVariation w k = 0 := by
  constructor
  · intro h k
    rw [← quotientMarkovDerivative_apply_quotientDerivative v w k, h, map_zero]
  · intro h
    obtain ⟨X, hX, _⟩ := (markovVariation_zero_iff_existsUnique_tangent
      (minimalRealization v) w v.property).mp h
    rw [← hX]
    exact quotientDerivative_orbitTangent v X

theorem quotientDerivative_zero_iff_existsUnique_tangent {n m p : ℕ}
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) :
    quotientDerivative v w.coordinates = 0 ↔
      ∃! X : Matrix (Fin n) (Fin n) ℂ, (minimalRealization v).orbitTangent X = w :=
  (quotientDerivative_zero_iff_markovVariation_zero v w).trans
    (markovVariation_zero_iff_existsUnique_tangent (minimalRealization v) w v.property)

theorem quotientDerivative_zero_iff_rationalTransferVariation_zero {n m p : ℕ}
    (v : MinimalLocus n m p) (w : KempfNess.Realization n m p) :
    quotientDerivative v w.coordinates = 0 ↔
      (minimalRealization v).rationalTransferVariation w = 0 :=
  (quotientDerivative_zero_iff_markovVariation_zero v w).trans
    (rationalTransferVariation_zero_iff_markovVariation_zero (minimalRealization v) w).symm

end KempfNess.Realization
