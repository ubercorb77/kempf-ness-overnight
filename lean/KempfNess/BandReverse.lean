import KempfNess.MarkovAlgorithms
import KempfNess.BandProjection

/-!
# Reverse accumulation restricted to a state-matrix band

Masking the state accumulator at each iteration gives exactly the orthogonal
projection of the unrestricted reverse pass. Input/output gradients and the
costate are unaffected. The resulting real gradient is twice this pass.
-/

namespace KempfNess.Realization

open scoped Matrix.Norms.Elementwise

noncomputable def bandReverseStep {n m p : ℕ} (width : ℕ)
    (v : KempfNess.Realization n m p) (r : Matrix (Fin p) (Fin m) ℂ)
    (P : Matrix (Fin n) (Fin m) ℂ) (tail : KempfNess.Realization n m p) :
    KempfNess.Realization n m p := bandProjection width (reverseMarkovStep v r P tail)

noncomputable def bandReversePass {n m p : ℕ} (width : ℕ)
    (v : KempfNess.Realization n m p) (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (k : ℕ) :
    ℕ → KempfNess.Realization n m p
  | 0 => zeroSystem n m p
  | len + 1 => bandReverseStep width v (r k) (v.forwardState k)
      (bandReversePass width v r (k + 1) len)

theorem bandReverseStep_projection {n m p : ℕ} (width : ℕ)
    (v : KempfNess.Realization n m p) (r : Matrix (Fin p) (Fin m) ℂ)
    (P : Matrix (Fin n) (Fin m) ℂ) (tail : KempfNess.Realization n m p) :
    bandReverseStep width v r P (bandProjection width tail) =
      bandProjection width (reverseMarkovStep v r P tail) := by
  apply (coordinateEquiv n m p).injective
  ext i j
  · change (bandProjection width (reverseMarkovStep v r P (bandProjection width tail))).A i j =
      (bandProjection width (reverseMarkovStep v r P tail)).A i j
    simp only [bandProjection_A, reverseMarkovStep, Matrix.add_apply, bandProjection_B]
    by_cases h : InBand width i j
    · simp only [if_pos h]
    · simp only [if_neg h]
  · rfl
  · rfl

theorem bandReversePass_eq_projection {n m p : ℕ} (width : ℕ)
    (v : KempfNess.Realization n m p) (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (len k : ℕ) :
    bandReversePass width v r k len = bandProjection width (reverseMarkovPass v r k len) := by
  induction len generalizing k with
  | zero =>
      apply (coordinateEquiv n m p).injective
      ext i j
      · change (0 : ℂ) = (bandProjection width (zeroSystem n m p)).A i j
        simp only [bandProjection_A, zeroSystem, Matrix.zero_apply, ite_self]
      · rfl
      · rfl
  | succ len ih =>
      rw [bandReversePass, ih, bandReverseStep_projection, reverseMarkovPass]

theorem bandReversePass_adjoint {n m p : ℕ} (width : ℕ)
    (v w : KempfNess.Realization n m p) (r : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (K : ℕ) (hw : IsBanded width w) :
    (bandReversePass width v r 0 K).frobenius w =
      ∑ k ∈ Finset.range K, KempfNess.frobenius (r k) (v.markovVariation w k) := by
  rw [bandReversePass_eq_projection, bandProjection_pairing_banded width _ w hw,
    reverseMarkovPass_adjoint]

theorem bandReversePass_gradient {n m p : ℕ} (width : ℕ)
    (v : KempfNess.Realization n m p) (target : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (K : ℕ) (hv : IsBanded width v) :
    IsFrobeniusGradient (fun x => markovFitLoss K target (bandOperator n m p width x)) v
      ((bandReversePass width v (fun k => v.markov k - target k) 0 K).smul 2) := by
  have hg := bandProjection_isFrobeniusGradient width (markovFitLoss K target) v _ hv
    (reverseMarkovPass_gradient v target K)
  simpa only [bandProjection_smul, bandReversePass_eq_projection] using hg

end KempfNess.Realization
