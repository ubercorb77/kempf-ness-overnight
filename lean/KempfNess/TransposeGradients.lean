import KempfNess.LossGradients
import KempfNess.EulerMoment
import KempfNess.MarkovFitLoss

/-!
# Transpose-invariant losses and symmetric gradient updates

The transpose involution is complex linear and Frobenius isometric. Its
interaction with the actual real derivative implies equivariance of the
gradient and preservation of the fixed locus by every finite Euler step.
No balance or minimality assumption is needed for these statements.
-/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable def transposeLinear (n m p : ℕ) : Ambient n m p →ₗ[ℂ] Ambient n p m where
  toFun x := (x.1ᵀ, x.2.2ᵀ, x.2.1ᵀ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def transposeOperator (n m p : ℕ) : Ambient n m p →L[ℂ] Ambient n p m :=
  (transposeLinear n m p).toContinuousLinearMap

theorem transposeOperator_coordinates {n m p : ℕ} (v : KempfNess.Realization n m p) :
    transposeOperator n m p v.coordinates = v.transpose.coordinates := rfl

theorem transposeOperator_involutive (n m p : ℕ) (x : Ambient n m p) :
    transposeOperator n p m (transposeOperator n m p x) = x := rfl

def TransposeInvariant {n q : ℕ} (L : Ambient n q q → ℝ) : Prop :=
  ∀ v : KempfNess.Realization n q q, L v.transpose.coordinates = L v.coordinates

theorem IsFrobeniusGradient.unique {n m p : ℕ} {L : Ambient n m p → ℝ}
    {v G H : KempfNess.Realization n m p}
    (hG : IsFrobeniusGradient L v G) (hH : IsFrobeniusGradient L v H) : G = H := by
  apply (coordinateEquiv n m p).injective
  apply positiveForm_injective (ambientRealPairing n m p) ambientRealPairing_pos
  apply LinearMap.ext
  intro x
  change ambientRealPairing n m p G.coordinates x = ambientRealPairing n m p H.coordinates x
  let w := (coordinateEquiv n m p).symm x
  change ambientRealPairing n m p G.coordinates w.coordinates =
    ambientRealPairing n m p H.coordinates w.coordinates
  rw [ambientRealPairing_apply, ambientRealPairing_apply, ← hG.2 w, ← hH.2 w]

theorem frobenius_transpose_left {n m p : ℕ} (v : KempfNess.Realization n m p)
    (w : KempfNess.Realization n p m) : v.transpose.frobenius w = v.frobenius w.transpose := by
  simpa only [transpose_transpose] using frobenius_transpose v w.transpose

theorem IsFrobeniusGradient.transpose {n q : ℕ} {L : Ambient n q q → ℝ}
    (hL : TransposeInvariant L) {v G : KempfNess.Realization n q q}
    (hG : IsFrobeniusGradient L v G) : IsFrobeniusGradient L v.transpose G.transpose := by
  let T := (transposeOperator n q q).restrictScalars ℝ
  have hTv : T v.transpose.coordinates = v.coordinates := rfl
  have hfun : L ∘ T = L := by
    funext x
    exact hL ((coordinateEquiv n q q).symm x)
  have hdG : HasFDerivAt L (fderiv ℝ L v.coordinates) (T v.transpose.coordinates) := by
    rw [hTv]
    exact hG.1.hasFDerivAt
  have hd := hdG.comp v.transpose.coordinates T.hasFDerivAt
  rw [hfun] at hd
  refine ⟨hd.differentiableAt, ?_⟩
  intro w
  rw [hd.fderiv]
  change fderiv ℝ L v.coordinates w.transpose.coordinates = _
  rw [hG.2, frobenius_transpose_left]

theorem transpose_fixed_gradient {n q : ℕ} {L : Ambient n q q → ℝ}
    (hL : TransposeInvariant L) {v G : KempfNess.Realization n q q}
    (hv : v.transpose = v) (hG : IsFrobeniusGradient L v G) : G.transpose = G := by
  have ht := hG.transpose hL
  rw [hv] at ht
  exact ht.unique hG

theorem transpose_eulerStep {n m p : ℕ} (v G : KempfNess.Realization n m p) (η : ℝ) :
    (eulerStep v G η).transpose = eulerStep v.transpose G.transpose η := by
  rfl

theorem transpose_fixed_eulerStep {n q : ℕ} {L : Ambient n q q → ℝ}
    (hL : TransposeInvariant L) {v G : KempfNess.Realization n q q}
    (hv : v.transpose = v) (hG : IsFrobeniusGradient L v G) (η : ℝ) :
    (eulerStep v G η).transpose = eulerStep v G η := by
  rw [transpose_eulerStep, hv, transpose_fixed_gradient hL hv hG]

theorem markov_transpose {n m p : ℕ} (v : KempfNess.Realization n m p) (k : ℕ) :
    v.transpose.markov k = (v.markov k)ᵀ := by
  simp only [markov, transpose, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc]

theorem markov_siso_transpose {n : ℕ} (v : KempfNess.Realization n 1 1) (k : ℕ) :
    v.transpose.markov k = v.markov k := by
  rw [markov_transpose]
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  rfl

theorem markovFitLoss_transposeInvariant (n K : ℕ) (target : ℕ → Matrix (Fin 1) (Fin 1) ℂ) :
    TransposeInvariant (markovFitLoss (n := n) K target) := by
  intro v
  simp only [markovFitLoss, squaredMarkovLoss]
  have hv : (coordinateEquiv n 1 1).symm v.coordinates = v := rfl
  have ht : (coordinateEquiv n 1 1).symm v.transpose.coordinates = v.transpose := rfl
  simp only [hv, ht, markov_siso_transpose]

end KempfNess.Realization
