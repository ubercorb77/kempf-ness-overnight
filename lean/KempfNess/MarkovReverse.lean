import KempfNess.MarkovFitLoss
import KempfNess.PositiveCriticality

/-!
# The reverse costate pass is the complex adjoint of the Markov derivative

The pass starts with zero costate and zero parameter accumulators and reads
the stored forward states backwards. A telescoping Frobenius pairing proves
its adjoint identity for every horizon and arbitrary SISO/MIMO dimensions.
-/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

theorem forwardOutputVariation_eq_markovVariation {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (k : ℕ) :
    v.forwardOutputVariation w k = v.markovVariation w k := by
  let path := fun t : ℝ => (coordinateEquiv n m p).symm (v.coordinates + t • w.coordinates)
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have hA : ∀ i j, HasDerivAt (fun t => (path t).A i j) (w.A i j) 0 := fun i j => by
    simpa [path, coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.A i j)).const_add (v.A i j)
  have hB : ∀ i j, HasDerivAt (fun t => (path t).B i j) (w.B i j) 0 := fun i j => by
    simpa [path, coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.B i j)).const_add (v.B i j)
  have hC : ∀ i j, HasDerivAt (fun t => (path t).C i j) (w.C i j) 0 := fun i j => by
    simpa [path, coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.C i j)).const_add (v.C i j)
  ext i j
  simpa only [path, zero_smul, add_zero, Equiv.symm_apply_apply] using
    (forward_jvp_hasDerivAt_entry path w 0 hA hB hC k i j).unique
      (markov_hasDerivAt_entry path w 0 hA hB hC k i j)

noncomputable def reverseMarkovStep {n m p : ℕ} (v : KempfNess.Realization n m p)
    (r : Matrix (Fin p) (Fin m) ℂ) (P : Matrix (Fin n) (Fin m) ℂ)
    (tail : KempfNess.Realization n m p) : KempfNess.Realization n m p :=
  ⟨tail.A + tail.B * Pᴴ, v.Aᴴ * tail.B + v.Cᴴ * r, tail.C + r * Pᴴ⟩

noncomputable def reverseMarkovPass {n m p : ℕ} (v : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (k : ℕ) : ℕ → KempfNess.Realization n m p
  | 0 => zeroSystem n m p
  | len + 1 => reverseMarkovStep v (r k) (v.forwardState k) (reverseMarkovPass v r (k + 1) len)

theorem reverseMarkovStep_pairing {n m p : ℕ} (v w tail : KempfNess.Realization n m p)
    (r : Matrix (Fin p) (Fin m) ℂ) (P X : Matrix (Fin n) (Fin m) ℂ) :
    KempfNess.frobenius (reverseMarkovStep v r P tail).A w.A +
      KempfNess.frobenius (reverseMarkovStep v r P tail).B X +
      KempfNess.frobenius (reverseMarkovStep v r P tail).C w.C =
    KempfNess.frobenius r (v.C * X + w.C * P) +
      (KempfNess.frobenius tail.A w.A +
        KempfNess.frobenius tail.B (v.A * X + w.A * P) + KempfNess.frobenius tail.C w.C) := by
  simp only [reverseMarkovStep, KempfNess.frobenius_add_left, KempfNess.frobenius_add_right]
  rw [KempfNess.frobenius_mul_right tail.B Pᴴ w.A,
    KempfNess.frobenius_mul_left v.Aᴴ tail.B X,
    KempfNess.frobenius_mul_left v.Cᴴ r X,
    KempfNess.frobenius_mul_right r Pᴴ w.C]
  simp only [Matrix.conjTranspose_conjTranspose]
  ring

theorem reverseMarkovPass_pairing_tail {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (len k : ℕ) :
    KempfNess.frobenius (reverseMarkovPass v r k len).A w.A +
      KempfNess.frobenius (reverseMarkovPass v r k len).B (v.forwardVariation w k) +
      KempfNess.frobenius (reverseMarkovPass v r k len).C w.C =
      ∑ j ∈ Finset.range len, KempfNess.frobenius (r (k + j)) (v.forwardOutputVariation w (k + j)) := by
  induction len generalizing k with
  | zero => simp [reverseMarkovPass, zeroSystem, KempfNess.frobenius]
  | succ len ih =>
      rw [reverseMarkovPass, reverseMarkovStep_pairing]
      change KempfNess.frobenius (r k) (v.forwardOutputVariation w k) +
        (KempfNess.frobenius (reverseMarkovPass v r (k + 1) len).A w.A +
          KempfNess.frobenius (reverseMarkovPass v r (k + 1) len).B (v.forwardVariation w (k + 1)) +
          KempfNess.frobenius (reverseMarkovPass v r (k + 1) len).C w.C) = _
      rw [ih, Finset.sum_range_succ']
      have hshift (j : ℕ) : k + 1 + j = k + (j + 1) := by omega
      simp only [hshift, Nat.add_zero]
      exact add_comm _ _

theorem reverseMarkovPass_adjoint {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (K : ℕ) :
    (reverseMarkovPass v r 0 K).frobenius w =
      ∑ k ∈ Finset.range K, KempfNess.frobenius (r k) (v.markovVariation w k) := by
  simpa only [Realization.frobenius, forwardVariation, Nat.zero_add,
    forwardOutputVariation_eq_markovVariation] using reverseMarkovPass_pairing_tail v w r K 0

theorem reverseMarkovPass_gradient {n m p : ℕ} (v : KempfNess.Realization n m p)
    (target : ℕ → Matrix (Fin p) (Fin m) ℂ) (K : ℕ) :
    IsFrobeniusGradient (markovFitLoss K target) v
      ((reverseMarkovPass v (fun k => v.markov k - target k) 0 K).smul 2) := by
  refine ⟨(markovFitLoss_contDiff n m p K target).differentiable (by simp) v.coordinates, ?_⟩
  intro w
  rw [markovFitLoss_fderiv_apply, Realization.frobenius_smul_left, reverseMarkovPass_adjoint]
  simp

end KempfNess.Realization
