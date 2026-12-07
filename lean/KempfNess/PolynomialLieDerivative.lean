import KempfNess.MarkovFitLoss
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-! The formal polynomial Lie expression equals the real directional derivative. -/

namespace KempfNess.PolynomialInvariants

open MvPolynomial

theorem polynomial_line_hasDerivAt {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (x u : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => eval (fun i => x i + s * u i) p)
      (∑ i, eval (fun j => x j + t * u j) (pderiv i p) * u i) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const t a
  | add p q hp hq =>
      simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.add hq
  | mul_X p i hp =>
      have hi : HasDerivAt (fun s : ℝ => x i + s * u i) (u i) t := by
        simpa using ((hasDerivAt_id t).mul_const (u i)).const_add (x i)
      convert hp.mul hi using 1
      · funext s
        simp
      · simp [Pi.single_apply, apply_ite, mul_add, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
        ring

theorem polynomial_line_hasDerivAt_zero {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (x u : σ → ℝ) :
    HasDerivAt (fun s => eval (fun i => x i + s * u i) p)
      (∑ i, eval x (pderiv i p) * u i) 0 := by
  simpa using polynomial_line_hasDerivAt p x u 0

noncomputable def liePolynomial {σ R : Type*} [Fintype σ] [CommRing R]
    (p loss : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i, pderiv i p * pderiv i loss

theorem eval_liePolynomial {σ : Type*} [Fintype σ]
    (p loss : MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval x (liePolynomial p loss) =
      ∑ i, eval x (pderiv i p) * eval x (pderiv i loss) := by
  simp [liePolynomial]

theorem polynomial_gradient_line_hasDerivAt {σ : Type*} [Fintype σ]
    (p loss : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasDerivAt (fun s => eval (fun i => x i + s * eval x (pderiv i loss)) p)
      (eval x (liePolynomial p loss)) 0 := by
  rw [eval_liePolynomial]
  exact polynomial_line_hasDerivAt_zero p x _

end KempfNess.PolynomialInvariants
