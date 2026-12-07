import KempfNess.PolynomialNativeGradient
import KempfNess.MomentRegularity
import Mathlib.Algebra.MvPolynomial.Funext

/-! Moment entries and their products annihilate the actual polynomial loss Lie operator. -/

namespace KempfNess.PolynomialInvariants

open Matrix Realization MvPolynomial
open scoped Matrix.Norms.Elementwise

theorem decode_line_moment (x u : Fin 16 → ℝ) (t : ℝ) :
    (decode (fun i => x i + t * u i)).moment =
      Realization.momentCoordinates ((decode x).coordinates + t • (decode u).coordinates) := by
  rw [← decode_line_coordinates]
  rfl

theorem momentPolynomial_gradient_line_zero (K : ℕ) (target : ℕ → ℂ)
    (x : Fin 16 → ℝ) (j : Fin 4) :
    HasDerivAt (fun t => eval (fun i => x i + t * eval x (pderiv i (lossPolynomial K target)))
      (momentPolynomial j)) 0 0 := by
  let G := polynomialGradient K target x
  have hG := polynomialGradient_isFrobeniusGradient K target x
  have hAdj := invariant_gradient_orbitAdjoint_zero _
    (markovFitLoss_gaugeInvariant K (fun k (_ : Fin 1) (_ : Fin 1) => target k))
    (decode x) G hG
  have hM : (decode x).momentVariation G = 0 := by
    simp only [momentVariation, hAdj, Matrix.conjTranspose_zero, add_zero]
  have hline : HasDerivAt (fun t : ℝ => Realization.momentCoordinates
      ((decode x).coordinates + t • G.coordinates)) 0 0 := by
    simpa only [hM] using moment_line_derivative (decode x) G
  have hr (a b : Fin 2) : HasDerivAt (fun t : ℝ =>
      (Realization.momentCoordinates ((decode x).coordinates + t • G.coordinates) a b).re) 0 0 := by
    have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp hline a) b
    simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 he
  have hi (a b : Fin 2) : HasDerivAt (fun t : ℝ =>
      (Realization.momentCoordinates ((decode x).coordinates + t • G.coordinates) a b).im) 0 0 := by
    have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp hline a) b
    simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 he
  fin_cases j
  all_goals
    simp only [eval_momentPolynomial, momentCoordinates]
    simp_rw [decode_line_moment]
  · exact hr 0 0
  · exact hr 1 1
  · exact hr 0 1
  · exact hi 0 1

theorem momentPolynomial_lie_zero (K : ℕ) (target : ℕ → ℂ) (j : Fin 4) :
    liePolynomial (momentPolynomial j) (lossPolynomial K target) = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact (polynomial_gradient_line_hasDerivAt (momentPolynomial j) (lossPolynomial K target) x).unique
    (momentPolynomial_gradient_line_zero K target x j)

theorem liePolynomial_add {σ : Type*} [Fintype σ] (p q loss : MvPolynomial σ ℝ) :
    liePolynomial (p + q) loss = liePolynomial p loss + liePolynomial q loss := by
  simp [liePolynomial, add_mul, Finset.sum_add_distrib]

theorem liePolynomial_mul {σ : Type*} [Fintype σ] (p q loss : MvPolynomial σ ℝ) :
    liePolynomial (p * q) loss = liePolynomial p loss * q + p * liePolynomial q loss := by
  simp only [liePolynomial, pderiv_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem liePolynomial_C {σ : Type*} [Fintype σ] (a : ℝ) (loss : MvPolynomial σ ℝ) :
    liePolynomial (MvPolynomial.C a) loss = 0 := by
  simp [liePolynomial]

theorem liePolynomial_one {σ : Type*} [Fintype σ] (loss : MvPolynomial σ ℝ) :
    liePolynomial 1 loss = 0 := by
  simp [liePolynomial]

theorem familyPolynomial_lie_zero (K : ℕ) (target : ℕ → ℂ) (j : Fin 15) :
    liePolynomial (familyPolynomial j) (lossPolynomial K target) = 0 := by
  fin_cases j
  all_goals simp [familyPolynomial, features, liePolynomial_mul, momentPolynomial_lie_zero,
    liePolynomial_one]

end KempfNess.PolynomialInvariants
