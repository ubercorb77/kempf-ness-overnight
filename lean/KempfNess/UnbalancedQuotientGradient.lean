import KempfNess.UnbalancedGradientWitness

/-!
# The next unrestricted gradient need not be the quotient natural gradient

A positive loss-decreasing Euler step from a balanced start reaches an unbalanced
minimal representative. Comparing actual quotient Markov derivatives with its
explicitly balanced gauge rules out every real rescaling of the quotient gradient.
-/

namespace KempfNess.UnbalancedGradient

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem start_step (c : ℝ) (hc : 0 < c) :
    eulerStep start (startGradient c) (c / (2 * (c + 1))) = current c := by
  have hn : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : c + 1 ≠ 0)
  apply (coordinateEquiv 2 2 2).injective
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [coordinateEquiv, coordinates, eulerStep, Realization.add, Realization.smul,
      start, startGradient, current, identityPorts, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_add]
  field_simp [hn]

theorem start_loss (c : ℝ) : loss c start.coordinates = (c + 1) ^ 2 := by
  change ‖start.markov 1 0 1 - (-((c : ℂ) + 1))‖ ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq]
  norm_num [markov, start, identityPorts, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem current_loss (c : ℝ) : loss c (current c).coordinates = 1 := by
  change ‖(current c).markov 1 0 1 - (-((c : ℂ) + 1))‖ ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq]
  norm_num [markov, current, identityPorts, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

theorem step_decreases_loss (c : ℝ) (hc : 0 < c) :
    loss c (current c).coordinates < loss c start.coordinates := by
  rw [current_loss, start_loss]
  nlinarith [sq_nonneg c]

theorem current_unbalanced (c : ℝ) (hc : c ^ 2 = 60) : ¬ (current c).MomentZero := by
  intro he
  have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) he
  norm_num [moment, current, identityPorts, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, map_ofNat, Complex.mul_re, Complex.mul_im] at hx
  nlinarith

noncomputable def currentPoint (c : ℝ) : MinimalLocus 2 2 2 :=
  ⟨(current c).coordinates, identityPorts_minimal _⟩

noncomputable def balancedPoint (c : ℝ) (hc : c ^ 2 = 60) : BalancedLocus 2 2 2 :=
  ⟨(balanced c).coordinates, balanced_minimal c, balanced_moment c hc⟩

theorem quotient_point_eq (c : ℝ) (hc : c ^ 2 = 60) :
    balancedProjection (balancedPoint c hc) = transferQuotientMk (currentPoint c) := by
  apply (transferQuotientMk_eq_iff _ _).mpr
  change (balanced c).rationalTransfer = (current c).rationalTransfer
  rw [balanced_eq_gauge, rationalTransfer_gauge]

noncomputable def quotientLoss (c : ℝ) : TransferQuotient 2 2 2 → ℝ :=
  quotientSquaredMarkovLoss 1 0 1 (-((c : ℂ) + 1))

theorem balanced_gradient_projects (c : ℝ) (hc : c ^ 2 = 60) :
    quotientDerivative (balancedToMinimal (balancedPoint c hc)) (balancedGradient c).coordinates =
      quotientGradient (quotientLoss c) (transferQuotientMk (currentPoint c)) := by
  rw [← quotient_point_eq c hc]
  exact ambientGradient_projects_to_quotientGradient (loss c) (quotientLoss c)
    (balancedPoint c hc) (quotientSquaredMarkovLoss_pullback _ _ _ _)
    ((quotientSquaredMarkovLoss_contMDiff 2 2 2 1 0 1 _).mdifferentiableAt (by simp))
    (balancedGradient c) (balanced_gradient c)

theorem current_quotient_not_collinear (c : ℝ) (hc : c ^ 2 = 60) (a : ℝ) :
    quotientDerivative (currentPoint c) (currentGradient c).coordinates ≠
      a • quotientGradient (quotientLoss c) (transferQuotientMk (currentPoint c)) := by
  rw [← balanced_gradient_projects c hc]
  intro he
  have hm (k : ℕ) : (current c).markovVariation (currentGradient c) k =
      a • (balanced c).markovVariation (balancedGradient c) k := by
    have hx := congrArg
      (fun ξ : TransferModel 2 2 2 =>
        ((quotientMarkovDerivative (transferQuotientMk (currentPoint c)) k).restrictScalars ℝ) ξ) he
    dsimp only at hx
    rw [map_smul] at hx
    change quotientMarkovDerivative (transferQuotientMk (currentPoint c)) k
      (quotientDerivative (currentPoint c) (currentGradient c).coordinates) =
        a • quotientMarkovDerivative (transferQuotientMk (currentPoint c)) k
          (quotientDerivative (balancedToMinimal (balancedPoint c hc))
            (balancedGradient c).coordinates) at hx
    rw [quotientMarkovDerivative_apply_quotientDerivative, ← quotient_point_eq c hc] at hx
    change (current c).markovVariation (currentGradient c) k =
      a • quotientMarkovDerivative (transferQuotientMk (balancedToMinimal (balancedPoint c hc))) k
        (quotientDerivative (balancedToMinimal (balancedPoint c hc))
          (balancedGradient c).coordinates) at hx
    rw [quotientMarkovDerivative_apply_quotientDerivative] at hx
    exact hx
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) (hm 0)
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) (hm 1)
  change ((current c).markovVariation (currentGradient c) 0 0 0).re =
    (a • (balanced c).markovVariation (balancedGradient c) 0 0 0).re at h0
  change ((current c).markovVariation (currentGradient c) 1 0 1).re =
    (a • (balanced c).markovVariation (balancedGradient c) 1 0 1).re at h1
  rw [current_markov_zero, balanced_markov_zero] at h0
  rw [current_markov_one, balanced_markov_one] at h1
  norm_num [Complex.real_smul, Complex.mul_re, Complex.mul_im, pow_two] at h0 h1
  have hn : c ≠ 0 := by intro hz; rw [hz] at hc; norm_num at hc
  have ha : a = 4 := by
    apply (mul_right_cancel₀ hn)
    nlinarith
  rw [ha] at h1
  nlinarith

theorem positive_parameter : 0 < Real.sqrt 60 ∧ (Real.sqrt 60) ^ 2 = 60 :=
  ⟨Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num)⟩

end KempfNess.UnbalancedGradient
