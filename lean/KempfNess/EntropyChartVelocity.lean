import KempfNess.EntropyChartDomain

/-! The chart and inverse have the exact Frobenius-normalized native tangent derivatives. -/

namespace KempfNess.EntropyChart

open Matrix EntropyTwo Realization ReducedEnergy Filter
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

theorem parameter_line_hasDerivAt {n : ℕ} (X : realSkewSpace n) :
    HasDerivAt (fun t : ℝ => parameter (t • X)) (parameter X) 0 := by
  have hx : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const X
  exact (parameterLinear n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hx

theorem forward_line_hasDerivAt_entry {n : ℕ} (X : realSkewSpace n) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => Cayley.forward (parameter (t • X)) i j)
      ((Complex.I • X.val) i j) 0 := by
  have hp (a b : Fin n) := hasDerivAt_pi.mp (hasDerivAt_pi.mp (parameter_line_hasDerivAt X) a) b
  have ha (a b : Fin n) : HasDerivAt
      (fun t : ℝ => (1+parameter (t • X)) a b) (parameter X a b) 0 := by
    simpa only [Matrix.add_apply, zero_add] using (hasDerivAt_const 0 ((1 : Matrix (Fin n) (Fin n) ℂ) a b)).add (hp a b)
  have hb (a b : Fin n) : HasDerivAt
      (fun t : ℝ => (1-parameter (t • X)) a b) ((-parameter X) a b) 0 := by
    simpa only [Matrix.sub_apply, zero_sub, Matrix.neg_apply] using
      (hasDerivAt_const 0 ((1 : Matrix (Fin n) (Fin n) ℂ) a b)).sub (hp a b)
  have hi (a b : Fin n) : HasDerivAt
      (fun t : ℝ => (1-parameter (t • X))⁻¹ a b) (parameter X a b) 0 := by
    have h := hasDerivAt_matrix_inv_entry (fun t : ℝ => 1-parameter (t • X))
      (-parameter X) 0 hb (by simp [parameter]) a b
    simpa [parameter] using h
  have h := hasDerivAt_matrix_mul (fun t : ℝ => 1+parameter (t • X))
    (fun t : ℝ => (1-parameter (t • X))⁻¹) (parameter X) (parameter X) 0 ha hi i j
  have hs : parameter X + parameter X = Complex.I • X.val := by
    rw [parameter, ← add_smul]
    congr 1
    ring
  simpa only [Cayley.forward, zero_smul, show parameter (0 : realSkewSpace n) = 0 by simp [parameter],
    add_zero, sub_zero, inv_one, Matrix.mul_one, Matrix.one_mul, hs] using h

theorem chart_line_hasDerivAt_entry {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : realSkewSpace n) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => chart g (t • X) i j)
      ((g.valᴴ * (Complex.I • X.val) * g.val) i j) 0 := by
  have ha (a b : Fin n) : HasDerivAt
      (fun t : ℝ => (g.valᴴ*Cayley.forward (parameter (t • X))) a b)
      ((g.valᴴ*(Complex.I • X.val)) a b) 0 := by
    simpa only [Matrix.zero_mul, zero_add] using hasDerivAt_matrix_mul
      (fun _ : ℝ => g.valᴴ) (fun t : ℝ => Cayley.forward (parameter (t • X)))
      0 (Complex.I • X.val) 0 (fun _ _ => hasDerivAt_const _ _)
      (forward_line_hasDerivAt_entry X) a b
  simpa only [chart, congruence, Matrix.mul_zero, add_zero] using hasDerivAt_matrix_mul
    (fun t : ℝ => g.valᴴ*Cayley.forward (parameter (t • X))) (fun _ : ℝ => g.val)
    (g.valᴴ*(Complex.I • X.val)) 0 0 ha (fun _ _ => hasDerivAt_const _ _) i j

theorem chart_line_hasDerivAt {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : realSkewSpace n) :
    HasDerivAt (fun t : ℝ => chart g (t • X)) (g.valᴴ*(Complex.I • X.val)*g.val) 0 :=
  hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (chart_line_hasDerivAt_entry g X i))

theorem chart_fderiv_zero {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : realSkewSpace n) :
    fderiv ℝ (chart g) 0 X = g.valᴴ*(Complex.I • X.val)*g.val := by
  have hx : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const X
  have hc := ((chart_contDiffAt g 0 (by simp [parameter])).differentiableAt (by simp)).hasFDerivAt
  have hc' := hc.comp_hasDerivAt_of_eq 0 hx (by simp)
  exact hc'.unique (chart_line_hasDerivAt g X)

theorem inverseChart_fderiv_velocity {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : realSkewSpace n) :
    fderiv ℝ (inverseChart g) (GramNormal.frameGram g)
      (g.valᴴ*(Complex.I • X.val)*g.val) = X := by
  have hx : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const X
  have hi := ((inverseChart_positive_contDiffAt g _ (gauge_gram_posDef g)).differentiableAt
    (by simp)).hasFDerivAt
  have hc := hi.comp_hasDerivAt_of_eq 0 (chart_line_hasDerivAt g X)
    (by simp [chart_zero, GramNormal.frameGram])
  have he : (fun t : ℝ => inverseChart g (chart g (t • X))) =ᶠ[𝓝 0] (fun t : ℝ => t • X) := by
    have hd : ∀ᶠ Y : realSkewSpace n in 𝓝 0, Y ∈ domain n :=
      (domain_isOpen n).mem_nhds (zero_mem_domain n)
    have htend : Filter.Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, zero_smul] using hx.continuousAt
    filter_upwards [htend.eventually hd] with t ht
    exact inverseChart_chart g (t • X) ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit)
  exact hc.unique (hx.congr_of_eventuallyEq he)

noncomputable def realEntries {n : ℕ} (X : realSkewSpace n) :
    Matrix (Fin n) (Fin n) ℝ := X.val.map Complex.re

theorem realEntries_skew {n : ℕ} (X : realSkewSpace n) :
    (realEntries X)ᵀ = -realEntries X := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).re) X.property.1
  simpa only [realEntries, Matrix.map_apply, Matrix.transpose_apply, Matrix.neg_apply,
    Complex.neg_re] using h

theorem realEntries_complex {n : ℕ} (X : realSkewSpace n) :
    (realEntries X).map Complex.ofReal = X.val := by
  ext i j
  apply Complex.ext <;> simp [realEntries, realSkew_entry_im_zero]

theorem realEntries_generator {n : ℕ} (X : realSkewSpace n) :
    SkewExponential.generator (realEntries X) = Complex.I • X.val := by
  rw [SkewExponential.generator, realEntries_complex]

end KempfNess.EntropyChart
