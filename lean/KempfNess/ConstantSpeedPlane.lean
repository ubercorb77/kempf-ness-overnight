import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! A globally smooth planar gradient trajectory has unit speed and a strictly shorter endpoint chord. -/

namespace KempfNess.ConstantSpeedPlane

open Complex Real
open scoped ContDiff

noncomputable def loss (z : ℂ) : ℝ :=
  -z.im * (Real.sinh z.re / Real.cosh z.re)

noncomputable def field (z : ℂ) : ℂ :=
  ⟨-(z.im / Real.cosh z.re ^ 2), -(Real.sinh z.re / Real.cosh z.re)⟩

noncomputable def curve (t : ℝ) : ℂ :=
  (Real.arsinh t : ℂ) + (Real.cosh (Real.arsinh t) : ℂ) * I

noncomputable def velocity (t : ℝ) : ℂ :=
  ((Real.cosh (Real.arsinh t))⁻¹ : ℝ) +
    ((t / Real.cosh (Real.arsinh t) : ℝ) : ℂ) * I

theorem loss_contDiff : ContDiff ℝ ⊤ loss := by
  exact Complex.imCLM.contDiff.neg.mul
    ((Real.contDiff_sinh.comp Complex.reCLM.contDiff).div
      (Real.contDiff_cosh.comp Complex.reCLM.contDiff) (fun z => (Real.cosh_pos z.re).ne'))

theorem loss_hasGradientAt (z : ℂ) : HasGradientAt loss (field z) z := by
  have hq := ((Real.hasDerivAt_sinh z.re).div (Real.hasDerivAt_cosh z.re)
    (Real.cosh_pos z.re).ne').comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  simp only [← pow_two,Real.cosh_sq_sub_sinh_sq] at hq
  have hd := Complex.imCLM.hasFDerivAt.neg.mul hq
  have he : InnerProductSpace.toDual ℝ ℂ (field z) =
      (-z.im) • ((1/Real.cosh z.re^2) • Complex.reCLM) +
        (Real.sinh z.re / Real.cosh z.re) • (-Complex.imCLM) := by
    ext w
    simp only [InnerProductSpace.toDual_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
      Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
    rw [real_inner_eq_re_inner (𝕜 := ℂ),RCLike.inner_apply']
    change (star (field z)*w).re = _
    simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,field]
    ring
  rw [hasGradientAt_iff_hasFDerivAt,he]
  exact hd

theorem curve_derivative (t : ℝ) : HasDerivAt curve (velocity t) t := by
  have ha : HasDerivAt Real.arsinh (Real.cosh (Real.arsinh t))⁻¹ t := by
    simpa only [Real.cosh_arsinh] using Real.hasDerivAt_arsinh t
  have hc := (Real.hasDerivAt_cosh (Real.arsinh t)).comp t ha
  simpa only [curve,velocity,Real.sinh_arsinh,div_eq_mul_inv] using
    ha.ofReal_comp.add (hc.ofReal_comp.mul_const I)

theorem curve_negative_gradient (t : ℝ) : field (curve t) = -velocity t := by
  have hn := (Real.cosh_pos (Real.arsinh t)).ne'
  apply Complex.ext <;> simp only [field,curve,velocity,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,add_zero,zero_add,sub_zero,Real.sinh_arsinh]
  field_simp

theorem curve_unit_speed (t : ℝ) : ‖velocity t‖ = 1 := by
  have hn := (Real.cosh_pos (Real.arsinh t)).ne'
  have hq : Real.cosh (Real.arsinh t)^2 = 1+t^2 := by
    rw [Real.cosh_sq',Real.sinh_arsinh]
  have hs : ‖velocity t‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [velocity,Complex.normSq_apply]
    field_simp
    nlinarith only [hq]
  nlinarith [norm_nonneg (velocity t)]

theorem curve_loss (t : ℝ) : loss (curve t) = -t := by
  have hn := (Real.cosh_pos (Real.arsinh t)).ne'
  simp [loss,curve,Real.sinh_arsinh]
  field_simp

theorem arsinh_one_lt_one : Real.arsinh 1 < 1 := by
  apply Real.sinh_lt_sinh.mp
  rw [Real.sinh_arsinh]
  exact Real.self_lt_sinh_iff.mpr zero_lt_one

theorem endpoint_distance_lt_duration : ‖curve 1-curve (-1)‖ < 2 := by
  have he : curve 1-curve (-1) = ((2*Real.arsinh 1 : ℝ) : ℂ) := by
    simp [curve,Real.arsinh_neg,Real.cosh_neg]
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  · linarith [arsinh_one_lt_one]
  · exact mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.mpr zero_le_one)

end KempfNess.ConstantSpeedPlane
