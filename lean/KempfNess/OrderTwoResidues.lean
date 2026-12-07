import KempfNess.OrderTwoData
import Mathlib.Tactic.LinearCombination

/-!
Residue algebra for RESULTS.md:61-77. The regular shear is
cosh(t)/(D*cosh(t)+P) times (conj(r1)*r2-|r1||r2|).
Its magnitude and argument are exactly the source formula at a root.
Neither a nonzero shear nor a nonzero residue sum is assumed.
-/

namespace KempfNess.OrderTwo



noncomputable def residueProduct (r₁ r₂ : ℂ) : ℂ := star r₁ * r₂

noncomputable def residueMismatch (r₁ r₂ : ℂ) : ℂ :=
  residueProduct r₁ r₂ - (‖r₁‖ * ‖r₂‖ : ℝ)

theorem residueProduct_normSq (r₁ r₂ : ℂ) :
    Complex.normSq (residueProduct r₁ r₂) = (‖r₁‖ * ‖r₂‖) ^ 2 := by
  simp only [residueProduct, Complex.normSq_eq_norm_sq, norm_mul, norm_star]

theorem residueShear_sq (r₁ r₂ : ℂ) :
    residueShear r₁ r₂ ^ 2 = 2 * (‖r₁‖ * ‖r₂‖ - (residueProduct r₁ r₂).re) := by
  have hc := Complex.norm_mul_cos_arg (r₁ * star r₂)
  rw [norm_mul, norm_star] at hc
  have hr : (r₁ * star r₂).re = (residueProduct r₁ r₂).re := by
    simp [residueProduct, Complex.mul_re]
  rw [hr] at hc
  have hs := Real.sq_sqrt (mul_nonneg (norm_nonneg r₁) (norm_nonneg r₂))
  unfold residueShear
  rw [mul_pow, mul_pow, sq_abs, hs, Real.sin_sq_eq_half_sub]
  have he : 2 * (Complex.arg (r₁ * star r₂) / 2) = Complex.arg (r₁ * star r₂) := by ring
  rw [he]
  nlinarith

theorem residueMismatch_normSq (r₁ r₂ : ℂ) :
    Complex.normSq (residueMismatch r₁ r₂) =
      (‖r₁‖ * ‖r₂‖) * residueShear r₁ r₂ ^ 2 := by
  have hp := residueProduct_normSq r₁ r₂
  have hs := residueShear_sq r₁ r₂
  simp only [Complex.normSq_apply] at hp
  simp only [residueMismatch, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  linear_combination hp - (‖r₁‖ * ‖r₂‖) * hs

theorem residueMismatch_square (r₁ r₂ : ℂ) :
    residueMismatch r₁ r₂ ^ 2 =
      -residueProduct r₁ r₂ * ((residueShear r₁ r₂ ^ 2 : ℝ) : ℂ) := by
  have hp := residueProduct_normSq r₁ r₂
  have hs := residueShear_sq r₁ r₂
  simp only [Complex.normSq_apply] at hp
  apply Complex.ext <;>
    simp only [residueMismatch, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, sub_zero, mul_zero]
  · linear_combination -hp + (residueProduct r₁ r₂).re * hs
  · linear_combination (residueProduct r₁ r₂).im * hs

noncomputable def shearScale (D : ℝ) (r₁ r₂ : ℂ) (t : ℝ) : ℝ :=
  Real.cosh t / (D * Real.cosh t + residueTotal r₁ r₂)

noncomputable def shearEntry (D : ℝ) (r₁ r₂ : ℂ) (t : ℝ) : ℂ :=
  (shearScale D r₁ r₂ t : ℂ) * residueMismatch r₁ r₂

theorem shearScale_pos (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ) :
    0 < shearScale D r₁ r₂ t :=
  div_pos (Real.cosh_pos t)
    (add_pos_of_pos_of_nonneg (mul_pos hD (Real.cosh_pos t)) (residueTotal_nonneg r₁ r₂))

theorem root_cosh_identity (D : ℝ) (r₁ r₂ : ℂ) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    (D * Real.cosh t + residueTotal r₁ r₂) * Real.sinh t =
      residueShear r₁ r₂ * Real.cosh t := by
  unfold rootFunction at ht
  rw [Real.tanh_eq_sinh_div_cosh] at ht
  have he := congrArg (fun x : ℝ => x * Real.cosh t) ht
  field_simp [ne_of_gt (Real.cosh_pos t)] at he
  nlinarith

theorem shearScale_mul_shear (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    shearScale D r₁ r₂ t * residueShear r₁ r₂ = Real.sinh t := by
  have hn : D * Real.cosh t + residueTotal r₁ r₂ ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hD (Real.cosh_pos t))
      (residueTotal_nonneg r₁ r₂))
  unfold shearScale
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hn).mpr
  simpa [div_mul_eq_mul_div, mul_comm] using (root_cosh_identity D r₁ r₂ t ht).symm

theorem shearEntry_normSq (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    Complex.normSq (shearEntry D r₁ r₂ t) =
      (‖r₁‖ * ‖r₂‖) * Real.sinh t ^ 2 := by
  rw [shearEntry, map_mul, Complex.normSq_ofReal, residueMismatch_normSq]
  have he := congrArg (fun x : ℝ => x ^ 2) (shearScale_mul_shear D hD r₁ r₂ t ht)
  linear_combination (‖r₁‖ * ‖r₂‖) * he

theorem shearEntry_re (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    2 * (shearEntry D r₁ r₂ t).re = -residueShear r₁ r₂ * Real.sinh t := by
  have hs := residueShear_sq r₁ r₂
  have he := shearScale_mul_shear D hD r₁ r₂ t ht
  simp only [shearEntry, residueMismatch, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linear_combination shearScale D r₁ r₂ t * hs - residueShear r₁ r₂ * he

theorem shearEntry_square (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    shearEntry D r₁ r₂ t ^ 2 =
      -residueProduct r₁ r₂ * ((Real.sinh t ^ 2 : ℝ) : ℂ) := by
  rw [shearEntry, mul_pow, residueMismatch_square]
  have he := congrArg Complex.ofReal (shearScale_mul_shear D hD r₁ r₂ t ht)
  simp only [Complex.ofReal_mul] at he
  simp only [Complex.ofReal_pow]
  calc
    _ = -residueProduct r₁ r₂ *
        ((shearScale D r₁ r₂ t : ℂ) * (residueShear r₁ r₂ : ℂ)) ^ 2 := by ring
    _ = _ := by rw [he]

theorem shearEntry_scale (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ) :
    ((D * Real.cosh t + residueTotal r₁ r₂ : ℝ) : ℂ) * shearEntry D r₁ r₂ t =
      (Real.cosh t : ℂ) * residueMismatch r₁ r₂ := by
  have hn : D * Real.cosh t + residueTotal r₁ r₂ ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hD (Real.cosh_pos t))
      (residueTotal_nonneg r₁ r₂))
  have he : (D * Real.cosh t + residueTotal r₁ r₂) * shearScale D r₁ r₂ t =
      Real.cosh t := by
    unfold shearScale
    field_simp
  unfold shearEntry
  rw [← mul_assoc, ← Complex.ofReal_mul, he]

theorem shearEntry_add_star (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    shearEntry D r₁ r₂ t + star (shearEntry D r₁ r₂ t) =
      ((-residueShear r₁ r₂ * Real.sinh t : ℝ) : ℂ) := by
  apply Complex.ext
  · change (shearEntry D r₁ r₂ t).re + (shearEntry D r₁ r₂ t).re = _
    have he := shearEntry_re D hD r₁ r₂ t ht
    simpa only [two_mul] using he
  · change (shearEntry D r₁ r₂ t).im + -(shearEntry D r₁ r₂ t).im = 0
    ring

theorem norm_square_complex (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
  have he : (Complex.normSq z : ℂ) = star z * z := Complex.normSq_eq_conj_mul_self
  rw [← he, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem poleGap_complex (l₁ l₂ : ℂ) :
    (poleGap l₁ l₂ : ℂ) = (l₁ - l₂) * (star l₁ - star l₂) := by
  rw [poleGap, Complex.ofReal_pow, ← norm_square_complex, star_sub, mul_comm]

theorem residueMismatch_phase (r₁ r₂ : ℂ) :
    residueMismatch r₁ r₂ = ((‖r₁‖ * ‖r₂‖ : ℝ) : ℂ) *
      (-star (1 - Complex.exp ((Complex.arg (r₁ * star r₂) : ℂ) * Complex.I))) := by
  have he := Complex.norm_mul_exp_arg_mul_I (r₁ * star r₂)
  rw [norm_mul, norm_star] at he
  have hc := congrArg (starRingEnd ℂ) he
  simp only [map_mul, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj] at hc
  simp only [residueMismatch, residueProduct, Complex.star_def, map_sub, map_one]
  linear_combination -hc

theorem shearEntry_phase (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ) :
    Complex.arg (shearEntry D r₁ r₂ t) =
      Complex.arg (-star (1 - Complex.exp ((Complex.arg (r₁ * star r₂) : ℂ) * Complex.I))) := by
  rw [shearEntry, residueMismatch_phase, ← mul_assoc, ← Complex.ofReal_mul]
  exact Complex.arg_real_mul _
    (mul_pos (shearScale_pos D hD r₁ r₂ t)
      (mul_pos (norm_pos_iff.mpr hr₁) (norm_pos_iff.mpr hr₂)))

theorem shearEntry_norm (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    ‖shearEntry D r₁ r₂ t‖ = Real.sqrt (‖r₁‖ * ‖r₂‖) * Real.sinh t := by
  have hs := shearEntry_normSq D hD r₁ r₂ t ht
  rw [Complex.normSq_eq_norm_sq] at hs
  have hsq := Real.sq_sqrt (mul_nonneg (norm_nonneg r₁) (norm_nonneg r₂))
  have hsn : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht0
  have hprod : 0 ≤ Real.sqrt (‖r₁‖ * ‖r₂‖) * Real.sinh t :=
    mul_nonneg (Real.sqrt_nonneg _) hsn
  have he : (Real.sqrt (‖r₁‖ * ‖r₂‖) * Real.sinh t) ^ 2 =
      ‖shearEntry D r₁ r₂ t‖ ^ 2 := by rw [mul_pow, hsq, hs]
  nlinarith [norm_nonneg (shearEntry D r₁ r₂ t)]

theorem shearEntry_residue_cross (D : ℝ) (r₁ r₂ : ℂ) (t : ℝ) :
    shearEntry D r₁ r₂ t * star (residueProduct r₁ r₂) +
      star (shearEntry D r₁ r₂ t) * residueProduct r₁ r₂ =
      -((‖r₁‖ * ‖r₂‖ : ℝ) : ℂ) *
        (shearEntry D r₁ r₂ t + star (shearEntry D r₁ r₂ t)) := by
  have he : ((‖r₁‖ * ‖r₂‖ : ℝ) : ℂ) ^ 2 =
      (starRingEnd ℂ) (residueProduct r₁ r₂) * residueProduct r₁ r₂ := by
    have hn : (Complex.normSq (residueProduct r₁ r₂) : ℂ) =
        star (residueProduct r₁ r₂) * residueProduct r₁ r₂ :=
      Complex.normSq_eq_conj_mul_self
    rw [residueProduct_normSq, Complex.ofReal_pow] at hn
    exact hn
  simp only [shearEntry, residueMismatch, Complex.star_def, map_mul, map_sub,
    Complex.conj_ofReal]
  linear_combination (-2 * (shearScale D r₁ r₂ t : ℂ)) * he

theorem shearEntry_eq_of_norm_phase (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂)
    (z : ℂ) (hn : ‖z‖ = Real.sqrt (‖r₁‖ * ‖r₂‖) * Real.sinh t)
    (ha : Complex.arg z =
      Complex.arg (-star (1 - Complex.exp ((Complex.arg (r₁ * star r₂) : ℂ) * Complex.I)))) :
    z = shearEntry D r₁ r₂ t := by
  exact Complex.ext_norm_arg (hn.trans (shearEntry_norm D hD r₁ r₂ t ht0 ht).symm)
    (ha.trans (shearEntry_phase D hD r₁ r₂ hr₁ hr₂ t).symm)

theorem residue_sum_norm_sq (r₁ r₂ : ℂ) :
    residueTotal r₁ r₂ ^ 2 - residueShear r₁ r₂ ^ 2 = ‖r₁ + r₂‖ ^ 2 := by
  have hs := residueShear_sq r₁ r₂
  have h1 := Complex.normSq_eq_norm_sq r₁
  have h2 := Complex.normSq_eq_norm_sq r₂
  simp only [Complex.normSq_apply] at h1 h2
  simp only [residueProduct, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at hs
  rw [← Complex.normSq_eq_norm_sq]
  simp only [residueTotal, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  linear_combination -hs - h1 - h2

theorem zero_shear_root (D : ℝ) (hD : 0 < D) (r₁ r₂ : ℂ) (t : ℝ)
    (hQ : residueShear r₁ r₂ = 0)
    (ht : rootFunction D (residueTotal r₁ r₂) t = residueShear r₁ r₂) : t = 0 :=
  (root_zero_iff hD (residueTotal_nonneg r₁ r₂)).mp (ht.trans hQ)

theorem residueShear_eq_sqrt (r₁ r₂ : ℂ) :
    residueShear r₁ r₂ =
      Real.sqrt (2 * (‖r₁‖ * ‖r₂‖ - (residueProduct r₁ r₂).re)) := by
  rw [← residueShear_sq, Real.sqrt_sq (residueShear_nonneg r₁ r₂)]

theorem residueShear_continuousAt {α : Type*} [TopologicalSpace α]
    (r₁ r₂ : α → ℂ) (x : α) (h1 : ContinuousAt r₁ x) (h2 : ContinuousAt r₂ x) :
    ContinuousAt (fun y => residueShear (r₁ y) (r₂ y)) x := by
  simp_rw [residueShear_eq_sqrt]
  apply ContinuousAt.sqrt
  apply continuousAt_const.mul
  apply (h1.norm.mul h2.norm).sub
  exact Complex.continuous_re.continuousAt.comp (h1.star.mul h2)

end KempfNess.OrderTwo
