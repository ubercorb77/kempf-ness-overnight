import KempfNess.EntropyTwoBlock
import KempfNess.OrderTwoBoundary

/-! The native moment equation, balanced source root, finite-beta formula and singular boundaries. -/

namespace KempfNess.EntropyTwo

open Matrix Realization MetricTwo

theorem algebraicFamily_entries (c s : ℝ) (l psi : Fin 2 → ℂ) :
    algebraicFamily c s l psi =
      ⟨!![(c:ℂ)^2*l 0-(s:ℂ)^2*l 1, Complex.I*(c:ℂ)*(s:ℂ)*(l 1-l 0);
        Complex.I*(c:ℂ)*(s:ℂ)*(l 1-l 0), (c:ℂ)^2*l 1-(s:ℂ)^2*l 0],
       (fun i _ => ![(c:ℂ)*psi 0+Complex.I*(s:ℂ)*psi 1,
          -Complex.I*(s:ℂ)*psi 0+(c:ℂ)*psi 1] i),
       (fun _ i => ![(c:ℂ)*psi 0+Complex.I*(s:ℂ)*psi 1,
          -Complex.I*(s:ℂ)*psi 0+(c:ℂ)*psi 1] i)⟩ := by
  simp only [algebraicFamily, KempfNess.Realization.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail,
      Fin.sum_univ_two, Matrix.diagonal_apply, Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem algebraic_moment_entry (c s : ℝ) (l psi : Fin 2 → ℂ) :
    ((algebraicFamily c s l psi).moment 0 1).im =
      ‖l 1-l 0‖^2 * (2*c*s) * (c^2+s^2) +
        (‖psi 0‖^2+‖psi 1‖^2) * (2*c*s) - signedShear psi * (c^2+s^2) := by
  rw [algebraicFamily_entries]
  simp only [← Complex.normSq_eq_norm_sq]
  norm_num [Realization.moment, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail,
    Fin.sum_univ_two, Fin.sum_univ_one, Complex.normSq_apply, pow_two,
    signedShear, Complex.mul_re, Complex.mul_im, Complex.star_def]
  ring

theorem elementary_balance_stationarity (a : ℝ) (l psi : Fin 2 → ℂ)
    (hmu : (elementaryFamily a l psi).MomentZero) :
    ‖l 1-l 0‖^2 * Real.sinh a * Real.cosh a +
      (‖psi 0‖^2+‖psi 1‖^2) * Real.sinh a - signedShear psi * Real.cosh a = 0 := by
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) hmu
  change ((elementaryFamily a l psi).moment 0 1).im = 0 at he
  rw [elementaryFamily_eq_algebraic, algebraic_moment_entry] at he
  have hc : Real.cosh (a/2)^2+Real.sinh (a/2)^2 = Real.cosh a := by
    rw [← Real.cosh_two_mul]
    congr 1
    ring
  have hs : 2*Real.cosh (a/2)*Real.sinh (a/2) = Real.sinh a := by
    rw [show 2*Real.cosh (a/2)*Real.sinh (a/2) =
      2*Real.sinh (a/2)*Real.cosh (a/2) by ring, ← Real.sinh_two_mul]
    congr 1
    ring
  simpa only [hc, hs] using he

noncomputable def regularOmega (D P Q t : ℝ) : ℝ :=
  D * Real.cosh (2*t) + P * Real.cosh t - Q * Real.sinh t

theorem stationary_omega_value (D P Q a : ℝ)
    (h : D*Real.sinh a*Real.cosh a+P*Real.sinh a-Q*Real.cosh a = 0) :
    regularOmega D P Q a = D * Real.cosh a^2 + P / Real.cosh a := by
  rw [regularOmega, Real.cosh_two_mul]
  field_simp [ne_of_gt (Real.cosh_pos a)]
  linear_combination (Real.sinh a) * h + P * Real.cosh_sq_sub_sinh_sq a

theorem omega_balanced_value (a : ℝ) (l psi : Fin 2 → ℂ)
    (hmu : (elementaryFamily a l psi).MomentZero) :
    omega a l psi = ‖l 1-l 0‖^2 * Real.cosh a^2 +
      (‖psi 0‖^2+‖psi 1‖^2) / Real.cosh a :=
  stationary_omega_value _ _ _ a (elementary_balance_stationarity a l psi hmu)

theorem regularOmega_root_value (D P Q t : ℝ)
    (ht : OrderTwo.rootFunction D P t = Q) :
    regularOmega D P Q t = D * Real.cosh t^2 + P / Real.cosh t := by
  apply stationary_omega_value
  rw [OrderTwo.rootFunction, Real.tanh_eq_sinh_div_cosh] at ht
  field_simp [ne_of_gt (Real.cosh_pos t)] at ht
  linear_combination ht

theorem balanced_parameter_omega (l r psi : Fin 2 → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (hmu : (symmetricSpectralFamily
      (SkewExponential.halfGauge (SkewExponential.generator K)) l psi).MomentZero)
    (t : ℝ) (ht0 : 0 ≤ t)
    (ht : OrderTwo.rootFunction (OrderTwo.poleGap (l 0) (l 1))
      (OrderTwo.residueTotal (r 0) (r 1)) t = OrderTwo.residueShear (r 0) (r 1)) :
    omega (K 0 1) l psi = regularOmega (OrderTwo.poleGap (l 0) (l 1))
      (OrderTwo.residueTotal (r 0) (r 1)) (OrderTwo.residueShear (r 0) (r 1)) t := by
  have hb : (elementaryFamily (K 0 1) l psi).MomentZero := by
    rw [← spectralFamily_elementary K hK]
    exact hmu
  have hn (i : Fin 2) : ‖psi i‖^2 = ‖r i‖ := by rw [← norm_pow, hroot i]
  rw [omega_balanced_value _ l psi hb, regularOmega_root_value _ _ _ t ht, hn 0, hn 1]
  have hd : ‖l 1-l 0‖^2 = OrderTwo.poleGap (l 0) (l 1) := by
    rw [OrderTwo.poleGap, norm_sub_rev]
  rw [hd]
  rcases balanced_parameter_eq_signed_root l r psi hl hr hroot K hK hmu t ht0 ht with h | h
  · rw [h]
    rfl
  · rw [h, Real.cosh_neg]
    rfl

theorem regularOmega_finiteBeta (D : ℝ) (r₀ r₁ : ℂ) (hr : r₀+r₁ ≠ 0) (t : ℝ) :
    regularOmega D (OrderTwo.residueTotal r₀ r₁) (OrderTwo.residueShear r₀ r₁) t =
      D * Real.cosh (2*t) + ‖r₀+r₁‖ * Real.cosh (OrderTwo.finiteBeta r₀ r₁-t) := by
  have he := OrderTwo.auxiliary_energy_identity (OrderTwo.finiteBeta_cosh r₀ r₁ hr)
    (OrderTwo.finiteBeta_sinh r₀ r₁ hr) t
  unfold regularOmega
  linarith

theorem regularOmega_opposite (D : ℝ) (r : ℂ) (t : ℝ) :
    regularOmega D (OrderTwo.residueTotal r (-r)) (OrderTwo.residueShear r (-r)) t =
      D * Real.cosh (2*t) + 2 * ‖r‖ * Real.exp (-t) := by
  rw [regularOmega, OrderTwo.opposite_residues_shear_general]
  simp only [OrderTwo.residueTotal, norm_neg]
  linear_combination 2*‖r‖ * Real.cosh_sub_sinh t

theorem regularOmega_zero (D P : ℝ) : regularOmega D P 0 0 = D+P := by
  simp [regularOmega]

end KempfNess.EntropyTwo
