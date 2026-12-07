import KempfNess.OrderTwoEnergy
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
When h=|r1+r2| is nonzero, beta=arsinh(Q/h) has the source sinh, cosh
and tanh identities and bounds the root. The finite-beta energy formula is
proved only on that domain. The regular energy formula also gives the
opposite-residue expression D*sinh(t)^2+4*|r|*exp(-t).
-/

namespace KempfNess.OrderTwo

open Matrix Realization
open scoped ComplexOrder Matrix.Norms.Elementwise

noncomputable def finiteBeta (r₁ r₂ : ℂ) : ℝ :=
  Real.arsinh (residueShear r₁ r₂ / ‖r₁ + r₂‖)

theorem finiteBeta_nonneg (r₁ r₂ : ℂ) : 0 ≤ finiteBeta r₁ r₂ :=
  Real.arsinh_nonneg_iff.mpr (div_nonneg (residueShear_nonneg r₁ r₂) (norm_nonneg _))

theorem finiteBeta_sinh (r₁ r₂ : ℂ) (hr : r₁ + r₂ ≠ 0) :
    ‖r₁ + r₂‖ * Real.sinh (finiteBeta r₁ r₂) = residueShear r₁ r₂ := by
  rw [finiteBeta, Real.sinh_arsinh]
  field_simp [norm_ne_zero_iff.mpr hr]

theorem finiteBeta_cosh (r₁ r₂ : ℂ) (hr : r₁ + r₂ ≠ 0) :
    ‖r₁ + r₂‖ * Real.cosh (finiteBeta r₁ r₂) = residueTotal r₁ r₂ := by
  have hs := finiteBeta_sinh r₁ r₂ hr
  have hd := residue_sum_norm_sq r₁ r₂
  have hc := Real.cosh_sq_sub_sinh_sq (finiteBeta r₁ r₂)
  have he : (‖r₁ + r₂‖ * Real.cosh (finiteBeta r₁ r₂)) ^ 2 =
      residueTotal r₁ r₂ ^ 2 := by
    have hsq := congrArg (fun x : ℝ => x ^ 2) hs
    linear_combination ‖r₁ + r₂‖ ^ 2 * hc + hsq - hd
  have hpos := mul_pos (norm_pos_iff.mpr hr) (Real.cosh_pos (finiteBeta r₁ r₂))
  nlinarith [residueTotal_nonneg r₁ r₂]

theorem finiteBeta_tanh (r₁ r₂ : ℂ) (hr : r₁ + r₂ ≠ 0) :
    Real.tanh (finiteBeta r₁ r₂) = residueShear r₁ r₂ / residueTotal r₁ r₂ := by
  rw [Real.tanh_eq_sinh_div_cosh, ← finiteBeta_sinh r₁ r₂ hr,
    ← finiteBeta_cosh r₁ r₂ hr]
  field_simp [norm_ne_zero_iff.mpr hr]
  ring

theorem gram_energy_finiteBeta (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr : r₁ + r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂)
    (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      gramData (poleGap l₁ l₂) r₁ r₂ t) :
    (gauge g (canonical l₁ l₂ r₁ r₂)).energy =
      ‖l₁‖ ^ 2 + ‖l₂‖ ^ 2 + poleGap l₁ l₂ * Real.sinh t ^ 2 +
        2 * ‖r₁ + r₂‖ * Real.cosh (finiteBeta r₁ r₂ - t) := by
  rw [gram_energy_value l₁ l₂ r₁ r₂ hl hr₁ hr₂ t ht g hg]
  have he := auxiliary_energy_identity (finiteBeta_cosh r₁ r₂ hr)
    (finiteBeta_sinh r₁ r₂ hr) t
  unfold reducedEnergy
  linear_combination -2 * he

theorem root_le_finiteBeta (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr : r₁ + r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    t ≤ finiteBeta r₁ r₂ :=
  root_le_finite_beta (poleGap_pos hl)
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hr₁) (norm_nonneg r₂))
    (finiteBeta_nonneg r₁ r₂) (finiteBeta_tanh r₁ r₂ hr) ht

theorem opposite_residues_shear_general (r : ℂ) : residueShear r (-r) = 2 * ‖r‖ := by
  have he := residue_sum_norm_sq r (-r)
  simp only [residueTotal, norm_neg, add_neg_cancel, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_eq_zero] at he
  nlinarith [residueShear_nonneg r (-r), norm_nonneg r]

theorem reducedEnergy_opposite (D : ℝ) (r : ℂ) (t : ℝ) :
    reducedEnergy D (residueTotal r (-r)) (residueShear r (-r)) t =
      D * Real.sinh t ^ 2 + 4 * ‖r‖ * Real.exp (-t) := by
  rw [opposite_residues_shear_general]
  simp only [reducedEnergy, residueTotal, norm_neg]
  linear_combination 4 * ‖r‖ * Real.cosh_sub_sinh t

end KempfNess.OrderTwo
