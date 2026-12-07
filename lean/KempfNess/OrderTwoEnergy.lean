import KempfNess.OrderTwoBalance

/-!
The actual realization energy equals the pole norm squares plus
D*sinh(t)^2+2*(P*cosh(t)-Q*sinh(t)). This holds throughout the original
distinct-pole/nonzero-residue domain, including opposite residues.
-/

namespace KempfNess.OrderTwo

open Matrix Realization
open scoped ComplexOrder Matrix.Norms.Elementwise

theorem gram_energy_value (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂)
    (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      gramData (poleGap l₁ l₂) r₁ r₂ t) :
    (gauge g (canonical l₁ l₂ r₁ r₂)).energy =
      ‖l₁‖ ^ 2 + ‖l₂‖ ^ 2 +
        reducedEnergy (poleGap l₁ l₂) (residueTotal r₁ r₂) (residueShear r₁ r₂) t := by
  let D := poleGap l₁ l₂
  let p : ℂ := ‖r₁‖
  let q : ℂ := ‖r₂‖
  let c : ℂ := Real.cosh t
  let s : ℂ := Real.sinh t
  let z := shearEntry D r₁ r₂ t
  have hD : 0 < D := poleGap_pos hl
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₁)
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₂)
  have hc : c ^ 2 - s ^ 2 = 1 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.cosh_sq_sub_sinh_sq t)
  have hz : z * star z = p * q * s ^ 2 := by
    have he : (Complex.normSq z : ℂ) = star z * z := Complex.normSq_eq_conj_mul_self
    rw [shearEntry_normSq D hD r₁ r₂ t ht] at he
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, mul_comm z] using he.symm
  have hd : (p * c) * (q * c) - z * star z = p * q := by
    linear_combination p * q * hc - hz
  have hG : gramData D r₁ r₂ t = !![p * c, z; star z, q * c] := by
    simp only [gramData, Complex.ofReal_mul]
    rfl
  have hA : (canonical l₁ l₂ r₁ r₂).A = !![l₁, 0; 0, l₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [canonical]
  have hstate := two_state_trace_hyperbolic p q c s z (star z) l₁ l₂ hp hq hc hz
  dsimp only at hstate
  rw [norm_square_complex, norm_square_complex, ← poleGap_complex] at hstate
  have hinput : Matrix.trace ((canonical l₁ l₂ r₁ r₂).Bᴴ *
      gramData D r₁ r₂ t * (canonical l₁ l₂ r₁ r₂).B) =
      (p + q) * c + (z + star z) := by
    rw [hG]
    norm_num [canonical, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.conjTranspose_apply]
    ring
  have hcross : z * (r₁ * star r₂) + star z * (r₂ * star r₁) =
      -(p * q) * (z + star z) := by
    have he := shearEntry_residue_cross D r₁ r₂ t
    simpa only [residueProduct, Complex.star_def, map_mul, Complex.conj_conj,
      Complex.ofReal_mul, mul_comm r₂] using he
  have houtput : Matrix.trace ((canonical l₁ l₂ r₁ r₂).C *
      (gramData D r₁ r₂ t)⁻¹ * (canonical l₁ l₂ r₁ r₂).Cᴴ) =
      (p + q) * c + (z + star z) := by
    rw [hG]
    change Matrix.trace (!![r₁, r₂] * _ * (!![r₁, r₂] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ) = _
    rw [two_output_trace (p * c) (q * c) z (star z) r₁ r₂
      (by rw [hd]; exact mul_ne_zero hp hq), hd,
      norm_square_complex, norm_square_complex, hcross]
    change ((q * c) * p ^ 2 + (p * c) * q ^ 2 - (-(p * q) * (z + star z))) /
      (p * q) = _
    field_simp
    ring
  rw [gauge_energy_gram, hg, hinput, houtput, hG, hA, hstate]
  have hsum := shearEntry_add_star D hD r₁ r₂ t ht
  change z + star z = _ at hsum
  rw [hsum]
  simp only [p, q, c, s, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  dsimp [reducedEnergy, residueTotal, D]
  ring

end KempfNess.OrderTwo
