import KempfNess.OrderTwoGram
import KempfNess.OrderTwoAlgebra
import KempfNess.OrderTwoCanonical
import KempfNess.BalanceUniqueness

/-!
The scalar root solves the original matrix moment equation.
Positive square roots give an actual balancing gauge; minimal-fiber uniqueness
and global minimality identify the displayed Gram matrix with the source optimum.
No nonminimal closed-orbit or Hamiltonian interpretation is assumed.
-/

namespace KempfNess.OrderTwo

open Matrix Realization
open scoped ComplexOrder Matrix.Norms.Elementwise

theorem gram_master_equation (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    let G := gramData (poleGap l₁ l₂) r₁ r₂ t
    let v := canonical l₁ l₂ r₁ r₂
    G * v.A * G⁻¹ * v.Aᴴ * G - v.Aᴴ * G * v.A +
      G * v.B * v.Bᴴ * G - v.Cᴴ * v.C = 0 := by
  let D := poleGap l₁ l₂
  let p : ℂ := ‖r₁‖
  let q : ℂ := ‖r₂‖
  let c : ℂ := Real.cosh t
  let s : ℂ := Real.sinh t
  let Q : ℂ := residueShear r₁ r₂
  let z := shearEntry D r₁ r₂ t
  let r := residueProduct r₁ r₂
  have hD : 0 < D := poleGap_pos hl
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₁)
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₂)
  have hc : c ^ 2 - s ^ 2 = 1 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.cosh_sq_sub_sinh_sq t)
  have hroot : ((D : ℂ) * c + p + q) * s = Q * c := by
    simpa only [residueTotal, Complex.ofReal_add, Complex.ofReal_mul, add_assoc] using
      congrArg Complex.ofReal (root_cosh_identity D r₁ r₂ t ht)
  have hz : z * star z = p * q * s ^ 2 := by
    have he : (Complex.normSq z : ℂ) = star z * z := Complex.normSq_eq_conj_mul_self
    rw [shearEntry_normSq D hD r₁ r₂ t ht] at he
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, mul_comm z] using he.symm
  have hsum : z + star z = -Q * s := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_mul] using
      shearEntry_add_star D hD r₁ r₂ t ht
  have hscale : ((D : ℂ) * c + p + q) * z = c * (r - p * q) := by
    simpa only [residueTotal, residueMismatch, Complex.ofReal_mul,
      Complex.ofReal_add, add_assoc] using shearEntry_scale D hD r₁ r₂ t
  have hzsq : z ^ 2 = -r * s ^ 2 := by
    simpa only [Complex.ofReal_pow] using shearEntry_square D hD r₁ r₂ t ht
  have hwscale : ((D : ℂ) * c + p + q) * star z = c * (star r - p * q) := by
    simpa only [p, q, c, map_mul, map_add, map_sub, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) hscale
  have hwsq : star z ^ 2 = -star r * s ^ 2 := by
    simpa only [s, map_mul, map_neg, map_pow, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) hzsq
  have h00 := diagonal_balance_certificate (D : ℂ) p q c s Q z (star z)
    hc hroot hz hsum
  have h11 := diagonal_balance_certificate (D : ℂ) q p c s Q (star z) z
    hc (by simpa only [add_right_comm] using hroot)
    (by simpa only [mul_comm] using hz) (by simpa only [add_comm] using hsum)
  have h01 := off_diagonal_balance_certificate (D : ℂ) p q c s z r hc hscale hzsq
  have h10 := off_diagonal_balance_certificate (D : ℂ) p q c s (star z) (star r)
    hc hwscale hwsq
  have hG : gramData D r₁ r₂ t = !![p * c, z; star z, q * c] := by
    simp only [gramData, Complex.ofReal_mul]
    rfl
  have hA : (canonical l₁ l₂ r₁ r₂).A = !![l₁, 0; 0, l₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [canonical]
  have hC : (canonical l₁ l₂ r₁ r₂).Cᴴ * (canonical l₁ l₂ r₁ r₂).C =
      !![p ^ 2, r; star r, q ^ 2] := by
    have hn1 : (starRingEnd ℂ) r₁ * r₁ = p ^ 2 := norm_square_complex r₁
    have hn2 : (starRingEnd ℂ) r₂ * r₂ = q ^ 2 := norm_square_complex r₂
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [canonical, Matrix.mul_apply, Fin.sum_univ_one, r,
        residueProduct, hn1, hn2]
    ring
  have hB : (canonical l₁ l₂ r₁ r₂).B * (canonical l₁ l₂ r₁ r₂).Bᴴ =
      !![1, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [canonical, Matrix.mul_apply, Fin.sum_univ_one]
  have hstate := two_state_hyperbolic p q c s z (star z) l₁ l₂ hp hq hc hz
  dsimp only at hstate
  rw [← poleGap_complex] at hstate
  dsimp only
  rw [Matrix.mul_assoc _ (canonical l₁ l₂ r₁ r₂).B (canonical l₁ l₂ r₁ r₂).Bᴴ,
    hB, hC, hG, hA, hstate]
  simp only [Complex.star_def] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [canonical, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  · linear_combination h00
  · linear_combination h01
  · linear_combination h10
  · linear_combination h11

theorem gram_balances (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂)
    (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      gramData (poleGap l₁ l₂) r₁ r₂ t) :
    (gauge g (canonical l₁ l₂ r₁ r₂)).MomentZero := by
  apply (gauge_moment_zero_iff_gram_equation _ _).mpr
  rw [hg]
  exact gram_master_equation l₁ l₂ r₁ r₂ hl hr₁ hr₂ t ht

theorem exists_balanced_gram (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂) :
    ∃ g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (g : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) =
        gramData (poleGap l₁ l₂) r₁ r₂ t ∧
      (gauge g (canonical l₁ l₂ r₁ r₂)).MomentZero := by
  obtain ⟨g, hp, hg⟩ := exists_gauge_with_gram _
    (gram_posDef _ (poleGap_pos hl) r₁ r₂ hr₁ hr₂ t ht)
  exact ⟨g, hp, hg, gram_balances l₁ l₂ r₁ r₂ hl hr₁ hr₂ t ht g hg⟩

theorem balanced_gram_unique (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂)
    (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : (gauge g (canonical l₁ l₂ r₁ r₂)).MomentZero) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      gramData (poleGap l₁ l₂) r₁ r₂ t := by
  obtain ⟨q, _, hq, hqm⟩ := exists_balanced_gram l₁ l₂ r₁ r₂ hl hr₁ hr₂ t ht
  have hmin := minimal_gauge _ (canonical_minimal l₁ l₂ r₁ r₂ hl hr₁ hr₂) q
  have he : gauge (g * q⁻¹) (gauge q (canonical l₁ l₂ r₁ r₂)) =
      gauge g (canonical l₁ l₂ r₁ r₂) := by
    rw [← gauge_mul]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hu := balanced_gauge_unitary _ hmin.1 hqm (g * q⁻¹)
    (by simpa only [he] using hg)
  exact (gram_eq_of_unitary_quotient g q hu).trans hq

theorem gram_global_minimum (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (t : ℝ)
    (ht : rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂)
    (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      gramData (poleGap l₁ l₂) r₁ r₂ t)
    (w : KempfNess.Realization 2 1 1)
    (hw : w.rationalTransfer = (canonical l₁ l₂ r₁ r₂).rationalTransfer) :
    (gauge g (canonical l₁ l₂ r₁ r₂)).energy ≤ w.energy := by
  apply minimal_balanced_fiber_minimum _
    (minimal_gauge _ (canonical_minimal l₁ l₂ r₁ r₂ hl hr₁ hr₂) g)
    (gram_balances l₁ l₂ r₁ r₂ hl hr₁ hr₂ t ht g hg)
  rw [rationalTransfer_gauge]
  exact hw.symm

theorem order_two_balanced_realization (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧
      rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) t = residueShear r₁ r₂ ∧
      ∃ g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
        (g : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) =
          gramData (poleGap l₁ l₂) r₁ r₂ t ∧
        (gauge g (canonical l₁ l₂ r₁ r₂)).Minimal ∧
        (gauge g (canonical l₁ l₂ r₁ r₂)).MomentZero ∧
        (gauge g (canonical l₁ l₂ r₁ r₂)).rationalTransfer 0 0 =
          RatFunc.C r₁ / (RatFunc.X - RatFunc.C l₁) +
          RatFunc.C r₂ / (RatFunc.X - RatFunc.C l₂) ∧
        ∀ w : KempfNess.Realization 2 1 1,
          w.rationalTransfer = (canonical l₁ l₂ r₁ r₂).rationalTransfer →
          (gauge g (canonical l₁ l₂ r₁ r₂)).energy ≤ w.energy := by
  obtain ⟨t, ⟨ht0, ht⟩, _⟩ := existsUnique_root_from_data l₁ l₂ r₁ r₂ hl
  obtain ⟨g, hp, hg, hm⟩ := exists_balanced_gram l₁ l₂ r₁ r₂ hl hr₁ hr₂ t ht
  refine ⟨t, ht0, ht, g, hp, hg,
    minimal_gauge _ (canonical_minimal l₁ l₂ r₁ r₂ hl hr₁ hr₂) g, hm, ?_, ?_⟩
  · rw [rationalTransfer_gauge, canonical_transfer]
  · exact gram_global_minimum l₁ l₂ r₁ r₂ hl hr₁ hr₂ t ht g hg

end KempfNess.OrderTwo
