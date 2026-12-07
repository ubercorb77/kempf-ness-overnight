import KempfNess.PolynomialLossDegree
import KempfNess.PolynomialMomentLie

/-! Derivative degree bounds and target-independent high coefficients for horizon four. -/

namespace KempfNess.PolynomialInvariants

open MvPolynomial

theorem totalDegree_pderiv_le {R σ : Type*} [CommRing R]
    (p : MvPolynomial σ R) (i : σ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  have he := congrArg (pderiv i) (sum_homogeneousComponent p)
  rw [map_sum] at he
  rw [← he]
  apply totalDegree_finsetSum_le
  intro n hn
  exact (homogeneousComponent_isHomogeneous n p).pderiv.totalDegree_le.trans (by
    have := Finset.mem_range.mp hn
    omega)

theorem liePolynomial_totalDegree_le {σ : Type*} [Fintype σ]
    (p loss : MvPolynomial σ ℝ) :
    (liePolynomial p loss).totalDegree ≤ (p.totalDegree - 1) + (loss.totalDegree - 1) := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_pderiv_le p i) (totalDegree_pderiv_le loss i))

theorem liePolynomial_add_right {σ : Type*} [Fintype σ]
    (p loss₁ loss₂ : MvPolynomial σ ℝ) :
    liePolynomial p (loss₁ + loss₂) = liePolynomial p loss₁ + liePolynomial p loss₂ := by
  simp [liePolynomial, mul_add, Finset.sum_add_distrib]

theorem liePolynomial_loss_split (p : CoordinatePolynomial ℝ)
    (K : ℕ) (target : ℕ → ℂ) :
    liePolynomial p (lossPolynomial K target) =
      liePolynomial p (zeroLossPolynomial K) + liePolynomial p (targetCorrection K target) := by
  rw [lossPolynomial_split, liePolynomial_add_right]

theorem target_lie_totalDegree_le (p : CoordinatePolynomial ℝ) (d : ℕ)
    (hp : p.totalDegree ≤ d) (hd : 1 ≤ d) (target : ℕ → ℂ) :
    (liePolynomial p (targetCorrection 4 target)).totalDegree ≤ d + 3 := by
  apply (liePolynomial_totalDegree_le _ _).trans
  have ht := targetCorrection_four_totalDegree target
  omega

theorem high_coefficient_target_independent (p : CoordinatePolynomial ℝ) (d : ℕ)
    (hp : p.totalDegree ≤ d) (hd : 1 ≤ d) (target : ℕ → ℂ)
    (m : Fin 16 →₀ ℕ) (hm : d + 3 < ∑ i ∈ m.support, m i) :
    coeff m (liePolynomial p (lossPolynomial 4 target)) =
      coeff m (liePolynomial p (zeroLossPolynomial 4)) := by
  rw [liePolynomial_loss_split, coeff_add]
  have hz : coeff m (liePolynomial p (targetCorrection 4 target)) = 0 :=
    coeff_eq_zero_of_totalDegree_lt ((target_lie_totalDegree_le p d hp hd target).trans_lt hm)
  rw [hz, add_zero]

theorem liePolynomial_sub {σ : Type*} [Fintype σ] (p q loss : MvPolynomial σ ℝ) :
    liePolynomial (p - q) loss = liePolynomial p loss - liePolynomial q loss := by
  simp [liePolynomial, sub_mul, Finset.sum_sub_distrib]

theorem liePolynomial_smul {σ : Type*} [Fintype σ] (a : ℝ) (p loss : MvPolynomial σ ℝ) :
    liePolynomial (a • p) loss = a • liePolynomial p loss := by
  simp only [liePolynomial, Derivation.map_smul, smul_mul_assoc, Finset.smul_sum]

end KempfNess.PolynomialInvariants
