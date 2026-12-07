import KempfNess.PolynomialLoss
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Homogeneous Markov degrees and the exact target-dependent loss correction. -/

namespace KempfNess.PolynomialInvariants

open MvPolynomial

theorem complexPolynomialMul_homogeneous {R : Type*} [CommRing R]
    (a b : CoordinatePolynomial R × CoordinatePolynomial R) (d e : ℕ)
    (ha : a.1.IsHomogeneous d ∧ a.2.IsHomogeneous d)
    (hb : b.1.IsHomogeneous e ∧ b.2.IsHomogeneous e) :
    (complexPolynomialMul a b).1.IsHomogeneous (d + e) ∧
      (complexPolynomialMul a b).2.IsHomogeneous (d + e) :=
  ⟨(ha.1.mul hb.1).sub (ha.2.mul hb.2), (ha.1.mul hb.2).add (ha.2.mul hb.1)⟩

theorem complexPolynomial_add_homogeneous {R : Type*} [CommRing R]
    (a b : CoordinatePolynomial R × CoordinatePolynomial R) (d : ℕ)
    (ha : a.1.IsHomogeneous d ∧ a.2.IsHomogeneous d)
    (hb : b.1.IsHomogeneous d ∧ b.2.IsHomogeneous d) :
    (a + b).1.IsHomogeneous d ∧ (a + b).2.IsHomogeneous d :=
  ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem statePolynomial_homogeneous {R : Type*} [CommRing R] (i j : Fin 2) :
    (statePolynomial (R := R) i j).1.IsHomogeneous 1 ∧
      (statePolynomial (R := R) i j).2.IsHomogeneous 1 := by
  fin_cases i <;> fin_cases j
  all_goals exact ⟨isHomogeneous_X _ _, isHomogeneous_X _ _⟩

theorem inputPolynomial_homogeneous {R : Type*} [CommRing R] (i : Fin 2) :
    (inputPolynomial (R := R) i).1.IsHomogeneous 1 ∧
      (inputPolynomial (R := R) i).2.IsHomogeneous 1 := by
  fin_cases i
  all_goals exact ⟨isHomogeneous_X _ _, isHomogeneous_X _ _⟩

theorem outputPolynomial_homogeneous {R : Type*} [CommRing R] (i : Fin 2) :
    (outputPolynomial (R := R) i).1.IsHomogeneous 1 ∧
      (outputPolynomial (R := R) i).2.IsHomogeneous 1 := by
  fin_cases i
  all_goals exact ⟨isHomogeneous_X _ _, isHomogeneous_X _ _⟩

theorem columnPolynomial_homogeneous {R : Type*} [CommRing R] (k : ℕ) (i : Fin 2) :
    (columnPolynomial (R := R) k i).1.IsHomogeneous (k + 1) ∧
      (columnPolynomial (R := R) k i).2.IsHomogeneous (k + 1) := by
  induction k generalizing i with
  | zero => exact inputPolynomial_homogeneous i
  | succ k hk =>
      have h := complexPolynomial_add_homogeneous (R := R) _ _ (1 + (k + 1))
        (complexPolynomialMul_homogeneous _ _ 1 (k + 1)
          (statePolynomial_homogeneous i 0) (hk 0))
        (complexPolynomialMul_homogeneous _ _ 1 (k + 1)
          (statePolynomial_homogeneous i 1) (hk 1))
      simpa [columnPolynomial, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem markovPolynomial_homogeneous {R : Type*} [CommRing R] (k : ℕ) :
    (markovPolynomial (R := R) k).1.IsHomogeneous (k + 2) ∧
      (markovPolynomial (R := R) k).2.IsHomogeneous (k + 2) := by
  have h := complexPolynomial_add_homogeneous (R := R) _ _ (1 + (k + 1))
    (complexPolynomialMul_homogeneous _ _ 1 (k + 1)
      (outputPolynomial_homogeneous 0) (columnPolynomial_homogeneous k 0))
    (complexPolynomialMul_homogeneous _ _ 1 (k + 1)
      (outputPolynomial_homogeneous 1) (columnPolynomial_homogeneous k 1))
  simpa [markovPolynomial, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

noncomputable def zeroLossPolynomial {R : Type*} [CommRing R] (K : ℕ) :
    CoordinatePolynomial R :=
  ∑ k ∈ Finset.range K, ((markovPolynomial k).1 ^ 2 + (markovPolynomial k).2 ^ 2)

noncomputable def targetCorrection (K : ℕ) (target : ℕ → ℂ) : CoordinatePolynomial ℝ :=
  ∑ k ∈ Finset.range K,
    (C ((target k).re ^ 2 + (target k).im ^ 2) -
      C (2 * (target k).re) * (markovPolynomial k).1 -
      C (2 * (target k).im) * (markovPolynomial k).2)

theorem lossPolynomial_split (K : ℕ) (target : ℕ → ℂ) :
    lossPolynomial K target = zeroLossPolynomial K + targetCorrection K target := by
  simp only [lossPolynomial, zeroLossPolynomial, targetCorrection, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_add, map_pow, map_mul, map_ofNat]
  ring

theorem targetCorrection_totalDegree (K : ℕ) (target : ℕ → ℂ) :
    (targetCorrection K target).totalDegree ≤ K + 1 := by
  apply totalDegree_finsetSum_le
  intro k hk
  have hk' : k + 2 ≤ K + 1 := by have := Finset.mem_range.mp hk; omega
  have hr : (C (2 * (target k).re) * (markovPolynomial k).1).totalDegree ≤ K + 1 := by
    exact (totalDegree_mul _ _).trans (by
      simpa only [totalDegree_C, zero_add] using
        (markovPolynomial_homogeneous (R := ℝ) k).1.totalDegree_le.trans hk')
  have hi : (C (2 * (target k).im) * (markovPolynomial k).2).totalDegree ≤ K + 1 := by
    exact (totalDegree_mul _ _).trans (by
      simpa only [totalDegree_C, zero_add] using
        (markovPolynomial_homogeneous (R := ℝ) k).2.totalDegree_le.trans hk')
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_sub _ _).trans
    (max_le (by simp only [totalDegree_C]; omega) hr)) hi

theorem targetCorrection_four_totalDegree (target : ℕ → ℂ) :
    (targetCorrection 4 target).totalDegree ≤ 5 := targetCorrection_totalDegree 4 target

end KempfNess.PolynomialInvariants
