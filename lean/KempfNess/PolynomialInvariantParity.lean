import KempfNess.PolynomialFirstIntegral
import KempfNess.PolynomialLieDegree

/-! The degree-four even/odd reduction with the necessary order of conservation arguments. -/

namespace KempfNess.PolynomialInvariants

open MvPolynomial

noncomputable def evenPart (p : CoordinatePolynomial ℝ) : CoordinatePolynomial ℝ :=
  homogeneousComponent 2 p + homogeneousComponent 4 p

noncomputable def oddPart (p : CoordinatePolynomial ℝ) : CoordinatePolynomial ℝ :=
  homogeneousComponent 1 p + homogeneousComponent 3 p

theorem degree_four_decomposition (p : CoordinatePolynomial ℝ) (hp : p.totalDegree ≤ 4) :
    p = C (coeff 0 p) + evenPart p + oddPart p := by
  have hsub : Finset.range (p.totalDegree + 1) ⊆ Finset.range 5 :=
    Finset.range_mono (by omega)
  have hs : (∑ i ∈ Finset.range 5, homogeneousComponent i p) = p := by
    calc
      _ = ∑ i ∈ Finset.range (p.totalDegree + 1), homogeneousComponent i p :=
        (Finset.sum_subset (f := fun i => homogeneousComponent i p) hsub (by
          intro i _ hi
          apply homogeneousComponent_eq_zero
          have hn : ¬ i < p.totalDegree + 1 := by simpa only [Finset.mem_range] using hi
          omega)).symm
      _ = p := sum_homogeneousComponent p
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  calc
    p = homogeneousComponent 0 p + homogeneousComponent 1 p +
        homogeneousComponent 2 p + homogeneousComponent 3 p + homogeneousComponent 4 p := hs.symm
    _ = C (coeff 0 p) + evenPart p + oddPart p := by
      rw [homogeneousComponent_zero]
      unfold evenPart oddPart
      ring

theorem evenPart_totalDegree_le (p : CoordinatePolynomial ℝ) :
    (evenPart p).totalDegree ≤ 4 := by
  exact (totalDegree_add _ _).trans (max_le
    ((homogeneousComponent_isHomogeneous 2 p).totalDegree_le.trans (by norm_num))
    (homogeneousComponent_isHomogeneous 4 p).totalDegree_le)

theorem oddPart_totalDegree_le (p : CoordinatePolynomial ℝ) :
    (oddPart p).totalDegree ≤ 3 := by
  exact (totalDegree_add _ _).trans (max_le
    ((homogeneousComponent_isHomogeneous 1 p).totalDegree_le.trans (by norm_num))
    (homogeneousComponent_isHomogeneous 3 p).totalDegree_le)

theorem evenPart_coeff (p : CoordinatePolynomial ℝ) (t : Fin 16 →₀ ℕ) :
    coeff t (evenPart p) = if t.degree = 2 ∨ t.degree = 4 then coeff t p else 0 := by
  simp only [evenPart, coeff_add, coeff_homogeneousComponent]
  split_ifs <;> simp_all

theorem oddPart_coeff (p : CoordinatePolynomial ℝ) (t : Fin 16 →₀ ℕ) :
    coeff t (oddPart p) = if t.degree = 1 ∨ t.degree = 3 then coeff t p else 0 := by
  simp only [oddPart, coeff_add, coeff_homogeneousComponent]
  split_ifs <;> simp_all

theorem liePolynomial_sum_right {σ ι : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (s : Finset ι) (loss : ι → MvPolynomial σ ℝ) :
    liePolynomial p (∑ k ∈ s, loss k) = ∑ k ∈ s, liePolynomial p (loss k) := by
  simp only [liePolynomial, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem liePolynomial_homogeneous {σ : Type*} [Fintype σ]
    (p loss : MvPolynomial σ ℝ) (d e : ℕ)
    (hp : p.IsHomogeneous d) (hl : loss.IsHomogeneous e) :
    (liePolynomial p loss).IsHomogeneous ((d - 1) + (e - 1)) := by
  exact IsHomogeneous.sum Finset.univ _ _ (fun i _ => hp.pderiv.mul hl.pderiv)

theorem zeroLoss_lie_odd_even_coeff (p : CoordinatePolynomial ℝ) (d K : ℕ)
    (hp : p.IsHomogeneous d) (hd : d % 2 = 1)
    (t : Fin 16 →₀ ℕ) (ht : t.degree % 2 = 0) :
    coeff t (liePolynomial p (zeroLossPolynomial K)) = 0 := by
  rw [zeroLossPolynomial, liePolynomial_sum_right, coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  have hm := markovPolynomial_homogeneous (R := ℝ) k
  have hl := (hm.1.pow 2).add (hm.2.pow 2)
  apply (liePolynomial_homogeneous _ _ d ((k + 2) * 2) hp hl).coeff_eq_zero
  omega

theorem zeroLoss_oddPart_even_coeff (p : CoordinatePolynomial ℝ) (K : ℕ)
    (t : Fin 16 →₀ ℕ) (ht : t.degree % 2 = 0) :
    coeff t (liePolynomial (oddPart p) (zeroLossPolynomial K)) = 0 := by
  rw [oddPart, liePolynomial_add, coeff_add]
  rw [zeroLoss_lie_odd_even_coeff _ 1 K (homogeneousComponent_isHomogeneous 1 p) (by decide) t ht,
    zeroLoss_lie_odd_even_coeff _ 3 K (homogeneousComponent_isHomogeneous 3 p) (by decide) t ht,
    add_zero]

theorem invariant_evenPart_high_coeff_zero (p : CoordinatePolynomial ℝ)
    (hp : p.totalDegree ≤ 4) (target : ℕ → ℂ)
    (hfirst : IsPolynomialFirstIntegral 4 target p)
    (t : Fin 16 →₀ ℕ) (ht : t.degree % 2 = 0) (hhigh : 7 < t.degree) :
    coeff t (liePolynomial (evenPart p) (zeroLossPolynomial 4)) = 0 := by
  have hzero := congrArg (coeff t) ((firstIntegral_iff_lie_zero 4 target p).mp hfirst)
  rw [coeff_zero, high_coefficient_target_independent p 4 hp (by decide) target t hhigh] at hzero
  have he := congrArg (fun q => coeff t (liePolynomial q (zeroLossPolynomial 4)))
    (degree_four_decomposition p hp)
  simp only [liePolynomial_add, liePolynomial_C, coeff_add, zero_add] at he
  rw [zeroLoss_oddPart_even_coeff p 4 t ht, add_zero] at he
  exact he.symm.trans hzero

theorem firstIntegral_add (K : ℕ) (target : ℕ → ℂ) (p q : CoordinatePolynomial ℝ)
    (hp : IsPolynomialFirstIntegral K target p) (hq : IsPolynomialFirstIntegral K target q) :
    IsPolynomialFirstIntegral K target (p + q) := by
  rw [firstIntegral_iff_lie_zero] at hp hq ⊢
  rw [liePolynomial_add, hp, hq, add_zero]

theorem firstIntegral_sub (K : ℕ) (target : ℕ → ℂ) (p q : CoordinatePolynomial ℝ)
    (hp : IsPolynomialFirstIntegral K target p) (hq : IsPolynomialFirstIntegral K target q) :
    IsPolynomialFirstIntegral K target (p - q) := by
  rw [firstIntegral_iff_lie_zero] at hp hq ⊢
  rw [liePolynomial_sub, hp, hq, sub_self]

theorem firstIntegral_C (K : ℕ) (target : ℕ → ℂ) (a : ℝ) :
    IsPolynomialFirstIntegral K target (C a) := by
  rw [firstIntegral_iff_lie_zero, liePolynomial_C]

theorem firstIntegral_oddPart_of_evenPart (p : CoordinatePolynomial ℝ)
    (hp : p.totalDegree ≤ 4) (target : ℕ → ℂ)
    (hfirst : IsPolynomialFirstIntegral 4 target p)
    (heven : IsPolynomialFirstIntegral 4 target (evenPart p)) :
    IsPolynomialFirstIntegral 4 target (oddPart p) := by
  have h := firstIntegral_sub 4 target p (C (coeff 0 p) + evenPart p) hfirst
    (firstIntegral_add 4 target _ _ (firstIntegral_C 4 target _) heven)
  have he : p - (C (coeff 0 p) + evenPart p) = oddPart p := by
    exact sub_eq_iff_eq_add.mpr ((degree_four_decomposition p hp).trans (add_comm _ _))
  rwa [he] at h

theorem invariant_oddPart_high_coeff_zero (p : CoordinatePolynomial ℝ)
    (target : ℕ → ℂ) (hfirst : IsPolynomialFirstIntegral 4 target (oddPart p))
    (t : Fin 16 →₀ ℕ) (hhigh : 6 < t.degree) :
    coeff t (liePolynomial (oddPart p) (zeroLossPolynomial 4)) = 0 := by
  have hzero := congrArg (coeff t) ((firstIntegral_iff_lie_zero 4 target (oddPart p)).mp hfirst)
  rw [coeff_zero, high_coefficient_target_independent (oddPart p) 3
    (oddPart_totalDegree_le p) (by decide) target t hhigh] at hzero
  exact hzero

end KempfNess.PolynomialInvariants
