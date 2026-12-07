import KempfNess.PolynomialInvariantMonomials

/-! Finite coefficient equations identified with the actual polynomial Lie operator. -/

namespace KempfNess.PolynomialInvariants

open MvPolynomial

theorem sum_get_eq_toFinset {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (L : List α) (hL : L.Nodup) (f : α → M) :
    (∑ i : Fin L.length, f (L.get i)) = ∑ a ∈ L.toFinset, f a := by
  calc
    _ = (L.map f).sum := Fin.sum_univ_fun_getElem L f
    _ = _ := (List.sum_toFinset f hL).symm

theorem evenPart_expansion_fin (p : CoordinatePolynomial ℝ) :
    evenPart p = ∑ j : Fin evenExponents.length,
      monomial (evenExponents.get j) (coeff (evenExponents.get j) p) := by
  exact (evenPart_expansion p).trans
    (sum_get_eq_toFinset evenExponents evenExponents_nodup _).symm

theorem oddPart_expansion_fin (p : CoordinatePolynomial ℝ) :
    oddPart p = ∑ j : Fin oddExponents.length,
      monomial (oddExponents.get j) (coeff (oddExponents.get j) p) := by
  exact (oddPart_expansion p).trans
    (sum_get_eq_toFinset oddExponents oddExponents_nodup _).symm

theorem liePolynomial_sum_left {σ ι : Type*} [Fintype σ]
    (s : Finset ι) (p : ι → MvPolynomial σ ℝ) (loss : MvPolynomial σ ℝ) :
    liePolynomial (∑ k ∈ s, p k) loss = ∑ k ∈ s, liePolynomial (p k) loss := by
  simp only [liePolynomial, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem liePolynomial_monomial_smul (s : Fin 16 →₀ ℕ) (a : ℝ)
    (loss : CoordinatePolynomial ℝ) :
    liePolynomial (monomial s a) loss = a • liePolynomial (monomial s 1) loss := by
  have he : monomial s a = a • (monomial s 1 : CoordinatePolynomial ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [he, liePolynomial_smul]

/-- The actual coefficient row, before substituting any discovered numerical certificate. -/
noncomputable def coefficientRow (K : ℕ) (L : List (Fin 16 →₀ ℕ))
    (t : Fin 16 →₀ ℕ) (c : Fin L.length → ℝ) : ℝ :=
  ∑ j, c j * coeff t (liePolynomial (monomial (L.get j) 1) (zeroLossPolynomial K))

theorem coefficientRow_eq (K : ℕ) (L : List (Fin 16 →₀ ℕ))
    (t : Fin 16 →₀ ℕ) (c : Fin L.length → ℝ) :
    coeff t (liePolynomial (∑ j, monomial (L.get j) (c j)) (zeroLossPolynomial K)) =
      coefficientRow K L t c := by
  rw [liePolynomial_sum_left, coeff_sum]
  unfold coefficientRow
  apply Finset.sum_congr rfl
  intro j _
  rw [liePolynomial_monomial_smul, coeff_smul, smul_eq_mul]

theorem even_coefficientRow_eq (K : ℕ) (p : CoordinatePolynomial ℝ) (t : Fin 16 →₀ ℕ) :
    coeff t (liePolynomial (evenPart p) (zeroLossPolynomial K)) =
      coefficientRow K evenExponents t (fun j => coeff (evenExponents.get j) p) := by
  rw [evenPart_expansion_fin, coefficientRow_eq]

theorem odd_coefficientRow_eq (K : ℕ) (p : CoordinatePolynomial ℝ) (t : Fin 16 →₀ ℕ) :
    coeff t (liePolynomial (oddPart p) (zeroLossPolynomial K)) =
      coefficientRow K oddExponents t (fun j => coeff (oddExponents.get j) p) := by
  rw [oddPart_expansion_fin, coefficientRow_eq]

theorem invariant_even_coefficientRow_zero (p : CoordinatePolynomial ℝ)
    (hp : p.totalDegree ≤ 4) (target : ℕ → ℂ)
    (hfirst : IsPolynomialFirstIntegral 4 target p)
    (t : Fin 16 →₀ ℕ) (ht : t.degree % 2 = 0) (hhigh : 7 < t.degree) :
    coefficientRow 4 evenExponents t (fun j => coeff (evenExponents.get j) p) = 0 := by
  rw [← even_coefficientRow_eq]
  exact invariant_evenPart_high_coeff_zero p hp target hfirst t ht hhigh

theorem invariant_odd_coefficientRow_zero (p : CoordinatePolynomial ℝ)
    (target : ℕ → ℂ) (hfirst : IsPolynomialFirstIntegral 4 target (oddPart p))
    (t : Fin 16 →₀ ℕ) (hhigh : 6 < t.degree) :
    coefficientRow 4 oddExponents t (fun j => coeff (oddExponents.get j) p) = 0 := by
  rw [← odd_coefficientRow_eq]
  exact invariant_oddPart_high_coeff_zero p target hfirst t hhigh

end KempfNess.PolynomialInvariants
