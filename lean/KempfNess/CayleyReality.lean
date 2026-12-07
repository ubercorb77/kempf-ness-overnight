import KempfNess.CayleyCoordinates

/-! True conjugate data give real coefficients; real-part extraction preserves the polynomial and derivatives. -/

namespace KempfNess.Cayley
open Matrix MvPolynomial
open scoped Matrix.Norms.Operator

noncomputable def coefficientConjugate {ι : Type*} : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

theorem coefficientConjugate_C {ι : Type*} (z : ℂ) :
    coefficientConjugate (C z : MvPolynomial ι ℂ) = C (star z) := by
  simp [coefficientConjugate]

theorem complement_adjugate_commute {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) :
    (1-X) * (1+X).adjugate = (1+X).adjugate * (1-X) := by
  have he : 1-X = (2 : R) • (1 : Matrix (Fin n) (Fin n) R) - (1+X) := by
    rw [two_smul]
    abel
  rw [he]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_adjugate, Matrix.adjugate_mul]

theorem polynomialParameter_transpose (n : ℕ) :
    (polynomialParameter n)ᵀ = -polynomialParameter n := by
  rw [polynomialParameter, Matrix.transpose_smul, skewEntries_transpose, smul_neg]

theorem polynomialParameter_conjugate (n : ℕ) :
    coefficientConjugate.mapMatrix (polynomialParameter n) = -polynomialParameter n := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polynomialParameter,
    Matrix.smul_apply, smul_eq_mul, map_mul, coefficientConjugate_C,
    Matrix.neg_apply, skewEntries]
  split_ifs <;> simp [coefficientConjugate]

theorem polynomialDenominator_conjugate (n : ℕ) :
    coefficientConjugate (polynomialDenominator (polynomialParameter n)) =
      polynomialDenominator (polynomialParameter n) := by
  rw [polynomialDenominator, RingHom.map_det, map_sub, map_one,
    polynomialParameter_conjugate, sub_neg_eq_add]
  have he : (1-polynomialParameter n)ᵀ = 1+polynomialParameter n := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, polynomialParameter_transpose, sub_neg_eq_add]
  rw [← he, Matrix.det_transpose]

theorem polynomialNumeratorMatrix_conjugate (n : ℕ) :
    coefficientConjugate.mapMatrix (polynomialNumeratorMatrix (polynomialParameter n)) =
      (polynomialNumeratorMatrix (polynomialParameter n))ᵀ := by
  rw [polynomialNumeratorMatrix, map_mul, map_add, map_one,
    RingHom.map_adjugate, map_sub, map_one, polynomialParameter_conjugate,
    sub_neg_eq_add, ← sub_eq_add_neg]
  rw [Matrix.transpose_mul, Matrix.adjugate_transpose, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_one, polynomialParameter_transpose, sub_neg_eq_add,
    ← sub_eq_add_neg]
  exact complement_adjugate_commute _

theorem polynomialNumerator_conjugate {n : ℕ} (l : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (hb : ∀ i j, star (b i j) = b j i)
    (c : ℂ) (hc : star c = c) :
    coefficientConjugate (polynomialNumerator (star l) l b c (polynomialParameter n)) =
      polynomialNumerator (star l) l b c (polynomialParameter n) := by
  let P := polynomialNumeratorMatrix (polynomialParameter n)
  have hp (i j : Fin n) : coefficientConjugate (P i j) = P j i :=
    congrArg (fun A : Matrix (Fin n) (Fin n) (MvPolynomial (Coordinate n) ℂ) => A i j)
      (polynomialNumeratorMatrix_conjugate n)
  have hq : (∑ i, ∑ j, C (l i) * C (star (l j)) * P j i ^ 2) =
      ∑ i, ∑ j, C (star (l i)) * C (l j) * P i j ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (C (l j)) (C (star (l i)))]
  have hl : (∑ i, ∑ j, C (b j i) * P j i) = ∑ i, ∑ j, C (b i j) * P i j :=
    Finset.sum_comm
  simp only [polynomialNumerator, map_sub, map_add, map_mul, map_sum, map_pow,
    coefficientConjugate_C, Pi.star_apply, star_star, hb, hc,
    polynomialDenominator_conjugate]
  change (∑ i, ∑ j, C (l i) * C (star (l j)) * coefficientConjugate (P i j) ^ 2) +
      polynomialDenominator (polynomialParameter n) *
        (∑ i, ∑ j, C (b j i) * coefficientConjugate (P i j)) -
      C c * polynomialDenominator (polynomialParameter n) ^ 2 = _
  simp only [hp]
  rw [hq,hl]

theorem real_coeff_of_conjugate_fixed {ι : Type*} (P : MvPolynomial ι ℂ)
    (hP : coefficientConjugate P = P) (m : ι →₀ ℕ) : (coeff m P).im = 0 := by
  have hc := congrArg (fun Q : MvPolynomial ι ℂ => coeff m Q) hP
  simp only [coefficientConjugate, coeff_map, starRingEnd_apply] at hc
  have hi := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

noncomputable def scriptNumerator {n : ℕ} (l psi : Fin n → ℂ) :
    MvPolynomial (Coordinate n) ℂ :=
  polynomialNumerator (star l) l (Brockett.sourceLinear psi)
    (((∑ i, ‖l i‖ ^ 2) : ℝ) : ℂ) (polynomialParameter n)

theorem scriptNumerator_conjugate {n : ℕ} (l psi : Fin n → ℂ) :
    coefficientConjugate (scriptNumerator l psi) = scriptNumerator l psi := by
  apply polynomialNumerator_conjugate
  · intro i j
    simp only [Brockett.sourceLinear, Matrix.vecMulVec_apply, star_mul', star_ofNat, star_star]
    ring
  · simp

theorem scriptNumerator_real_coeff {n : ℕ} (l psi : Fin n → ℂ)
    (m : Coordinate n →₀ ℕ) : (coeff m (scriptNumerator l psi)).im = 0 :=
  real_coeff_of_conjugate_fixed _ (scriptNumerator_conjugate l psi) m

theorem scriptDenominator_real_coeff (n : ℕ) (m : Coordinate n →₀ ℕ) :
    (coeff m (polynomialDenominator (polynomialParameter n))).im = 0 :=
  real_coeff_of_conjugate_fixed _ (polynomialDenominator_conjugate n) m

noncomputable def coefficientRealPart {ι : Type*} (P : MvPolynomial ι ℂ) :
    MvPolynomial ι ℝ := Finsupp.mapRange Complex.re (by simp) P

theorem coefficientRealPart_reconstruct {ι : Type*} (P : MvPolynomial ι ℂ)
    (hP : ∀ m, (coeff m P).im = 0) :
    MvPolynomial.map Complex.ofRealHom (coefficientRealPart P) = P := by
  ext m
  simp only [coeff_map, coefficientRealPart, coeff_mapRange]
  apply Complex.ext
  · simp
  · simpa using (hP m).symm

theorem scriptNumerator_realPart_reconstruct {n : ℕ} (l psi : Fin n → ℂ) :
    MvPolynomial.map Complex.ofRealHom (coefficientRealPart (scriptNumerator l psi)) =
      scriptNumerator l psi :=
  coefficientRealPart_reconstruct _ (scriptNumerator_real_coeff l psi)

theorem scriptDenominator_realPart_reconstruct (n : ℕ) :
    MvPolynomial.map Complex.ofRealHom
      (coefficientRealPart (polynomialDenominator (polynomialParameter n))) =
        polynomialDenominator (polynomialParameter n) :=
  coefficientRealPart_reconstruct _ (scriptDenominator_real_coeff n)

theorem coefficientRealPart_pderiv_reconstruct {ι : Type*} (P : MvPolynomial ι ℂ)
    (hP : ∀ m, (coeff m P).im = 0) (a : ι) :
    MvPolynomial.map Complex.ofRealHom (pderiv a (coefficientRealPart P)) = pderiv a P := by
  rw [← pderiv_map, coefficientRealPart_reconstruct P hP]

theorem script_saturated_equations_iff_critical {n : ℕ} (l psi : Fin n → ℂ)
    (k : Coordinate n → ℂ) :
    (∃ t : ℂ, t * eval k (polynomialDenominator (polynomialParameter n)) - 1 = 0 ∧
      ∀ a, eval k (polynomialEquation (scriptNumerator l psi)
        (polynomialDenominator (polynomialParameter n)) a) = 0) ↔
    IsUnit (1-parameterMatrix k).det ∧
      Brockett.IsCritical (star l) l (Brockett.sourceLinear psi) (forward (parameterMatrix k)) :=
  source_saturated_equations_iff_critical (star l) l (Brockett.sourceLinear psi)
    (((∑ i, ‖l i‖ ^ 2) : ℝ) : ℂ) k

end KempfNess.Cayley

