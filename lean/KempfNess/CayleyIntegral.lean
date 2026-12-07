import KempfNess.CayleyReality
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! The source Gaussian-integer inputs give integer numerator, denominator and derivative-equation lifts. -/

namespace KempfNess.Cayley
open Matrix MvPolynomial

theorem matrix_lift_from_ringHom_range {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) S) (hM : ∀ i j, M i j ∈ f.range) :
    ∃ A : Matrix (Fin n) (Fin n) R, f.mapMatrix A = M := by
  choose A hA using fun i j => RingHom.mem_range.mp (hM i j)
  exact ⟨A, Matrix.ext hA⟩

theorem matrix_det_mem_ringHom_range {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) S) (hM : ∀ i j, M i j ∈ f.range) :
    M.det ∈ f.range := by
  obtain ⟨A,hA⟩ := matrix_lift_from_ringHom_range f M hM
  exact RingHom.mem_range.mpr ⟨A.det, by rw [RingHom.map_det, hA]⟩

theorem matrix_adjugate_mem_ringHom_range {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) S) (hM : ∀ i j, M i j ∈ f.range)
    (i j : Fin n) : M.adjugate i j ∈ f.range := by
  obtain ⟨A,hA⟩ := matrix_lift_from_ringHom_range f M hM
  refine RingHom.mem_range.mpr ⟨A.adjugate i j,?_⟩
  have he : f.mapMatrix A.adjugate = M.adjugate := by rw [RingHom.map_adjugate, hA]
  exact congrArg (fun X : Matrix (Fin n) (Fin n) S => X i j) he

theorem matrix_one_entry_mem_subring {n : ℕ} {R : Type*} [CommRing R]
    (S : Subring R) (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) R) i j ∈ S := by
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

noncomputable def gaussianPolynomialMap {ι : Type*} :
    MvPolynomial ι GaussianInt →+* MvPolynomial ι ℂ := MvPolynomial.map GaussianInt.toComplex

theorem gaussian_polynomial_C_mem {ι : Type*} (z : GaussianInt) :
    (C (z : ℂ) : MvPolynomial ι ℂ) ∈ gaussianPolynomialMap.range :=
  RingHom.mem_range.mpr ⟨C z, by simp [gaussianPolynomialMap]⟩

theorem gaussian_polynomial_X_mem {ι : Type*} (a : ι) :
    (MvPolynomial.X a : MvPolynomial ι ℂ) ∈ gaussianPolynomialMap.range :=
  RingHom.mem_range.mpr ⟨MvPolynomial.X a, by simp [gaussianPolynomialMap]⟩

theorem polynomialParameter_gaussian_mem (n : ℕ) (i j : Fin n) :
    polynomialParameter n i j ∈ gaussianPolynomialMap.range := by
  have hI : (C Complex.I : MvPolynomial (Coordinate n) ℂ) ∈ gaussianPolynomialMap.range := by
    simpa [GaussianInt.toComplex_def] using
      (gaussian_polynomial_C_mem (ι := Coordinate n) (⟨0,1⟩ : GaussianInt))
  simp only [polynomialParameter, Matrix.smul_apply, smul_eq_mul, skewEntries]
  split_ifs
  · exact gaussianPolynomialMap.range.mul_mem hI (gaussian_polynomial_X_mem _)
  · exact gaussianPolynomialMap.range.mul_mem hI
      (gaussianPolynomialMap.range.neg_mem (gaussian_polynomial_X_mem _))
  · simp

theorem polynomialDenominator_gaussian_mem (n : ℕ) :
    polynomialDenominator (polynomialParameter n) ∈ gaussianPolynomialMap.range := by
  apply matrix_det_mem_ringHom_range
  intro i j
  exact gaussianPolynomialMap.range.sub_mem
    (matrix_one_entry_mem_subring _ i j) (polynomialParameter_gaussian_mem n i j)

theorem polynomialNumeratorMatrix_gaussian_mem (n : ℕ) (i j : Fin n) :
    polynomialNumeratorMatrix (polynomialParameter n) i j ∈ gaussianPolynomialMap.range := by
  have ha : ∀ i j, (1-polynomialParameter n) i j ∈ gaussianPolynomialMap.range :=
    fun i j => gaussianPolynomialMap.range.sub_mem
      (matrix_one_entry_mem_subring _ i j) (polynomialParameter_gaussian_mem n i j)
  rw [polynomialNumeratorMatrix, Matrix.mul_apply]
  apply gaussianPolynomialMap.range.sum_mem
  intro a _
  exact gaussianPolynomialMap.range.mul_mem
    (gaussianPolynomialMap.range.add_mem (matrix_one_entry_mem_subring _ i a)
      (polynomialParameter_gaussian_mem n i a))
    (matrix_adjugate_mem_ringHom_range _ _ ha a j)

theorem scriptNumerator_gaussian_mem {n : ℕ} (l psi : Fin n → GaussianInt) :
    scriptNumerator (fun i => (l i : ℂ)) (fun i => (psi i : ℂ)) ∈ gaussianPolynomialMap.range := by
  have hc : (C (((∑ i, ‖(l i : ℂ)‖ ^ 2) : ℝ) : ℂ) : MvPolynomial (Coordinate n) ℂ) ∈
      gaussianPolynomialMap.range := by
    have he : ((∑ i, star (l i) * l i : GaussianInt) : ℂ) =
        (((∑ i, ‖(l i : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
      simp only [map_sum, map_mul, GaussianInt.toComplex_star, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    simpa only [he] using (gaussian_polynomial_C_mem (ι := Coordinate n) (∑ i, star (l i) * l i))
  have hq (i j : Fin n) :
      (C (star (l i : ℂ) * (l j : ℂ)) : MvPolynomial (Coordinate n) ℂ) ∈ gaussianPolynomialMap.range := by
    simpa only [map_mul, GaussianInt.toComplex_star, Complex.star_def] using
      (gaussian_polynomial_C_mem (ι := Coordinate n) (star (l i) * l j))
  have hb (i j : Fin n) :
      (C (Brockett.sourceLinear (fun a => (psi a : ℂ)) i j) : MvPolynomial (Coordinate n) ℂ) ∈
        gaussianPolynomialMap.range := by
    simpa only [Brockett.sourceLinear, Matrix.vecMulVec_apply, map_mul, map_ofNat,
      GaussianInt.toComplex_star, Complex.star_def] using
      (gaussian_polynomial_C_mem (ι := Coordinate n) (2 * star (psi i) * psi j))
  unfold scriptNumerator polynomialNumerator
  apply gaussianPolynomialMap.range.sub_mem
  · apply gaussianPolynomialMap.range.add_mem
    · apply gaussianPolynomialMap.range.sum_mem
      intro i _
      apply gaussianPolynomialMap.range.sum_mem
      intro j _
      exact gaussianPolynomialMap.range.mul_mem (hq i j)
        (gaussianPolynomialMap.range.pow_mem (polynomialNumeratorMatrix_gaussian_mem n i j) 2)
    · apply gaussianPolynomialMap.range.mul_mem (polynomialDenominator_gaussian_mem n)
      apply gaussianPolynomialMap.range.sum_mem
      intro i _
      apply gaussianPolynomialMap.range.sum_mem
      intro j _
      exact gaussianPolynomialMap.range.mul_mem (hb i j) (polynomialNumeratorMatrix_gaussian_mem n i j)
  · exact gaussianPolynomialMap.range.mul_mem hc
      (gaussianPolynomialMap.range.pow_mem (polynomialDenominator_gaussian_mem n) 2)

theorem gaussian_real_is_integer (z : GaussianInt) (hz : (z : ℂ).im = 0) :
    ∃ a : ℤ, (z : ℂ) = a := by
  have hh : ((z.im : ℤ) : ℝ) = 0 := (GaussianInt.to_real_im z).trans hz
  have hi : z.im = 0 := by exact_mod_cast hh
  refine ⟨z.re,?_⟩
  simp [GaussianInt.toComplex_def, hi]

theorem integral_coeff_of_gaussian_real {ι : Type*} (P : MvPolynomial ι ℂ)
    (hP : P ∈ gaussianPolynomialMap.range) (hr : ∀ m, (coeff m P).im = 0)
    (m : ι →₀ ℕ) : ∃ a : ℤ, coeff m P = a := by
  obtain ⟨Q,hQ⟩ := RingHom.mem_range.mp hP
  have he : ((coeff m Q : GaussianInt) : ℂ) = coeff m P := by
    have hh := congrArg (fun R : MvPolynomial ι ℂ => coeff m R) hQ
    simpa only [gaussianPolynomialMap, coeff_map] using hh
  obtain ⟨a,ha⟩ := gaussian_real_is_integer (coeff m Q) (by rw [he]; exact hr m)
  exact ⟨a,he.symm.trans ha⟩

theorem scriptNumerator_integral_coeff {n : ℕ} (l psi : Fin n → GaussianInt)
    (m : Coordinate n →₀ ℕ) :
    ∃ a : ℤ, coeff m (scriptNumerator (fun i => (l i : ℂ)) (fun i => (psi i : ℂ))) = a :=
  integral_coeff_of_gaussian_real _ (scriptNumerator_gaussian_mem l psi)
    (scriptNumerator_real_coeff _ _) m

theorem scriptDenominator_integral_coeff (n : ℕ) (m : Coordinate n →₀ ℕ) :
    ∃ a : ℤ, coeff m (polynomialDenominator (polynomialParameter n)) = a :=
  integral_coeff_of_gaussian_real _ (polynomialDenominator_gaussian_mem n)
    (scriptDenominator_real_coeff n) m

theorem integer_polynomial_of_integral_coeff {ι : Type*} (P : MvPolynomial ι ℂ)
    (hP : ∀ m, ∃ a : ℤ, coeff m P = a) :
    ∃ Q : MvPolynomial ι ℤ, MvPolynomial.map (Int.castRingHom ℂ) Q = P := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro z hz
  obtain ⟨m,_,hm⟩ := MvPolynomial.mem_coeffs_iff.mp hz
  obtain ⟨a,ha⟩ := hP m
  exact ⟨a,(hm.trans ha).symm⟩

theorem script_integer_polynomials {n : ℕ} (l psi : Fin n → GaussianInt) :
    ∃ N D : MvPolynomial (Coordinate n) ℤ,
      MvPolynomial.map (Int.castRingHom ℂ) N = scriptNumerator (fun i => (l i : ℂ)) (fun i => (psi i : ℂ)) ∧
      MvPolynomial.map (Int.castRingHom ℂ) D = polynomialDenominator (polynomialParameter n) := by
  obtain ⟨N,hN⟩ := integer_polynomial_of_integral_coeff _ (scriptNumerator_integral_coeff l psi)
  obtain ⟨D,hD⟩ := integer_polynomial_of_integral_coeff _ (scriptDenominator_integral_coeff n)
  exact ⟨N,D,hN,hD⟩

theorem polynomialEquation_integer_lift {ι : Type*} (N D : MvPolynomial ι ℤ) (a : ι) :
    MvPolynomial.map (Int.castRingHom ℂ) (D * pderiv a N - C 2 * N * pderiv a D) =
      polynomialEquation (MvPolynomial.map (Int.castRingHom ℂ) N)
        (MvPolynomial.map (Int.castRingHom ℂ) D) a := by
  simp only [polynomialEquation, map_sub, map_mul, map_ofNat, ← pderiv_map]

end KempfNess.Cayley

