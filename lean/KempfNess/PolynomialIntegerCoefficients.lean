import KempfNess.PolynomialLossDegree
import KempfNess.PolynomialLieDerivative

/-! Ring-map compatibility transfers exact integer Lie coefficients to real coefficients. -/

namespace KempfNess.PolynomialInvariants

open MvPolynomial

noncomputable def mapPolynomialPair {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : CoordinatePolynomial R × CoordinatePolynomial R) :
    CoordinatePolynomial S × CoordinatePolynomial S := (map f p.1, map f p.2)

theorem mapPolynomialPair_add {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p q : CoordinatePolynomial R × CoordinatePolynomial R) :
    mapPolynomialPair f (p + q) = mapPolynomialPair f p + mapPolynomialPair f q := by
  ext <;> simp [mapPolynomialPair]

theorem mapPolynomialPair_mul {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p q : CoordinatePolynomial R × CoordinatePolynomial R) :
    mapPolynomialPair f (complexPolynomialMul p q) =
      complexPolynomialMul (mapPolynomialPair f p) (mapPolynomialPair f q) := by
  ext <;> simp [mapPolynomialPair, complexPolynomialMul]

theorem statePolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i j : Fin 2) :
    mapPolynomialPair f (statePolynomial i j) = statePolynomial i j := by
  fin_cases i <;> fin_cases j <;> simp [mapPolynomialPair, statePolynomial]

theorem inputPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 2) :
    mapPolynomialPair f (inputPolynomial i) = inputPolynomial i := by
  fin_cases i <;> simp [mapPolynomialPair, inputPolynomial]

theorem outputPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 2) :
    mapPolynomialPair f (outputPolynomial i) = outputPolynomial i := by
  fin_cases i <;> simp [mapPolynomialPair, outputPolynomial]

theorem columnPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : ℕ) (i : Fin 2) :
    mapPolynomialPair f (columnPolynomial k i) = columnPolynomial k i := by
  induction k generalizing i with
  | zero => exact inputPolynomial_map f i
  | succ k hk =>
      simp only [columnPolynomial, mapPolynomialPair_add, mapPolynomialPair_mul,
        statePolynomial_map, hk]

theorem markovPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : ℕ) :
    mapPolynomialPair f (markovPolynomial k) = markovPolynomial k := by
  simp only [markovPolynomial, mapPolynomialPair_add, mapPolynomialPair_mul,
    outputPolynomial_map, columnPolynomial_map]

theorem zeroLossPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (K : ℕ) :
    map f (zeroLossPolynomial K) = zeroLossPolynomial K := by
  simp only [zeroLossPolynomial, map_sum, map_add, map_pow]
  apply Finset.sum_congr rfl
  intro k _
  have hr := congrArg Prod.fst (markovPolynomial_map f k)
  have hi := congrArg Prod.snd (markovPolynomial_map f k)
  change map f (markovPolynomial k).1 = (markovPolynomial k).1 at hr
  change map f (markovPolynomial k).2 = (markovPolynomial k).2 at hi
  rw [hr, hi]

theorem liePolynomial_map {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ]
    (f : R →+* S) (p loss : MvPolynomial σ R) :
    map f (liePolynomial p loss) = liePolynomial (map f p) (map f loss) := by
  simp only [liePolynomial, map_sum, map_mul, pderiv_map]

theorem monomial_lie_coefficient_intCast (K : ℕ) (s t : Fin 16 →₀ ℕ) :
    coeff t (liePolynomial (monomial s (1 : ℝ)) (zeroLossPolynomial K)) =
      (coeff t (liePolynomial (monomial s (1 : ℤ)) (zeroLossPolynomial K)) : ℤ) := by
  have he : map (Int.castRingHom ℝ)
      (liePolynomial (monomial s (1 : ℤ)) (zeroLossPolynomial K)) =
      liePolynomial (monomial s (1 : ℝ)) (zeroLossPolynomial K) := by
    rw [liePolynomial_map, zeroLossPolynomial_map]
    simp
  rw [← he, coeff_map]
  rfl

end KempfNess.PolynomialInvariants
