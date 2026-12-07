import KempfNess.CayleyAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The rational energy numerator, native polynomial derivatives and the auxiliary denominator equation. -/

namespace KempfNess.Cayley
open Matrix MvPolynomial
open scoped Matrix.Norms.Operator

noncomputable def denominator {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (1-X).det

noncomputable def numeratorMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := (1+X) * (1-X).adjugate

noncomputable def numerator {n : ℕ} (u v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (∑ i, ∑ j, u i * v j * numeratorMatrix X i j ^ 2) +
    denominator X * (∑ i, ∑ j, b i j * numeratorMatrix X i j) -
    c * denominator X ^ 2

theorem forward_eq_inverse_den_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    forward X = (denominator X)⁻¹ • numeratorMatrix X := by
  rw [forward, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
  rfl

theorem numeratorMatrix_eq_den_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hden : denominator X ≠ 0) : numeratorMatrix X = denominator X • forward X := by
  rw [forward_eq_inverse_den_smul, smul_smul, mul_inv_cancel₀ hden, one_smul]

theorem numerator_eq_den_sq_energy {n : ℕ} (u v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hden : denominator X ≠ 0) :
    numerator u v b c X = denominator X ^ 2 * (Brockett.value u v b (forward X)-c) := by
  have hp := numeratorMatrix_eq_den_smul X hden
  have hq : (∑ i, ∑ j, u i * v j * numeratorMatrix X i j ^ 2) =
      denominator X ^ 2 * (∑ i, ∑ j, u i * v j * forward X i j ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hl : denominator X * (∑ i, ∑ j, b i j * numeratorMatrix X i j) =
      denominator X ^ 2 * (∑ i, ∑ j, b i j * forward X i j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [numerator, hq, hl, Brockett.value, Brockett.quadratic_trace, Brockett.linear_trace]
  ring

theorem rational_energy {n : ℕ} (u v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hden : denominator X ≠ 0) :
    numerator u v b c X / denominator X ^ 2 = Brockett.value u v b (forward X)-c := by
  apply (div_eq_iff (pow_ne_zero 2 hden)).mpr
  rw [numerator_eq_den_sq_energy u v b c X hden, mul_comm]

noncomputable def polynomialDenominator {n : ℕ} {ι : Type*}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) : MvPolynomial ι ℂ := (1-M).det

noncomputable def polynomialNumeratorMatrix {n : ℕ} {ι : Type*}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) :
    Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ) := (1+M) * (1-M).adjugate

noncomputable def polynomialNumerator {n : ℕ} {ι : Type*} (u v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) : MvPolynomial ι ℂ :=
  (∑ i, ∑ j, C (u i * v j) * polynomialNumeratorMatrix M i j ^ 2) +
    polynomialDenominator M * (∑ i, ∑ j, C (b i j) * polynomialNumeratorMatrix M i j) -
    C c * polynomialDenominator M ^ 2

theorem polynomialDenominator_eval {n : ℕ} {ι : Type*}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (k : ι → ℂ) :
    eval k (polynomialDenominator M) = denominator ((eval k).mapMatrix M) := by
  rw [polynomialDenominator, denominator, RingHom.map_det, map_sub, map_one]

theorem polynomialNumeratorMatrix_eval {n : ℕ} {ι : Type*}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (k : ι → ℂ) :
    (eval k).mapMatrix (polynomialNumeratorMatrix M) = numeratorMatrix ((eval k).mapMatrix M) := by
  rw [polynomialNumeratorMatrix, numeratorMatrix, map_mul, map_add, map_one,
    RingHom.map_adjugate, map_sub, map_one]

theorem polynomialNumerator_eval {n : ℕ} {ι : Type*} (u v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (k : ι → ℂ) :
    eval k (polynomialNumerator u v b c M) = numerator u v b c ((eval k).mapMatrix M) := by
  have hp (i j : Fin n) : eval k (polynomialNumeratorMatrix M i j) =
      numeratorMatrix ((eval k).mapMatrix M) i j :=
    congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) (polynomialNumeratorMatrix_eval M k)
  simp only [polynomialNumerator, numerator, map_sub, map_add, map_mul, map_sum,
    map_pow, eval_C, hp, polynomialDenominator_eval]

theorem polynomial_rational_energy {n : ℕ} {ι : Type*} (u v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (k : ι → ℂ)
    (hden : eval k (polynomialDenominator M) ≠ 0) :
    eval k (polynomialNumerator u v b c M) / eval k (polynomialDenominator M) ^ 2 =
      Brockett.value u v b (forward ((eval k).mapMatrix M))-c := by
  rw [polynomialDenominator_eval] at hden
  rw [polynomialNumerator_eval, polynomialDenominator_eval]
  exact rational_energy u v b c _ hden

theorem polynomial_update_hasDerivAt {ι : Type*} [DecidableEq ι] (P : MvPolynomial ι ℂ)
    (k : ι → ℂ) (a : ι) :
    HasDerivAt (fun z : ℂ => eval (Function.update k a z) P)
      (eval k (pderiv a P)) (k a) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (k a) c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    by_cases h : j = a
    · subst j
      simpa [pderiv_mul, mul_comm, add_comm] using hp.mul (hasDerivAt_id (k a))
    · simpa [pderiv_mul, h, mul_comm] using hp.mul_const (k j)

noncomputable def polynomialEquation {ι : Type*} (N D : MvPolynomial ι ℂ) (a : ι) :
    MvPolynomial ι ℂ := D * pderiv a N - C 2 * N * pderiv a D

theorem rational_update_hasDerivAt {ι : Type*} [DecidableEq ι] (N D : MvPolynomial ι ℂ)
    (k : ι → ℂ) (a : ι) (hden : eval k D ≠ 0) :
    HasDerivAt (fun z : ℂ => eval (Function.update k a z) N /
      eval (Function.update k a z) D ^ 2)
      (eval k (polynomialEquation N D a) / eval k D ^ 3) (k a) := by
  classical
  have hn := polynomial_update_hasDerivAt N k a
  have hd := polynomial_update_hasDerivAt D k a
  have hv := hn.div (hd.fun_pow 2) (by simpa using pow_ne_zero 2 hden)
  convert hv using 1
  simp only [polynomialEquation, map_sub, map_mul, eval_C, Function.update_eq_self,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hden]
  ring

theorem rational_update_zero_iff {ι : Type*} [DecidableEq ι] (N D : MvPolynomial ι ℂ)
    (k : ι → ℂ) (a : ι) (hden : eval k D ≠ 0) :
    HasDerivAt (fun z : ℂ => eval (Function.update k a z) N /
      eval (Function.update k a z) D ^ 2) 0 (k a) ↔
        eval k (polynomialEquation N D a) = 0 := by
  have hv := rational_update_hasDerivAt N D k a hden
  constructor
  · intro hz
    exact (div_eq_zero_iff).mp (hv.unique hz) |>.resolve_right (pow_ne_zero 3 hden)
  · intro hz
    simpa only [hz, zero_div] using hv

theorem auxiliary_denominator_unique {d t : ℂ} (h : t*d-1 = 0) : d ≠ 0 ∧ t = d⁻¹ := by
  have hm : t*d = 1 := sub_eq_zero.mp h
  have hd : d ≠ 0 := by intro hz; simp [hz] at hm
  refine ⟨hd,?_⟩
  rw [← one_div]
  exact (eq_div_iff hd).mpr hm

theorem saturated_equations_iff_native_partials {ι : Type*} [DecidableEq ι]
    (N D : MvPolynomial ι ℂ)
    (k : ι → ℂ) :
    (∃ t : ℂ, t * eval k D - 1 = 0 ∧ ∀ a, eval k (polynomialEquation N D a) = 0) ↔
      eval k D ≠ 0 ∧ ∀ a,
        HasDerivAt (fun z : ℂ => eval (Function.update k a z) N /
          eval (Function.update k a z) D ^ 2) 0 (k a) := by
  constructor
  · rintro ⟨t,ht,he⟩
    have hd := (auxiliary_denominator_unique ht).1
    exact ⟨hd,fun a => (rational_update_zero_iff N D k a hd).mpr (he a)⟩
  · rintro ⟨hd,hp⟩
    exact ⟨(eval k D)⁻¹,by simp [hd],fun a => (rational_update_zero_iff N D k a hd).mp (hp a)⟩

end KempfNess.Cayley

