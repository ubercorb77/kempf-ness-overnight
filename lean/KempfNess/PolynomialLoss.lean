import KempfNess.PolynomialInvariantCoordinates
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Polynomial encoding of the actual order-two SISO finite Markov-fit loss. -/

namespace KempfNess.PolynomialInvariants

open Matrix Realization MvPolynomial

abbrev CoordinatePolynomial (R : Type*) [CommRing R] := MvPolynomial (Fin 16) R

noncomputable def complexPolynomialMul {R : Type*} [CommRing R]
    (a b : CoordinatePolynomial R × CoordinatePolynomial R) :
    CoordinatePolynomial R × CoordinatePolynomial R :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

noncomputable def statePolynomial {R : Type*} [CommRing R] :
    Matrix (Fin 2) (Fin 2) (CoordinatePolynomial R × CoordinatePolynomial R) :=
  !![(X 0, X 1), (X 2, X 3); (X 4, X 5), (X 6, X 7)]

noncomputable def inputPolynomial {R : Type*} [CommRing R] :
    Fin 2 → CoordinatePolynomial R × CoordinatePolynomial R :=
  ![(X 8, X 9), (X 10, X 11)]

noncomputable def outputPolynomial {R : Type*} [CommRing R] :
    Fin 2 → CoordinatePolynomial R × CoordinatePolynomial R :=
  ![(X 12, X 13), (X 14, X 15)]

noncomputable def columnPolynomial {R : Type*} [CommRing R] :
    ℕ → Fin 2 → CoordinatePolynomial R × CoordinatePolynomial R
  | 0 => inputPolynomial
  | k + 1 => fun i =>
      complexPolynomialMul (statePolynomial i 0) (columnPolynomial k 0) +
      complexPolynomialMul (statePolynomial i 1) (columnPolynomial k 1)

noncomputable def markovPolynomial {R : Type*} [CommRing R] (k : ℕ) :
    CoordinatePolynomial R × CoordinatePolynomial R :=
  complexPolynomialMul (outputPolynomial 0) (columnPolynomial k 0) +
  complexPolynomialMul (outputPolynomial 1) (columnPolynomial k 1)

noncomputable def complexPolynomialEval (x : Fin 16 → ℝ)
    (a : CoordinatePolynomial ℝ × CoordinatePolynomial ℝ) : ℂ :=
  ⟨eval x a.1, eval x a.2⟩

theorem complexPolynomialEval_add (x : Fin 16 → ℝ)
    (a b : CoordinatePolynomial ℝ × CoordinatePolynomial ℝ) :
    complexPolynomialEval x (a + b) =
      complexPolynomialEval x a + complexPolynomialEval x b := by
  apply Complex.ext <;> simp [complexPolynomialEval]

theorem complexPolynomialEval_mul (x : Fin 16 → ℝ)
    (a b : CoordinatePolynomial ℝ × CoordinatePolynomial ℝ) :
    complexPolynomialEval x (complexPolynomialMul a b) =
      complexPolynomialEval x a * complexPolynomialEval x b := by
  apply Complex.ext <;> simp [complexPolynomialEval, complexPolynomialMul,
    Complex.mul_re, Complex.mul_im]

theorem eval_statePolynomial (x : Fin 16 → ℝ) (i j : Fin 2) :
    complexPolynomialEval x (statePolynomial i j) = (decode x).A i j := by
  fin_cases i <;> fin_cases j <;> simp [complexPolynomialEval, statePolynomial, decode]

theorem eval_inputPolynomial (x : Fin 16 → ℝ) (i : Fin 2) :
    complexPolynomialEval x (inputPolynomial i) = (decode x).B i 0 := by
  fin_cases i <;> simp [complexPolynomialEval, inputPolynomial, decode]

theorem eval_outputPolynomial (x : Fin 16 → ℝ) (i : Fin 2) :
    complexPolynomialEval x (outputPolynomial i) = (decode x).C 0 i := by
  fin_cases i <;> simp [complexPolynomialEval, outputPolynomial, decode]

theorem eval_columnPolynomial (x : Fin 16 → ℝ) (k : ℕ) (i : Fin 2) :
    complexPolynomialEval x (columnPolynomial k i) = (decode x).forwardState k i 0 := by
  induction k generalizing i with
  | zero => simpa only [columnPolynomial, forwardState] using eval_inputPolynomial x i
  | succ k hk =>
      simp only [columnPolynomial, complexPolynomialEval_add, complexPolynomialEval_mul,
        eval_statePolynomial, hk, forwardState, Matrix.mul_apply, Fin.sum_univ_two]

theorem eval_markovPolynomial (x : Fin 16 → ℝ) (k : ℕ) :
    complexPolynomialEval x (markovPolynomial k) = (decode x).markov k 0 0 := by
  rw [← forward_output_eq_markov]
  simp only [markovPolynomial, complexPolynomialEval_add, complexPolynomialEval_mul,
    eval_outputPolynomial, eval_columnPolynomial, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def lossPolynomial (K : ℕ) (target : ℕ → ℂ) : CoordinatePolynomial ℝ :=
  ∑ k ∈ Finset.range K,
    (((markovPolynomial k).1 - MvPolynomial.C (target k).re) ^ 2 +
    ((markovPolynomial k).2 - MvPolynomial.C (target k).im) ^ 2)

theorem eval_lossPolynomial (x : Fin 16 → ℝ) (K : ℕ) (target : ℕ → ℂ) :
    eval x (lossPolynomial K target) =
      markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k) (decode x).coordinates := by
  have hv : (coordinateEquiv 2 1 1).symm (decode x).coordinates = decode x :=
    (coordinateEquiv 2 1 1).symm_apply_apply (decode x)
  simp only [lossPolynomial, map_sum, map_add, map_pow, map_sub, eval_C,
    markovFitLoss, Fin.sum_univ_one, squaredMarkovLoss, hv]
  apply Finset.sum_congr rfl
  intro k _
  have hr := congrArg Complex.re (eval_markovPolynomial x k)
  have hi := congrArg Complex.im (eval_markovPolynomial x k)
  change eval x (markovPolynomial k).1 = ((decode x).markov k 0 0).re at hr
  change eval x (markovPolynomial k).2 = ((decode x).markov k 0 0).im at hi
  rw [hr, hi, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

end KempfNess.PolynomialInvariants
