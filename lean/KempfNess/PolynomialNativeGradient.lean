import KempfNess.PolynomialLoss
import KempfNess.PolynomialLieDerivative

/-! The encoded polynomial gradient is the native real Frobenius gradient. -/

namespace KempfNess.PolynomialInvariants

open Matrix Realization MvPolynomial
open scoped Matrix.Norms.Elementwise

theorem decode_line_coordinates (x u : Fin 16 → ℝ) (t : ℝ) :
    (decode (fun i => x i + t * u i)).coordinates =
      (decode x).coordinates + t • (decode u).coordinates := by
  ext i j
  all_goals fin_cases i <;> fin_cases j
  all_goals apply Complex.ext
  all_goals simp [coordinates, decode, Complex.real_smul, Complex.mul_re, Complex.mul_im]

theorem decode_frobenius (x u : Fin 16 → ℝ) :
    ((decode x).frobenius (decode u)).re = ∑ i, x i * u i := by
  simp [Realization.frobenius, KempfNess.frobenius, decode, Fin.sum_univ_succ,
    Complex.mul_re]
  ring

noncomputable def polynomialGradient (K : ℕ) (target : ℕ → ℂ) (x : Fin 16 → ℝ) :
    Realization 2 1 1 :=
  decode (fun i => eval x (pderiv i (lossPolynomial K target)))

theorem polynomialGradient_isFrobeniusGradient (K : ℕ) (target : ℕ → ℂ)
    (x : Fin 16 → ℝ) :
    IsFrobeniusGradient
      (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k))
      (decode x) (polynomialGradient K target x) := by
  have hL := ((markovFitLoss_contDiff 2 1 1 K
    (fun k (_ : Fin 1) (_ : Fin 1) => target k)).differentiable (by simp))
    (decode x).coordinates
  refine ⟨hL, ?_⟩
  intro w
  have hline : HasDerivAt (fun t : ℝ => (decode x).coordinates + t • w.coordinates)
      w.coordinates 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w.coordinates).const_add
      (decode x).coordinates
  have hn := hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hp := polynomial_line_hasDerivAt_zero (lossPolynomial K target) x (encode w)
  simp_rw [eval_lossPolynomial, decode_line_coordinates, decode_encode] at hp
  calc
    fderiv ℝ (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k))
        (decode x).coordinates w.coordinates =
        ∑ i, eval x (pderiv i (lossPolynomial K target)) * encode w i := hn.unique hp
    _ = ((polynomialGradient K target x).frobenius w).re := by
      unfold polynomialGradient
      conv_rhs => rw [← decode_encode w, decode_frobenius]

end KempfNess.PolynomialInvariants
