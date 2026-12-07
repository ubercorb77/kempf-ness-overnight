import KempfNess.WeightedQuadratic
import Mathlib.Algebra.MvPolynomial.Basic

/-! An explicit nonzero coefficient polynomial defines the exceptional weights for the full-block exclusion. -/

namespace KempfNess.Weighted
open Matrix

noncomputable def twoGapPolynomial : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  MvPolynomial.X (0,0) + MvPolynomial.X (1,1) - MvPolynomial.X (0,1) - MvPolynomial.X (1,0)

theorem two_gap_polynomial_eval (a : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (fun ij => a ij.1 ij.2) twoGapPolynomial =
      a 0 0 + a 1 1 - a 0 1 - a 1 0 := by
  simp [twoGapPolynomial]

theorem two_gap_polynomial_ne_zero : twoGapPolynomial ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun ij : Fin 2 × Fin 2 =>
    if ij = (0,0) then (1 : ℂ) else 0)) h
  norm_num [twoGapPolynomial] at he

theorem generic_no_full_two_critical_point :
    ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ, p ≠ 0 ∧
      ∀ a : Matrix (Fin 2) (Fin 2) ℂ,
        MvPolynomial.eval (fun ij => a ij.1 ij.2) p ≠ 0 →
        ¬ ∃ E : Matrix (Fin 2) (Fin 2) ℂ,
          E ∈ Matrix.orthogonalGroup (Fin 2) ℂ ∧ IsCritical a E ∧ ∀ i j, E i j ≠ 0 := by
  refine ⟨twoGapPolynomial,two_gap_polynomial_ne_zero,?_⟩
  intro a ha
  rw [two_gap_polynomial_eval] at ha
  exact no_full_two_critical_point a ha

end KempfNess.Weighted
