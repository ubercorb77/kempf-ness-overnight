import KempfNess.Energy
import Mathlib.Tactic.NormNum

/-!
# Refuting the sign in the source's Lie-algebra pairing

Reference notes Definition 2.2 displays `-tr(X Y*)`. Its self-pairing at the
one-by-one identity is negative, so it cannot be isometric to a Frobenius
subspace. The correct negative-trace formula on skew-Hermitian matrices has
no conjugate transpose on the second factor.
-/

namespace KempfNess

open Matrix

theorem frobenius_skewHermitian_eq_neg_trace {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) :
    frobenius X Y = -Matrix.trace (X * Y) := by
  rw [frobenius_eq_trace, hX, Matrix.neg_mul, Matrix.trace_neg]

theorem corrected_skew_pairing_nonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = -X) : 0 ≤ -(Matrix.trace (X * X)).re := by
  have h := frobenius_self_re_nonneg X
  rwa [frobenius_skewHermitian_eq_neg_trace X X hX, Complex.neg_re] at h

theorem no_negative_frobenius_isometry (n m p : ℕ) :
    ¬ ∃ F : Matrix (Fin 1) (Fin 1) ℂ → Realization n m p,
      ∀ X, (F X).energy = -(Matrix.trace (X * Xᴴ)).re := by
  rintro ⟨F, hF⟩
  have h := hF 1
  have hp := Realization.energy_nonneg (F 1)
  norm_num at h
  linarith

end KempfNess
