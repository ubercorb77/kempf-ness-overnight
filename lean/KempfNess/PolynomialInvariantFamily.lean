import KempfNess.MarkovFitLoss
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual moment coordinates, conserved polynomial family and explicit native witnesses. -/

/-!
Exact lower-bound family for RESULTS.md's degree-four invariant claim.
This file proves no completeness or upper bound for the invariant space.
-/

namespace KempfNess.PolynomialInvariants

open Matrix Realization

noncomputable def momentCoordinates (v : Realization 2 1 1) : Fin 4 → ℝ :=
  ![(v.moment 0 0).re, (v.moment 1 1).re,
    (v.moment 0 1).re, (v.moment 0 1).im]

def features {R : Type*} [CommSemiring R] (y : Fin 4 → R) : Fin 15 → R :=
  ![1, y 0, y 1, y 2, y 3,
    y 0 * y 0, y 0 * y 1, y 0 * y 2, y 0 * y 3,
    y 1 * y 1, y 1 * y 2, y 1 * y 3,
    y 2 * y 2, y 2 * y 3, y 3 * y 3]

noncomputable def family (j : Fin 15) (v : Realization 2 1 1) : ℝ :=
  features (momentCoordinates v) j

theorem family_eq_of_moment_eq (v w : Realization 2 1 1)
    (h : v.moment = w.moment) (j : Fin 15) : family j v = family j w := by
  simp only [family, momentCoordinates, h]

theorem family_constant (L : Ambient 2 1 1 → ℝ) (hL : GaugeInvariant L)
    (v G : ℝ → Realization 2 1 1) (I : Set ℝ) (hI : Convex ℝ I)
    (hG : ∀ t ∈ I, IsFrobeniusGradient L (v t) (G t))
    (hA : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).A i j) (((G t).smul (-1)).A i j) t)
    (hB : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).B i j) (((G t).smul (-1)).B i j) t)
    (hC : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).C i j) (((G t).smul (-1)).C i j) t)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (j : Fin 15) :
    family j (v a) = family j (v b) :=
  family_eq_of_moment_eq _ _
    (learning_moment_constant L hL v G I hI hG hA hB hC a b ha hb) j

theorem markov_family_constant (K : ℕ) (target : ℕ → Matrix (Fin 1) (Fin 1) ℂ)
    (v G : ℝ → Realization 2 1 1) (I : Set ℝ) (hI : Convex ℝ I)
    (hG : ∀ t ∈ I, IsFrobeniusGradient (markovFitLoss K target) (v t) (G t))
    (hA : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).A i j) (((G t).smul (-1)).A i j) t)
    (hB : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).B i j) (((G t).smul (-1)).B i j) t)
    (hC : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).C i j) (((G t).smul (-1)).C i j) t)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (j : Fin 15) :
    family j (v a) = family j (v b) :=
  family_constant _ (markovFitLoss_gaugeInvariant K target)
    v G I hI hG hA hB hC a b ha hb j

def witness (r s t u : ℝ) : Realization 2 1 1 :=
  ⟨0, (fun i _ => ![(r : ℂ), 0] i), (fun _ j => ![(s : ℂ), ⟨t, u⟩] j)⟩

theorem witness_moments (r s t u : ℝ) :
    momentCoordinates (witness r s t u) =
      ![r ^ 2 - s ^ 2, -t ^ 2 - u ^ 2, -s * t, -s * u] := by
  ext i
  fin_cases i
  all_goals
    simp [momentCoordinates, witness, Realization.moment, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im, pow_two]
  all_goals ring

end KempfNess.PolynomialInvariants
