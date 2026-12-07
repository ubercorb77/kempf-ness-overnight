import KempfNess.PolynomialInvariantFamily

/-! The source interleaved real coordinates and the exact homogeneous moment polynomials. -/

namespace KempfNess.PolynomialInvariants

open Matrix Realization MvPolynomial

/-- The source script's interleaved real/imaginary coordinate order. -/
def decode (x : Fin 16 → ℝ) : Realization 2 1 1 :=
  ⟨!![⟨x 0, x 1⟩, ⟨x 2, x 3⟩; ⟨x 4, x 5⟩, ⟨x 6, x 7⟩],
    (fun i _ => ![(⟨x 8, x 9⟩ : ℂ), ⟨x 10, x 11⟩] i),
    (fun _ j => ![(⟨x 12, x 13⟩ : ℂ), ⟨x 14, x 15⟩] j)⟩

def encode (v : Realization 2 1 1) : Fin 16 → ℝ :=
  ![(v.A 0 0).re, (v.A 0 0).im, (v.A 0 1).re, (v.A 0 1).im,
    (v.A 1 0).re, (v.A 1 0).im, (v.A 1 1).re, (v.A 1 1).im,
    (v.B 0 0).re, (v.B 0 0).im, (v.B 1 0).re, (v.B 1 0).im,
    (v.C 0 0).re, (v.C 0 0).im, (v.C 0 1).re, (v.C 0 1).im]

theorem decode_encode (v : Realization 2 1 1) : decode (encode v) = v := by
  apply (coordinateEquiv 2 1 1).injective
  all_goals ext i j
  all_goals fin_cases i <;> fin_cases j <;> simp [coordinateEquiv, coordinates, decode, encode]

theorem encode_decode (x : Fin 16 → ℝ) : encode (decode x) = x := by
  ext i
  fin_cases i <;> simp [decode, encode]

noncomputable def momentPolynomial : Fin 4 → MvPolynomial (Fin 16) ℝ :=
  ![X 2 ^ 2 + X 3 ^ 2 - X 4 ^ 2 - X 5 ^ 2 + X 8 ^ 2 + X 9 ^ 2 - X 12 ^ 2 - X 13 ^ 2,
    X 4 ^ 2 + X 5 ^ 2 - X 2 ^ 2 - X 3 ^ 2 + X 10 ^ 2 + X 11 ^ 2 - X 14 ^ 2 - X 15 ^ 2,
    (X 0 - X 6) * (X 4 - X 2) + (X 1 - X 7) * (X 5 - X 3) +
      X 8 * X 10 + X 9 * X 11 - X 12 * X 14 - X 13 * X 15,
    (X 1 - X 7) * (X 4 + X 2) - (X 0 - X 6) * (X 5 + X 3) +
      X 9 * X 10 - X 8 * X 11 - X 12 * X 15 + X 13 * X 14]

theorem eval_momentPolynomial (x : Fin 16 → ℝ) (i : Fin 4) :
    eval x (momentPolynomial i) = momentCoordinates (decode x) i := by
  fin_cases i
  all_goals
    simp [momentPolynomial, momentCoordinates, decode, Realization.moment,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, pow_two]
  all_goals ring

theorem momentPolynomial_homogeneous (i : Fin 4) :
    (momentPolynomial i).IsHomogeneous 2 := by
  have hX (j : Fin 16) : (X j : MvPolynomial (Fin 16) ℝ).IsHomogeneous 1 :=
    isHomogeneous_X ℝ j
  have hXX (j : Fin 16) : (X j ^ 2 : MvPolynomial (Fin 16) ℝ).IsHomogeneous 2 :=
    isHomogeneous_X_pow j 2
  fin_cases i
  all_goals simp only [momentPolynomial]
  · exact (((((((hXX 2).add (hXX 3)).sub (hXX 4)).sub (hXX 5)).add (hXX 8)).add
      (hXX 9)).sub (hXX 12)).sub (hXX 13)
  · exact (((((((hXX 4).add (hXX 5)).sub (hXX 2)).sub (hXX 3)).add (hXX 10)).add
      (hXX 11)).sub (hXX 14)).sub (hXX 15)
  · exact (((((((hX 0).sub (hX 6)).mul ((hX 4).sub (hX 2))).add
      (((hX 1).sub (hX 7)).mul ((hX 5).sub (hX 3)))).add
      ((hX 8).mul (hX 10))).add ((hX 9).mul (hX 11))).sub
      ((hX 12).mul (hX 14))).sub ((hX 13).mul (hX 15))
  · exact (((((((hX 1).sub (hX 7)).mul ((hX 4).add (hX 2))).sub
      (((hX 0).sub (hX 6)).mul ((hX 5).add (hX 3)))).add
      ((hX 9).mul (hX 10))).sub ((hX 8).mul (hX 11))).sub
      ((hX 12).mul (hX 15))).add ((hX 13).mul (hX 14))

noncomputable def familyPolynomial : Fin 15 → MvPolynomial (Fin 16) ℝ :=
  features momentPolynomial

def familyDegree (j : Fin 15) : ℕ := if j = 0 then 0 else if j.val < 5 then 2 else 4

theorem eval_familyPolynomial (x : Fin 16 → ℝ) (j : Fin 15) :
    eval x (familyPolynomial j) = family j (decode x) := by
  fin_cases j <;>
    simp [familyPolynomial, family, features, eval_momentPolynomial]

theorem familyPolynomial_homogeneous (j : Fin 15) :
    (familyPolynomial j).IsHomogeneous (familyDegree j) := by
  have h := momentPolynomial_homogeneous
  fin_cases j
  all_goals norm_num [familyPolynomial, features, familyDegree]
  · exact isHomogeneous_one _ _
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact (h 0).mul (h 0)
  · exact (h 0).mul (h 1)
  · exact (h 0).mul (h 2)
  · exact (h 0).mul (h 3)
  · exact (h 1).mul (h 1)
  · exact (h 1).mul (h 2)
  · exact (h 1).mul (h 3)
  · exact (h 2).mul (h 2)
  · exact (h 2).mul (h 3)
  · exact (h 3).mul (h 3)

theorem familyPolynomial_totalDegree_le (j : Fin 15) :
    (familyPolynomial j).totalDegree ≤ 4 := by
  apply (familyPolynomial_homogeneous j).totalDegree_le.trans
  unfold familyDegree
  split_ifs <;> norm_num

end KempfNess.PolynomialInvariants
