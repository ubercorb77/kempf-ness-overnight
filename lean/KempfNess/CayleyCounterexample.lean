import KempfNess.CayleyChart

/-! An exact real-skew counterexample to the source unrestricted positivity comment. -/

namespace KempfNess.Cayley
open Matrix
open scoped ComplexOrder Matrix.Norms.Operator

def badK : Matrix (Fin 2) (Fin 2) ℝ := !![0,2;-2,0]

noncomputable def badE : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-5/3, -(4/3)*Complex.I; (4/3)*Complex.I, -5/3]

theorem badK_skew : badKᵀ = -badK := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [badK]

theorem bad_denominator_det : (1 - SkewExponential.generator badK).det = (-3 : ℂ) := by
  rw [Matrix.det_fin_two]
  norm_num [badK, SkewExponential.generator, Matrix.sub_apply, Matrix.one_apply]
  ring_nf
  norm_num [Complex.I_sq]

theorem bad_denominator_isUnit : IsUnit (1-SkewExponential.generator badK).det := by
  rw [bad_denominator_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem bad_forward : forward (SkewExponential.generator badK) = badE := by
  let A := 1 - SkewExponential.generator badK
  letI : Invertible A :=
    ((Matrix.isUnit_iff_isUnit_det A).mpr bad_denominator_isUnit).invertible
  apply Matrix.mul_left_injective_of_invertible A
  change forward (SkewExponential.generator badK) *
      (1-SkewExponential.generator badK) = badE * (1-SkewExponential.generator badK)
  rw [forward_mul_denominator _ bad_denominator_isUnit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [badE, badK, SkewExponential.generator, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem bad_not_posDef : ¬badE.PosDef := by
  intro hp
  let e : Fin 2 → ℂ := ![1,0]
  have he : e ≠ 0 := by
    intro h
    have hh := congrFun h 0
    norm_num [e] at hh
  have hh := hp.re_dotProduct_pos he
  norm_num [e, badE, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hh

theorem unrestricted_real_skew_not_positive_chart :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      Kᵀ = -K ∧ IsUnit (1-SkewExponential.generator K).det ∧
      (forward (SkewExponential.generator K)).IsHermitian ∧
      forward (SkewExponential.generator K) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℂ ∧
      ¬(forward (SkewExponential.generator K)).PosDef := by
  refine ⟨badK,badK_skew,bad_denominator_isUnit,?_,?_,?_⟩
  · exact forward_hermitian _ (SkewExponential.generator_hermitian _ badK_skew)
      bad_denominator_isUnit
  · exact forward_mem_specialOrthogonal _ (SkewExponential.generator_transpose _ badK_skew)
      bad_denominator_isUnit
  · rw [bad_forward]
    exact bad_not_posDef

end KempfNess.Cayley

