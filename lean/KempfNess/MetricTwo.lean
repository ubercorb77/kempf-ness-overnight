import KempfNess.MetricFormula
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The native two-state horizontal projection removes a single explicit complex skew orbit direction. -/

namespace KempfNess.MetricTwo

open Matrix Realization

noncomputable def generator : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem generator_transpose : generatorᵀ = -generator := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [generator]

theorem generator_square : generator * generator = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [generator, Matrix.mul_apply, Fin.sum_univ_two]

theorem generator_ne_zero : generator ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [generator] at he

theorem skew_eq_generator (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Xᵀ = -X) :
    X = X 0 1 • generator := by
  have h00 : X 0 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hX
    change X 0 0 = -X 0 0 at h
    linear_combination (1 / 2 : ℂ) * h
  have h11 : X 1 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hX
    change X 1 1 = -X 1 1 at h
    linear_combination (1 / 2 : ℂ) * h
  have h10 : X 1 0 = -X 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator, h00, h11, h10, Matrix.smul_apply, smul_eq_mul]

theorem pairing_add_right {n m p : ℕ} (u v w : KempfNess.Realization n m p) :
    u.frobenius (v.add w) = u.frobenius v + u.frobenius w := by
  rw [← vector_pairing, vector_add, dotProduct_add, vector_pairing, vector_pairing]

theorem pairing_add_left {n m p : ℕ} (u v w : KempfNess.Realization n m p) :
    (u.add v).frobenius w = u.frobenius w + v.frobenius w := by
  rw [← vector_pairing, vector_add, star_add, add_dotProduct, vector_pairing, vector_pairing]

theorem pairing_smul_right {n m p : ℕ} (u v : KempfNess.Realization n m p) (a : ℂ) :
    u.frobenius (v.smul a) = a * u.frobenius v := by
  rw [← vector_pairing, vector_smul, dotProduct_smul, vector_pairing, smul_eq_mul]

theorem pairing_self_real {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.frobenius v = (v.energy : ℂ) := by
  have h := congrArg Complex.im (Realization.frobenius_star_comm v v)
  have hi : (v.frobenius v).im = 0 := by
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · exact hi

theorem generator_energy_pos {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (hc : v.Controllable) : 0 < (v.orbitTangent generator).energy :=
  gram_self_re_pos v hc generator generator_ne_zero

theorem generator_pairing_ne_zero {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (hc : v.Controllable) :
    (v.orbitTangent generator).frobenius (v.orbitTangent generator) ≠ 0 := by
  rw [pairing_self_real]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (generator_energy_pos v hc))

theorem horizontalProjection_formula {m : ℕ}
    (v w : KempfNess.Realization 2 m m) (hc : v.Controllable)
    (hv : v.transpose = v) (hw : w.transpose = w) :
    v.horizontalProjection hc w =
      w.add (((v.orbitTangent generator).smul
        ((v.orbitTangent generator).frobenius w /
          (v.orbitTangent generator).frobenius (v.orbitTangent generator))).smul (-1)) := by
  obtain ⟨X, hX, he, _⟩ := horizontalProjection_only_skew v w hc hv hw
  have ht : v.orbitTangent X = (v.orbitTangent generator).smul (X 0 1) := by
    calc
      _ = v.orbitTangent (X 0 1 • generator) := congrArg v.orbitTangent (skew_eq_generator X hX)
      _ = _ := orbitTangent_smul v generator (X 0 1)
  rw [ht] at he
  have ho := horizontalProjection_orthogonal v hc w generator
  rw [he, pairing_add_right, pairing_smul_right, pairing_smul_right] at ho
  have hx : X 0 1 = (v.orbitTangent generator).frobenius w /
      (v.orbitTangent generator).frobenius (v.orbitTangent generator) := by
    apply (eq_div_iff (generator_pairing_ne_zero v hc)).mpr
    linear_combination -ho
  rw [he, hx]

theorem horizontal_pairing_formula {m : ℕ}
    (v w z : KempfNess.Realization 2 m m) (hc : v.Controllable)
    (hv : v.transpose = v) (hw : w.transpose = w) (hz : z.transpose = z) :
    (v.horizontalProjection hc w).frobenius (v.horizontalProjection hc z) =
      w.frobenius z - w.frobenius (v.orbitTangent generator) *
        (v.orbitTangent generator).frobenius z /
        (v.orbitTangent generator).frobenius (v.orbitTangent generator) := by
  rw [horizontalProjection_formula v w hc hv hw, horizontalProjection_formula v z hc hv hz]
  simp only [pairing_add_left, pairing_add_right, Realization.frobenius_smul_left,
    pairing_smul_right, star_neg, star_one, star_div₀, Realization.frobenius_star_comm]
  field_simp [generator_pairing_ne_zero v hc]
  ring

end KempfNess.MetricTwo
