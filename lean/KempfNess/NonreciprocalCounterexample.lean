import KempfNess.NonreciprocalTransfer
import KempfNess.MinimalOpen

/-! A minimal balanced nonreciprocal MIMO system satisfies the source script's two unitary equations while failing the required third equation. -/

namespace KempfNess.NonreciprocalWitness
open Matrix
open KempfNess.Realization

def J : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]

def system : KempfNess.Realization 2 2 2 := ⟨0,1,Jᵀ⟩

noncomputable def reachWitness : Fin 2 → (ℕ × Fin 2) →₀ ℂ :=
  fun j => Finsupp.single (0,j) 1

theorem system_minimal : system.Minimal := by
  constructor
  · apply controllable_of_reachFrame_det_ne_zero _ reachWitness
    have he : system.reachFrame reachWitness = 1 := by
      ext i j
      simp [reachFrame, reachWitness, reachMap_single, reachableColumn, system]
    rw [he,Matrix.det_one]
    exact one_ne_zero
  · intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 0) 1
    norm_num [system,J,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i <;> simp_all

theorem J_unitary : J ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]

theorem system_balanced : system.MomentZero := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [system,moment,J,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]

theorem system_nonreciprocal : ¬ system.RationalReciprocal := by
  intro h
  have ht := reciprocal_transpose_same_transfer system h
  have hm := (rationalTransfer_eq_iff_markov_eq system.transpose system).mp ht 0
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hm
  norm_num [system,J,KempfNess.Realization.transpose,markov] at he

theorem source_two_equations_hold :
    system.Aᵀ = J * system.A * Jᴴ ∧ system.Cᵀ = J * system.B := by
  simp [system]

theorem source_third_equation_fails : system.Bᵀ ≠ system.C * Jᴴ := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  norm_num [system,J,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] at he

theorem nonreciprocal_two_equation_counterexample :
    ∃ (v : KempfNess.Realization 2 2 2) (U : Matrix (Fin 2) (Fin 2) ℂ),
      v.Minimal ∧ v.MomentZero ∧ ¬ v.RationalReciprocal ∧
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      v.Aᵀ = U * v.A * Uᴴ ∧ v.Cᵀ = U * v.B ∧ v.Bᵀ ≠ v.C * Uᴴ :=
  ⟨system,J,system_minimal,system_balanced,system_nonreciprocal,J_unitary,
    source_two_equations_hold.1,source_two_equations_hold.2,source_third_equation_fails⟩

end KempfNess.NonreciprocalWitness
