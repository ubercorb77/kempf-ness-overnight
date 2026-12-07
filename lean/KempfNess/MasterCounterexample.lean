import KempfNess.MasterGram
import KempfNess.OrderTwoCanonical

/-!
A minimal, normalized SISO counterexample to automatic vanishing of the
full master equation at diagonal Gamma (reference p6, Theorem 3.7).
Opposite unit residues and Gamma=I leave a nonzero off-diagonal obstruction.
-/

namespace KempfNess.Master.Counterexample

open Matrix Realization OrderTwo
open scoped ComplexOrder

noncomputable def oppositeSystem : KempfNess.Realization 2 1 1 := canonical 0 1 1 (-1)

theorem oppositeSystem_minimal : oppositeSystem.Minimal :=
  canonical_minimal _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem oppositeSystem_normalized_ports :
    (oppositeSystem.B * oppositeSystem.Bᴴ) 0 0 = 1 ∧
    (oppositeSystem.B * oppositeSystem.Bᴴ) 1 1 = 1 ∧
    (oppositeSystem.Cᴴ * oppositeSystem.C) 0 0 = 1 ∧
    (oppositeSystem.Cᴴ * oppositeSystem.C) 1 1 = 1 := by
  norm_num [oppositeSystem, canonical, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_one]

theorem oppositeSystem_master : master oppositeSystem 1 = (!![0,2;2,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [master_one_diagonal oppositeSystem ![0, 1] rfl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oppositeSystem, canonical, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_one]

theorem oppositeSystem_master_nonzero : master oppositeSystem 1 ≠ 0 := by
  rw [oppositeSystem_master]
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num at he

theorem diagonal_master_counterexample :
    ∃ v : KempfNess.Realization 2 1 1,
      v.Minimal ∧ v.A = Matrix.diagonal ![0, 1] ∧
      (∀ i, (v.B * v.Bᴴ) i i = 1 ∧ (v.Cᴴ * v.C) i i = 1) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧ master v 1 ≠ 0 := by
  refine ⟨oppositeSystem, oppositeSystem_minimal, rfl, ?_, Matrix.PosDef.one,
    oppositeSystem_master_nonzero⟩
  intro i
  fin_cases i
  · exact ⟨oppositeSystem_normalized_ports.1, oppositeSystem_normalized_ports.2.2.1⟩
  · exact ⟨oppositeSystem_normalized_ports.2.1, oppositeSystem_normalized_ports.2.2.2⟩

end KempfNess.Master.Counterexample
