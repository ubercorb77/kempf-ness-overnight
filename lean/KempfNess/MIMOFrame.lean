import KempfNess.MetricFormula
import KempfNess.HankelDeterminant
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! A minimal balanced one-state two-port example has native orbit/metric determinant product 1/16 in residue-entry coordinates. -/

namespace KempfNess.MIMOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def witness : KempfNess.Realization 1 2 2 :=
  ⟨!![0], !![2, 0], !![2; 0]⟩

theorem witness_balanced : witness.MomentZero := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [MomentZero, moment, witness, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Complex.star_def, map_ofNat]

theorem witness_minimal : witness.Minimal := by
  apply diagonal_minimal_of_nonzero_ports witness (fun _ => 0)
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j _
    exact Subsingleton.elim i j
  · intro i
    fin_cases i
    exact ⟨0, by norm_num [witness]⟩
  · intro i
    fin_cases i
    exact ⟨0, by norm_num [witness]⟩

noncomputable def lift : Fin 4 → KempfNess.Realization 1 2 2 :=
  ![⟨!![1], 0, 0⟩, ⟨0, 0, !![1/2; 0]⟩,
    ⟨0, !![0, 1/2], 0⟩, ⟨0, 0, !![0; 1/2]⟩]

noncomputable def horizontalLift : Fin 4 → KempfNess.Realization 1 2 2 :=
  ![⟨!![1], 0, 0⟩, ⟨0, !![1/4, 0], !![1/4; 0]⟩,
    ⟨0, !![0, 1/2], 0⟩, ⟨0, 0, !![0; 1/2]⟩]

noncomputable def verticalGenerator (k : Fin 4) : Matrix (Fin 1) (Fin 1) ℂ :=
  !![(![0, -1/8, 0, 0] : Fin 4 → ℂ) k]

theorem horizontalLift_adjoint_zero (k : Fin 4) : witness.orbitAdjoint (horizontalLift k) = 0 := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [orbitAdjoint, witness, horizontalLift, Matrix.mul_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Complex.star_def, map_ofNat]

theorem lift_decomposition (k : Fin 4) :
    lift k = (horizontalLift k).add (witness.orbitTangent (verticalGenerator k)) := by
  apply vector_injective
  funext a
  rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  all_goals fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [vector, lift, horizontalLift, verticalGenerator, witness, Realization.add,
      orbitTangent, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two]

theorem projection (k : Fin 4) :
    witness.horizontalProjection witness_minimal.1 (lift k) = horizontalLift k :=
  horizontalProjection_unique witness witness_minimal.1 (lift k) (horizontalLift k)
    (horizontalLift_adjoint_zero k) (verticalGenerator k) (lift_decomposition k)

noncomputable def metricGram : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  (witness.horizontalProjection witness_minimal.1 (lift i)).frobenius
    (witness.horizontalProjection witness_minimal.1 (lift j))

theorem metricGram_diagonal : metricGram = Matrix.diagonal ![1, 1/8, 1/4, 1/4] := by
  ext i j
  simp only [metricGram, projection]
  fin_cases i <;> fin_cases j <;>
    norm_num [horizontalLift, Realization.frobenius, KempfNess.frobenius,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.diagonal, Complex.star_def, map_ofNat]

theorem metricGram_det : metricGram.det = 1/128 := by
  rw [metricGram_diagonal, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem orbitGram_det : (witness.orbitMatrixᴴ * witness.orbitMatrix).det = 8 := by
  letI : Unique (StateIndex 1) := {default := (0, 0), uniq := fun _ => Subsingleton.elim _ _}
  rw [Matrix.det_unique]
  have ho : witness.orbitOperator (Matrix.of (fun _ _ => (1 : ℂ))) = !![8] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [orbitOperator, orbitAdjoint, orbitTangent, witness, Matrix.mul_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, Complex.star_def, map_ofNat]
  have h := congrFun (orbitMatrix_gram_mulVec witness (fun _ => 1)) (0, 0)
  change ((witness.orbitMatrixᴴ * witness.orbitMatrix) *ᵥ (fun _ => 1)) (0, 0) =
    (witness.orbitOperator (Matrix.of (fun _ _ => (1 : ℂ)))) 0 0 at h
  rw [ho] at h
  simpa only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, mul_one] using h

theorem determinant_product :
    (witness.orbitMatrixᴴ * witness.orbitMatrix).det * metricGram.det = 1/16 := by
  rw [orbitGram_det, metricGram_det]
  norm_num

theorem determinant_product_ne_one :
    (witness.orbitMatrixᴴ * witness.orbitMatrix).det * metricGram.det ≠ 1 := by
  rw [determinant_product]
  norm_num

noncomputable def balancedPoint : BalancedLocus 1 2 2 :=
  ⟨witness.coordinates, witness_minimal, witness_balanced⟩

theorem native_quotient_metric (i j : Fin 4) :
    quotientMetricForm (balancedProjection balancedPoint)
      (quotientDerivative (balancedToMinimal balancedPoint) (lift i).coordinates)
      (quotientDerivative (balancedToMinimal balancedPoint) (lift j).coordinates) =
      (metricGram i j).re := by
  rw [quotientMetricForm_eq_balanced]
  exact (quotientRealPairing_apply (balancedToMinimal balancedPoint)
    (quotientDerivative (balancedToMinimal balancedPoint) (lift i).coordinates)
    (quotientDerivative (balancedToMinimal balancedPoint) (lift j).coordinates)).trans (by
      rw [quotientHorizontalLift_eq_projection, quotientHorizontalLift_eq_projection]
      rfl)

end KempfNess.MIMOFrame
