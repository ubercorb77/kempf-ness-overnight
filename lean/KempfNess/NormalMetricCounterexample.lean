import KempfNess.MetricTwoQuotient
import KempfNess.MetricSpectralCalculus
import KempfNess.ModalMinimality

/-! The printed conformal Laplacian formula disagrees with the native quotient metric at unequal residues. -/

namespace KempfNess.NormalMetricCounterexample

open Matrix Realization MetricTwo
open scoped Topology Manifold Matrix.Norms.Elementwise

def poles : Fin 2 → ℂ := ![0,1]
def ports : Fin 2 → ℂ := ![1,2]
def system : KempfNess.Realization 2 1 1 :=
  ⟨Matrix.diagonal poles, fun i _ => ports i, fun _ i => ports i⟩

theorem poles_injective : Function.Injective poles := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [poles] at *

theorem ports_nonzero (i : Fin 2) : ports i ≠ 0 := by
  fin_cases i <;> norm_num [ports]

theorem system_minimal : system.Minimal := by
  apply diagonal_minimal_of_nonzero_ports system poles rfl poles_injective
  · exact fun i => ⟨0,ports_nonzero i⟩
  · exact fun i => ⟨0,ports_nonzero i⟩

theorem system_balanced : system.MomentZero := by
  apply (Conformal.balanced_diagonal_iff system poles rfl).mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [system,ports,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem system_normal : system.A * system.Aᴴ = system.Aᴴ * system.A :=
  Conformal.diagonal_normal poles

theorem system_transpose : system.transpose = system := by
  simp [system,Realization.transpose,Matrix.diagonal_transpose]
  exact ⟨rfl,rfl⟩

def point : BalancedLocus 2 1 1 :=
  ⟨system.coordinates,system_minimal,system_balanced⟩

noncomputable def residueLift : KempfNess.Realization 2 1 1 :=
  ⟨0,fun i _ => if i = 0 then 1/2 else 0,fun _ i => if i = 0 then 1/2 else 0⟩

theorem residueLift_transpose : residueLift.transpose = residueLift := rfl

theorem lift_self_pairing : residueLift.frobenius residueLift = 1/2 := by
  norm_num [residueLift,Realization.frobenius,KempfNess.frobenius,Fin.sum_univ_two,map_ofNat]

theorem orbit_self_pairing :
    (system.orbitTangent generator).frobenius (system.orbitTangent generator) = 12 := by
  norm_num [system,ports,poles,generator,orbitTangent,Realization.frobenius,
    KempfNess.frobenius,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,
    Matrix.vecMul,dotProduct,map_ofNat]

theorem lift_orbit_pairing : residueLift.frobenius (system.orbitTangent generator) = 2 := by
  norm_num [residueLift,system,ports,poles,generator,orbitTangent,Realization.frobenius,
    KempfNess.frobenius,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,
    Matrix.vecMul,dotProduct,map_ofNat]

theorem actual_quotient_metric_value :
    quotientMetricForm (balancedProjection point)
      (quotientDerivative (balancedToMinimal point) residueLift.coordinates)
      (quotientDerivative (balancedToMinimal point) residueLift.coordinates) = 1/6 := by
  have h := quotientMetricForm_rank_one point residueLift residueLift system_transpose
    residueLift_transpose residueLift_transpose
  change quotientMetricForm (balancedProjection point) _ _ =
    (residueLift.frobenius residueLift - residueLift.frobenius (system.orbitTangent generator) *
      (system.orbitTangent generator).frobenius residueLift /
      (system.orbitTangent generator).frobenius (system.orbitTangent generator)).re at h
  rw [lift_self_pairing,orbit_self_pairing,lift_orbit_pairing,
    ← Realization.frobenius_star_comm residueLift (system.orbitTangent generator)] at h
  norm_num [lift_orbit_pairing] at h
  exact h

def sigma : Fin 2 → ℝ := ![1,4]

theorem system_sigma (i : Fin 2) : Conformal.rowSize system i = sigma i := by
  fin_cases i <;> norm_num [Conformal.rowSize,system,ports,sigma,Modal.vectorSqSize]

noncomputable def sourcePhi : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if i = j then 0 else Real.sqrt (sigma i * sigma j) / ‖poles i-poles j‖^2

noncomputable def sourceLhat : Matrix (Fin 2) (Fin 2) ℝ :=
  2 • (1 + (Matrix.diagonal (fun i => ∑ j,sourcePhi i j) - sourcePhi))

noncomputable def sourceWeight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => (Real.sqrt (sigma i))⁻¹)

noncomputable def sourceMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  sourceWeight * sourceLhat⁻¹ * sourceWeight

theorem sourceLhat_value : sourceLhat = !![6,-4;-4,6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceLhat,sourcePhi,sigma,poles,Fin.sum_univ_two,
      Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]

theorem sourceWeight_value : sourceWeight = !![1,0;0,1/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceWeight,sigma,Matrix.diagonal_apply]

theorem sourceLhat_inverse : sourceLhat⁻¹ = !![3/10,1/5;1/5,3/10] := by
  apply Matrix.inv_eq_right_inv
  rw [sourceLhat_value]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.one_apply]

theorem source_metric_value : sourceMetric 0 0 = 3/10 := by
  rw [sourceMetric,sourceLhat_inverse,sourceWeight_value]
  norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem source_metric_entry_false :
    quotientMetricForm (balancedProjection point)
      (quotientDerivative (balancedToMinimal point) residueLift.coordinates)
      (quotientDerivative (balancedToMinimal point) residueLift.coordinates) ≠ sourceMetric 0 0 := by
  rw [actual_quotient_metric_value,source_metric_value]
  norm_num

end KempfNess.NormalMetricCounterexample
