import KempfNess.EntropyTwoComplete
import KempfNess.ModalMinimality

/-! A minimal balanced normal SISO family has a vanishing native orbit determinant at pole collision. -/

namespace KempfNess.CollidingOrbit

open Matrix Realization MetricTwo EntropyTwo Filter
open scoped Topology Matrix.Norms.Elementwise

def poles (t : ℝ) : Fin 2 → ℂ := ![0, (t : ℂ)]

def family (t : ℝ) : KempfNess.Realization 2 1 1 :=
  ⟨Matrix.diagonal (poles t), fun _ _ => 1, fun _ _ => 1⟩

theorem poles_injective (t : ℝ) (ht : t ≠ 0) : Function.Injective (poles t) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [poles]
  exact ht (Complex.ofReal_injective hij.symm)

theorem family_minimal (t : ℝ) (ht : t ≠ 0) : (family t).Minimal := by
  apply diagonal_minimal_of_nonzero_ports (family t) (poles t) rfl (poles_injective t ht)
  · intro i
    exact ⟨0, one_ne_zero⟩
  · intro i
    exact ⟨0, one_ne_zero⟩

theorem family_balanced (t : ℝ) : (family t).MomentZero := by
  apply (Conformal.balanced_diagonal_iff (family t) (poles t) rfl).mpr
  ext i j
  simp [family, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem family_residue (t : ℝ) (i : Fin 2) :
    Conformal.modalResidue (family t) i = (fun _ _ => (1 : ℂ)) := by
  ext a b
  simp [Conformal.modalResidue, family]

theorem family_rowSize (t : ℝ) (i : Fin 2) : Conformal.rowSize (family t) i = 1 := by
  norm_num [Conformal.rowSize, family, Modal.vectorSqSize]

theorem family_transfer (t : ℝ) :
    (family t).rationalTransfer 0 0 =
      1 / RatFunc.X + 1 / (RatFunc.X - RatFunc.C (t : ℂ)) := by
  rw [Conformal.diagonal_transfer_residues (family t) (poles t) rfl]
  norm_num [Fin.sum_univ_two, poles, Conformal.modalResidue, family]

theorem elementary_eq_family (t : ℝ) :
    elementaryFamily 0 (poles t) (fun _ => 1) = family t := by
  rw [elementaryFamily_eq_algebraic, algebraicFamily_entries]
  simp only [family, KempfNess.Realization.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [poles, Matrix.diagonal_apply]

noncomputable def orbitDeterminant (t : ℝ) : ℝ :=
  LinearMap.det (skewOrbitOperator (family t) (family_balanced t))

theorem orbitDeterminant_formula (t : ℝ) (ht : t ≠ 0) :
    orbitDeterminant t = 4 * t ^ 2 * (t ^ 2 + 2) := by
  have hb : (elementaryFamily 0 (poles t) (fun _ => 1)).MomentZero := by
    rw [elementary_eq_family]
    exact family_balanced t
  have h := elementary_full_determinant 0 (poles t) (fun _ => 1)
    (poles_injective t ht) (fun _ => one_ne_zero) hb
  have h' : orbitDeterminant t =
      4 * ‖poles t 1 - poles t 0‖ ^ 2 * ‖(1 : ℂ) ^ 2‖ * ‖(1 : ℂ) ^ 2‖ *
        omega 0 (poles t) (fun _ => 1) := by
    simpa only [elementary_eq_family, orbitDeterminant] using h
  norm_num [omega, signedShear, poles, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h'
  exact h'

theorem orbitDeterminant_positive (t : ℝ) (ht : t ≠ 0) : 0 < orbitDeterminant t := by
  rw [orbitDeterminant_formula t ht]
  positivity

theorem orbitDeterminant_tendsto_zero :
    Tendsto orbitDeterminant (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => 4 * t ^ 2 * (t ^ 2 + 2)) := by fun_prop
  have hp : Tendsto (fun t : ℝ => 4 * t ^ 2 * (t ^ 2 + 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (orbitDeterminant_formula t ht).symm

theorem orbitDeterminant_not_tendsto_residue_sum :
    ¬ Tendsto orbitDeterminant (𝓝[≠] (0 : ℝ))
      (𝓝 (Conformal.rowSize (family 0) 0 + Conformal.rowSize (family 0) 1)) := by
  rw [family_rowSize, family_rowSize]
  intro h
  have he := tendsto_nhds_unique orbitDeterminant_tendsto_zero h
  norm_num at he

end KempfNess.CollidingOrbit
