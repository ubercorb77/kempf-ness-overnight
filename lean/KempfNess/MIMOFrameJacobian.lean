import KempfNess.MIMOFrameFactors

/-! The native coordinate Jacobian has determinant four and exactly explains the factor of sixteen in the metric determinant. -/

namespace KempfNess.MIMOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def factorJacobian : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, 1, 4, 1]

theorem factorToResidue_line (k : Fin 4) (t : ℂ) :
    factorToResidue (base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ)) =
      base + t • (factorJacobian *ᵥ Pi.single k 1) := by
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [factorToResidue, base, factorJacobian, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.diagonal, Pi.single_apply, smul_eq_mul, Fin.ext_iff,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem factorToResidue_line_hasDerivAt (k : Fin 4) :
    HasDerivAt (fun t : ℂ => factorToResidue
      (base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ)))
      (factorJacobian *ᵥ Pi.single k 1) 0 := by
  have hd := ((hasDerivAt_id (0 : ℂ)).smul_const
    (factorJacobian *ᵥ Pi.single k 1)).const_add base
  simpa only [factorToResidue_line, id_eq, one_smul, zero_smul, add_zero] using hd

theorem factorToResidue_fderiv_basis (k : Fin 4) :
    fderiv ℂ factorToResidue base (Pi.single k 1) =
      factorJacobian *ᵥ Pi.single k 1 := by
  have hc : HasDerivAt (fun t : ℂ => base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ))
      (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
      (Pi.single k (1 : ℂ) : Fin 4 → ℂ)).const_add base
  have hF := (factorToResidue_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := base)
  have hbase : base + (0 : ℂ) • (Pi.single k (1 : ℂ) : Fin 4 → ℂ) = base := by simp
  rw [← hbase] at hF
  have he := hF.comp_hasDerivAt 0 hc
  simpa only [hbase] using he.unique (factorToResidue_line_hasDerivAt k)

theorem factorJacobian_det : factorJacobian.det = 4 := by
  rw [factorJacobian, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem factorJacobian_metric_identity :
    factorMetricGram.det = ((‖factorJacobian.det‖ ^ 2 : ℝ) : ℂ) * metricGram.det := by
  rw [factorMetricGram_det, factorJacobian_det, metricGram_det]
  norm_num

end KempfNess.MIMOFrame
