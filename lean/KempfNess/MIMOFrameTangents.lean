import KempfNess.MIMOFrameResidues
import KempfNess.SpectralCharts

/-! The native residue-family derivative is an isomorphism onto the actual quotient tangent space. -/

namespace KempfNess.MIMOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def parameterLift : (Fin 4 → ℂ) →ₗ[ℂ] Ambient 1 2 2 where
  toFun x := ∑ i, x i • (lift i).coordinates
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

noncomputable def parameterMap : (Fin 4 → ℂ) →ₗ[ℂ] TransferModel 1 2 2 :=
  (quotientDerivative (balancedToMinimal balancedPoint)).toLinearMap.comp parameterLift

theorem horizontal_parameterMap (x : Fin 4 → ℂ) :
    quotientHorizontalLiftLinearMap (balancedToMinimal balancedPoint) (parameterMap x) =
      ∑ i, x i • (horizontalLift i).coordinates := by
  change quotientHorizontalLiftLinearMap (balancedToMinimal balancedPoint)
    (quotientDerivative (balancedToMinimal balancedPoint) (∑ i, x i • (lift i).coordinates)) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  change x i • (quotientHorizontalLift (balancedToMinimal balancedPoint)
    (quotientDerivative (balancedToMinimal balancedPoint) (lift i).coordinates)).coordinates = _
  rw [quotientHorizontalLift_eq_projection]
  change x i • (witness.horizontalProjection witness_minimal.1 (lift i)).coordinates = _
  rw [projection]

theorem parameterMap_injective : Function.Injective parameterMap := by
  intro x y hxy
  have he := congrArg (quotientHorizontalLiftLinearMap (balancedToMinimal balancedPoint)) hxy
  rw [horizontal_parameterMap, horizontal_parameterMap] at he
  have h0 := congrArg (fun z : Ambient 1 2 2 => z.1 0 0) he
  have h1 := congrArg (fun z : Ambient 1 2 2 => z.2.1 0 0) he
  have h2 := congrArg (fun z : Ambient 1 2 2 => z.2.1 0 1) he
  have h3 := congrArg (fun z : Ambient 1 2 2 => z.2.2 1 0) he
  norm_num [Fin.sum_univ_succ, horizontalLift, coordinates, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h0 h1 h2 h3
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem parameterMap_bijective : Function.Bijective parameterMap := by
  refine ⟨parameterMap_injective, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ (Fin 4 → ℂ) = Module.finrank ℂ (TransferModel 1 2 2) by
      rw [transferModel_finrank]; simp)).mp
  exact parameterMap_injective

theorem family_contDiffAt :
    ContDiffAt ℂ ⊤ (fun z : Fin 4 → ℂ => (family z).coordinates) base := by
  change ContDiffAt ℂ ⊤ (fun z => ((family z).A, (family z).B, (family z).C)) base
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.2
    intro i
    apply contDiffAt_pi.2
    intro j
    fin_cases i <;> fin_cases j
    change ContDiffAt ℂ ⊤ (fun z : Fin 4 → ℂ => z 0) base
    fun_prop
  · apply ContDiffAt.prodMk
    · apply contDiffAt_pi.2
      intro i
      apply contDiffAt_pi.2
      intro j
      fin_cases i <;> fin_cases j
      · change ContDiffAt ℂ ⊤ (fun _ : Fin 4 → ℂ => (2 : ℂ)) base
        fun_prop
      · change ContDiffAt ℂ ⊤ (fun z : Fin 4 → ℂ => 2 * z 2 / z 1) base
        fun_prop (disch := norm_num [base])
    · apply contDiffAt_pi.2
      intro i
      apply contDiffAt_pi.2
      intro j
      fin_cases i <;> fin_cases j
      · change ContDiffAt ℂ ⊤ (fun z : Fin 4 → ℂ => z 1 / 2) base
        fun_prop
      · change ContDiffAt ℂ ⊤ (fun z : Fin 4 → ℂ => z 3 / 2) base
        fun_prop

theorem family_differentiable :
    DifferentiableAt ℂ (fun z : Fin 4 → ℂ => (family z).coordinates) base :=
  family_contDiffAt.differentiableAt (by simp)

theorem family_fderiv_basis (k : Fin 4) :
    fderiv ℂ (fun z : Fin 4 → ℂ => (family z).coordinates) base (Pi.single k 1) =
      (lift k).coordinates := by
  have hc : HasDerivAt (fun t : ℂ => base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ))
      (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single k (1 : ℂ) : Fin 4 → ℂ)).const_add base
  have hF := family_differentiable.hasFDerivAt
  have hbase : base + (0 : ℂ) • (Pi.single k (1 : ℂ) : Fin 4 → ℂ) = base := by simp
  rw [← hbase] at hF
  have he := hF.comp_hasDerivAt 0 hc
  simpa only [hbase] using he.unique (family_line_hasDerivAt k)

theorem family_fderiv (x : Fin 4 → ℂ) :
    fderiv ℂ (fun z : Fin 4 → ℂ => (family z).coordinates) base x = parameterLift x := by
  have hx : x = ∑ i : Fin 4, x i • (Pi.single i (1 : ℂ) : Fin 4 → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, apply_ite]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, family_fderiv_basis]
  rfl

end KempfNess.MIMOFrame
