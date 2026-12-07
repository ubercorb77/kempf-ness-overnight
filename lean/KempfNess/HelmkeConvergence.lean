import KempfNess.HelmkeExistence

/-! A uniform native inverse-Gram bound and exponential moment decay give an integrable velocity and a balanced limit. -/

namespace KempfNess.HelmkeFlow

open Matrix Realization Filter MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

noncomputable def stateEncoding (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] (StateIndex n → ℂ) :=
  ({ toFun := stateVector
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (StateIndex n → ℂ)).toContinuousLinearMap

noncomputable def coefficientOperator (n m p : ℕ) :
    Matrix (RealizationIndex n m p) (StateIndex n) ℂ →L[ℂ]
      ((StateIndex n → ℂ) →L[ℂ] (RealizationIndex n m p → ℂ)) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

noncomputable def momentLift {n m p : ℕ} (x : Ambient n m p) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Ambient n m p :=
  let T := ((coordinateEquiv n m p).symm x).orbitMatrix
  (vectorCoordinatesEquiv n m p).symm.toContinuousLinearMap.comp
    ((coefficientOperator n m p (T * (Tᴴ*T)⁻¹)).comp (stateEncoding n))

theorem momentLift_native {n m p : ℕ} (v : Realization n m p) (hv : v.Controllable)
    (H : Matrix (Fin n) (Fin n) ℂ) :
    momentLift v.coordinates H = (v.orbitTangent ((v.orbitOperatorEquiv hv).symm H)).coordinates := by
  apply (vectorCoordinatesEquiv n m p).injective
  change (ofVector ((v.orbitMatrix * (v.orbitMatrixᴴ*v.orbitMatrix)⁻¹) *ᵥ stateVector H)).vector = _
  rw [vector_ofVector,←Matrix.mulVec_mulVec,orbitMatrix_inverse_mulVec v hv,
    orbitMatrix_mulVec,stateMatrix_stateVector]
  rfl

theorem field_eq_neg_lift {n m p : ℕ} (v : Realization n m p) (hv : v.Controllable) :
    field v.coordinates = -(momentLift v.coordinates v.moment) := by
  rw [field_eq v hv]
  change (v.orbitTangent ((v.orbitOperatorEquiv hv).symm (-v.moment))).coordinates = _
  rw [←momentLift_native v hv (-v.moment),map_neg]

theorem momentLift_continuousOn (n m p : ℕ) :
    ContinuousOn (@momentLift n m p)
      {x | ((coordinateEquiv n m p).symm x).Controllable} := by
  let T : Ambient n m p → Matrix (RealizationIndex n m p) (StateIndex n) ℂ :=
    fun x => ((coordinateEquiv n m p).symm x).orbitMatrix
  let G : Ambient n m p → Matrix (StateIndex n) (StateIndex n) ℂ := fun x => (T x)ᴴ*T x
  have hT : Continuous T := (orbitMatrix_coordinates_contDiff n m p).continuous
  have hG : Continuous G := hT.matrix_conjTranspose.matrix_mul hT
  have hi : ContinuousOn (fun x => (G x)⁻¹)
      {x | ((coordinateEquiv n m p).symm x).Controllable} := by
    intro x hx
    have hn : (G x).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (orbitMatrix_gram_posDef ((coordinateEquiv n m p).symm x) hx).isUnit)
    have hinv : ContinuousAt Inv.inv (G x) := continuousAt_matrix_inv (G x) (by
      change ContinuousAt (fun z : ℂ => Ring.inverse z) (G x).det
      simp only [Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hn)
    exact (hinv.comp hG.continuousAt).continuousWithinAt
  have hmul : Continuous (fun z : Matrix (RealizationIndex n m p) (StateIndex n) ℂ ×
      Matrix (StateIndex n) (StateIndex n) ℂ => z.1*z.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hQ := hmul.comp_continuousOn (hT.continuousOn.prodMk hi)
  have hcoef := (coefficientOperator n m p).continuous.comp_continuousOn hQ
  exact continuousOn_const.clm_comp (hcoef.clm_comp continuousOn_const)

theorem field_bound_on_invariantSet {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ invariantSet v,
      ‖field x‖ ≤ C*‖((coordinateEquiv n m p).symm x).moment‖ := by
  have hc := (momentLift_continuousOn n m p).mono
    (fun x hx => (invariantSet_minimal v hv hx).1)
  obtain ⟨C,hC⟩ := (invariantSet_compact v hv).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  have he : field x = -(momentLift x ((coordinateEquiv n m p).symm x).moment) :=
    field_eq_neg_lift ((coordinateEquiv n m p).symm x) (invariantSet_minimal v hv hx).1
  rw [he,norm_neg]
  exact ((momentLift x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _))

theorem solution_energy_antitone {n m p : ℕ} {v : ℝ → Realization n m p}
    (h : IsSolutionOn v (Set.Ici 0)) : AntitoneOn (fun t => (v t).energy) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (solution_energy_derivative h ht).continuousAt.continuousWithinAt)
  · intro t ht
    exact (solution_energy_derivative h (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(solution_energy_derivative h (interior_subset ht)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (energy_nonneg _)

theorem solution_invariantSet {n m p : ℕ} {v : ℝ → Realization n m p}
    (h : IsSolutionOn v (Set.Ici 0)) (hv : (v 0).Minimal) (t : ℝ) (ht : 0 ≤ t) :
    (v t).coordinates ∈ invariantSet (v 0) := by
  refine ⟨(mem_orbitSet_iff_markov_eq (v 0) (v t) hv).mpr ?_,?_⟩
  · exact fun k => solution_markov_eq h (convex_Ici 0) 0 t (by simp) ht k
  · exact solution_energy_antitone h (by simp) ht ht

theorem solution_moment_tendsto_zero {n m p : ℕ} {v : ℝ → Realization n m p}
    (h : IsSolutionOn v (Set.Ici 0)) :
    Tendsto (fun t => (v t).moment) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    simpa only [neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hs := he.smul_const (v 0).moment
  simp only [zero_smul] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [sub_zero] using (solution_moment_exp h (convex_Ici 0) 0 t (by simp) ht).symm

theorem solution_converges {n m p : ℕ} {v : ℝ → Realization n m p}
    (h : IsSolutionOn v (Set.Ici 0)) (hv : (v 0).Minimal) :
    ∃ b : Realization n m p, b.Minimal ∧ b.MomentZero ∧
      b.coordinates ∈ orbitSet (v 0) ∧
      Tendsto (fun t => (v t).coordinates) atTop (𝓝 b.coordinates) := by
  obtain ⟨C,hC,hbound⟩ := field_bound_on_invariantSet (v 0) hv
  have hc : ContinuousOn (fun t => field (v t).coordinates) (Set.Ioi 0) := by
    intro t ht
    have ht' : t ∈ Set.Ici 0 := le_of_lt (show 0 < t from ht)
    exact (field_contDiffAt (v t) (h t ht').1).continuousAt.comp_continuousWithinAt
      (f := fun s : ℝ => (v s).coordinates) (h t ht').2.continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun t => field (v t).coordinates) (Set.Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
      (C*‖(v 0).moment‖)).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : t ∈ Set.Ici 0 := le_of_lt (show 0 < t from ht)
    have hb := hbound (v t).coordinates (solution_invariantSet h hv t ht')
    change ‖field (v t).coordinates‖ ≤ C*‖(v t).moment‖ at hb
    rw [solution_moment_exp h (convex_Ici 0) 0 t (by simp) ht',sub_zero,norm_smul,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hb
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hb
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t (ht : t ∈ Set.Ioi 0) => (h t (le_of_lt (show 0 < t from ht))).2) hint
  let b := (coordinateEquiv n m p).symm (limUnder atTop (fun t => (v t).coordinates))
  have hbK : b.coordinates ∈ invariantSet (v 0) := by
    apply (invariantSet_compact (v 0) hv).isClosed.mem_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact solution_invariantSet h hv t ht
  refine ⟨b,invariantSet_minimal (v 0) hv hbK,?_,hbK.1,hlim⟩
  exact tendsto_nhds_unique
    ((momentCoordinates_contDiff n m p).continuous.continuousAt.tendsto.comp hlim)
    (solution_moment_tendsto_zero h)

theorem global_balancing {n m p : ℕ} (v₀ : Realization n m p) (hv₀ : v₀.Minimal) :
    ∃ (v : ℝ → Realization n m p) (b : Realization n m p),
      v 0 = v₀ ∧ IsSolutionOn v (Set.Ici 0) ∧ b.Minimal ∧ b.MomentZero ∧
      b.coordinates ∈ orbitSet v₀ ∧
      Tendsto (fun t => (v t).coordinates) atTop (𝓝 b.coordinates) := by
  obtain ⟨v,hv0,hv,_⟩ := global_solution v₀ hv₀
  obtain ⟨b,hbm,hbz,hbo,hlim⟩ := solution_converges hv (hv0.symm ▸ hv₀)
  exact ⟨v,b,hv0,hv,hbm,hbz,hv0 ▸ hbo,hlim⟩

end KempfNess.HelmkeFlow
