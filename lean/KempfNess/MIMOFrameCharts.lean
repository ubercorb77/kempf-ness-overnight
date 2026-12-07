import KempfNess.MIMOFrameTangents

/-! The residue-entry family defines an actual smooth local chart on the minimal realization quotient. -/

namespace KempfNess.MIMOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def familyPoint (z : Fin 4 → ℂ) (hz : z 1 ≠ 0) : MinimalLocus 1 2 2 :=
  ⟨(family z).coordinates, family_minimal z hz⟩

noncomputable def coordinateFunction : (Fin 4 → ℂ) → TransferModel 1 2 2 :=
  quotientCoordinates (balancedToMinimal balancedPoint) ∘ fun z => (family z).coordinates

theorem coordinateFunction_contDiffAt : ContDiffAt ℂ ⊤ coordinateFunction base := by
  have h := quotientCoordinates_contDiffAt (balancedToMinimal balancedPoint)
  have hb : (family base).coordinates = (balancedToMinimal balancedPoint).val := by
    rw [family_base]
    rfl
  rw [← hb] at h
  exact h.comp base family_contDiffAt

theorem coordinateFunction_hasFDerivAt :
    HasFDerivAt coordinateFunction parameterMap.toContinuousLinearMap base := by
  have h := quotientCoordinates_hasFDerivAt (balancedToMinimal balancedPoint)
  have hb : (family base).coordinates = (balancedToMinimal balancedPoint).val := by
    rw [family_base]
    rfl
  rw [← hb] at h
  have he := h.comp base family_differentiable.hasFDerivAt
  convert he using 1
  apply ContinuousLinearMap.ext
  intro x
  exact (congrArg (quotientDerivative (balancedToMinimal balancedPoint)) (family_fderiv x)).symm

theorem exists_residue_quotient_chart :
    ∃ e : PartialHomeomorph (Fin 4 → ℂ) (TransferQuotient 1 2 2),
      base ∈ e.source ∧ (∀ z ∈ e.source, z 1 ≠ 0) ∧
      (∀ z ∈ e.source, ∀ hz : z 1 ≠ 0, e z = transferQuotientMk (familyPoint z hz)) ∧
      ContMDiffOn (𝓘(ℂ, Fin 4 → ℂ)) (𝓘(ℂ, TransferModel 1 2 2)) ⊤ e e.source ∧
      ContMDiffOn (𝓘(ℂ, TransferModel 1 2 2)) (𝓘(ℂ, Fin 4 → ℂ)) ⊤ e.symm e.target := by
  let v := balancedToMinimal balancedPoint
  let q := transferQuotientMk v
  let c := chartAt (TransferModel 1 2 2) q
  let U : Set (Ambient 1 2 2) := Subtype.val '' (transferQuotientMk ⁻¹' c.source)
  have hU : IsOpen U := (isOpen_minimal_coordinates 1 2 2).isOpenMap_subtype_val _
    (c.open_source.preimage (transferQuotientMk_isOpenQuotientMap 1 2 2).continuous)
  have hbU : (family base).coordinates ∈ U := by
    refine ⟨v, mem_chart_source (TransferModel 1 2 2) q, ?_⟩
    rw [family_base]
    rfl
  have hnU : {z : Fin 4 → ℂ | (family z).coordinates ∈ U} ∈ 𝓝 base :=
    family_contDiffAt.continuousAt.preimage_mem_nhds (hU.mem_nhds hbU)
  have hnz : {z : Fin 4 → ℂ | z 1 ≠ 0} ∈ 𝓝 base :=
    (continuous_apply 1).continuousAt.eventually_ne (by norm_num [base])
  obtain ⟨s, hsub, hs, hbs⟩ := mem_nhds_iff.mp (Filter.inter_mem hnz hnU)
  let d : (Fin 4 → ℂ) ≃L[ℂ] TransferModel 1 2 2 :=
    (LinearEquiv.ofBijective parameterMap parameterMap_bijective).toContinuousLinearEquiv
  have hd : HasFDerivAt coordinateFunction (d : (Fin 4 → ℂ) →L[ℂ] TransferModel 1 2 2) base :=
    coordinateFunction_hasFDerivAt
  obtain ⟨e₀, hb₀, hsource, he₀, hf, hi⟩ := exists_complex_local_coordinate_chart
    coordinateFunction base coordinateFunction_contDiffAt d hd s hs hbs
  have hvalue : e₀ base = c q := by
    rw [he₀]
    change quotientCoordinates v (family base).coordinates = c q
    rw [family_base]
    exact (quotientCoordinates_eq_chart v v (quotientCoordinates_frame v)).symm
  let e := e₀.trans c.symm
  have hemem : base ∈ e.source := by
    refine ⟨hb₀, ?_⟩
    change e₀ base ∈ c.target
    rw [hvalue]
    exact c.map_source (mem_chart_source (TransferModel 1 2 2) q)
  refine ⟨e, hemem, fun z hz => (hsub (hsource hz.1)).1, ?_, ?_, ?_⟩
  · intro z hz hzn
    obtain ⟨w, hw, hwval⟩ := (hsub (hsource hz.1)).2
    have hweq : w = familyPoint z hzn := Subtype.ext hwval
    rw [hweq] at hw
    have hdet : ((minimalRealization (familyPoint z hzn)).reachFrame
        (quotientFramedPoint q).1).det ≠ 0 := by
      apply (transferQuotientMk_mem_frameDomain_iff _ _).mp
      change transferQuotientMk (familyPoint z hzn) ∈
        (quotientChart (quotientFramedPoint q).1 (quotientFramedPoint q).2).source at hw
      obtain ⟨u, _, hu⟩ := hw
      exact ⟨u, hu⟩
    change c.symm (e₀ z) = _
    rw [he₀]
    change c.symm (quotientCoordinates v (family z).coordinates) = _
    exact (congrArg c.symm (quotientCoordinates_eq_chart v (familyPoint z hzn) hdet).symm).trans
      (c.left_inv hw)
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, TransferModel 1 2 2)) (n := ⊤)).comp
      (hf.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  · exact hi.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓘(ℂ, TransferModel 1 2 2)) (n := ⊤)).mono
        (fun _ hz => hz.1)) (fun _ hz => hz.2)

end KempfNess.MIMOFrame
