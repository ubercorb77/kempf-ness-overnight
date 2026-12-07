import KempfNess.SISOFrameTangents

/-! Distinct poles and nonzero residues give a genuine local quotient chart with smooth inverse and its actual coordinate derivative. -/

namespace KempfNess.SISOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

def parameterDomain (n : ℕ) : Set ((Fin n ⊕ Fin n) → ℂ) :=
  {z | Function.Injective (fun i => z (Sum.inl i)) ∧ ∀ i, z (Sum.inr i) ≠ 0}

theorem parameterSimple_isOpen (n : ℕ) :
    IsOpen {z : (Fin n ⊕ Fin n) → ℂ | Function.Injective (fun i => z (Sum.inl i))} := by
  have he : {z : (Fin n ⊕ Fin n) → ℂ | Function.Injective (fun i => z (Sum.inl i))} =
      ⋂ i : Fin n, ⋂ j : Fin n,
        {z : (Fin n ⊕ Fin n) → ℂ | i = j ∨ z (Sum.inl i) ≠ z (Sum.inl j)} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h i j
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr (fun h' => hij (h h'))
    · intro h i j hij
      exact (h i j).resolve_right (not_not.mpr hij)
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, false_or]
    exact isOpen_ne_fun (continuous_apply (Sum.inl i)) (continuous_apply (Sum.inl j))

theorem parameterDomain_isOpen (n : ℕ) : IsOpen (parameterDomain n) := by
  have hr : IsOpen {z : (Fin n ⊕ Fin n) → ℂ | ∀ i, z (Sum.inr i) ≠ 0} := by
    have he : {z : (Fin n ⊕ Fin n) → ℂ | ∀ i, z (Sum.inr i) ≠ 0} =
        ⋂ i : Fin n, {z : (Fin n ⊕ Fin n) → ℂ | z (Sum.inr i) ≠ 0} := by
      ext z
      simp
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_ne_fun (continuous_apply (Sum.inr i)) continuous_const
  exact (parameterSimple_isOpen n).inter hr

noncomputable def familyPoint {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (z : (Fin n ⊕ Fin n) → ℂ) (hz : z ∈ parameterDomain n) : MinimalLocus n 1 1 :=
  ⟨(family g z).coordinates,
    minimal_gauge _ (SISOGram.canonical_minimal _ _ hz.1 hz.2) g⟩

noncomputable def coordinateFunction {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ((Fin n ⊕ Fin n) → ℂ) → TransferModel n 1 1 :=
  quotientCoordinates (sourcePoint g l r hl hr) ∘ fun z => (family g z).coordinates

theorem coordinateFunction_contDiffAt {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ContDiffAt ℂ ⊤ (coordinateFunction g l r hl hr) (point l r) := by
  have h := quotientCoordinates_contDiffAt (sourcePoint g l r hl hr)
  have hb : (family g (point l r)).coordinates = (sourcePoint g l r hl hr).val := rfl
  rw [← hb] at h
  exact h.comp (point l r) (family_contDiff g).contDiffAt

theorem coordinateFunction_hasFDerivAt {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    HasFDerivAt (coordinateFunction g l r hl hr)
      (parameterMap g l r hl hr).toContinuousLinearMap (point l r) := by
  have h := quotientCoordinates_hasFDerivAt (sourcePoint g l r hl hr)
  have hb : (family g (point l r)).coordinates = (sourcePoint g l r hl hr).val := rfl
  rw [← hb] at h
  have he := h.comp (point l r)
    ((family_contDiff g).differentiable (by simp)).differentiableAt.hasFDerivAt
  convert he using 1
  apply ContinuousLinearMap.ext
  intro x
  exact (congrArg (quotientDerivative (sourcePoint g l r hl hr)) (family_fderiv g l r x)).symm

theorem exists_pole_residue_quotient_chart {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ∃ e : PartialHomeomorph ((Fin n ⊕ Fin n) → ℂ) (TransferQuotient n 1 1),
      point l r ∈ e.source ∧ e.source ⊆ parameterDomain n ∧
      (∀ z ∈ e.source, ∀ hz : z ∈ parameterDomain n,
        e z = transferQuotientMk (familyPoint g z hz)) ∧
      ContMDiffOn (𝓘(ℂ, (Fin n ⊕ Fin n) → ℂ)) (𝓘(ℂ, TransferModel n 1 1)) ⊤ e e.source ∧
      ContMDiffOn (𝓘(ℂ, TransferModel n 1 1)) (𝓘(ℂ, (Fin n ⊕ Fin n) → ℂ)) ⊤ e.symm e.target ∧
      HasFDerivAt (fun z => chartAt (TransferModel n 1 1)
        (transferQuotientMk (sourcePoint g l r hl hr)) (e z))
        (parameterMap g l r hl hr).toContinuousLinearMap (point l r) := by
  let v := sourcePoint g l r hl hr
  let q := transferQuotientMk v
  let c := chartAt (TransferModel n 1 1) q
  let U : Set (Ambient n 1 1) := Subtype.val '' (transferQuotientMk ⁻¹' c.source)
  have hU : IsOpen U := (isOpen_minimal_coordinates n 1 1).isOpenMap_subtype_val _
    (c.open_source.preimage (transferQuotientMk_isOpenQuotientMap n 1 1).continuous)
  have hbU : (family g (point l r)).coordinates ∈ U :=
    ⟨v, mem_chart_source (TransferModel n 1 1) q, rfl⟩
  have hnU : {z : (Fin n ⊕ Fin n) → ℂ | (family g z).coordinates ∈ U} ∈ 𝓝 (point l r) :=
    (family_contDiff g).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hbU)
  have hnz : parameterDomain n ∈ 𝓝 (point l r) :=
    (parameterDomain_isOpen n).mem_nhds ⟨hl,hr⟩
  obtain ⟨s, hsub, hs, hbs⟩ := mem_nhds_iff.mp (Filter.inter_mem hnz hnU)
  let d : ((Fin n ⊕ Fin n) → ℂ) ≃L[ℂ] TransferModel n 1 1 :=
    (LinearEquiv.ofBijective (parameterMap g l r hl hr)
      (parameterMap_bijective g l r hl hr)).toContinuousLinearEquiv
  have hd : HasFDerivAt (coordinateFunction g l r hl hr)
      (d : ((Fin n ⊕ Fin n) → ℂ) →L[ℂ] TransferModel n 1 1) (point l r) :=
    coordinateFunction_hasFDerivAt g l r hl hr
  obtain ⟨e₀, hb₀, hsource, he₀, hf, hi⟩ := exists_complex_local_coordinate_chart
    (coordinateFunction g l r hl hr) (point l r) (coordinateFunction_contDiffAt g l r hl hr)
    d hd s hs hbs
  have hvalue : e₀ (point l r) = c q := by
    rw [he₀]
    change quotientCoordinates v v.val = c q
    exact (quotientCoordinates_eq_chart v v (quotientCoordinates_frame v)).symm
  let e := e₀.trans c.symm
  have hemem : point l r ∈ e.source := by
    refine ⟨hb₀, ?_⟩
    change e₀ (point l r) ∈ c.target
    rw [hvalue]
    exact c.map_source (mem_chart_source (TransferModel n 1 1) q)
  refine ⟨e, hemem, fun z hz => (hsub (hsource hz.1)).1, ?_, ?_, ?_, ?_⟩
  · intro z hz hzn
    obtain ⟨w, hw, hwval⟩ := (hsub (hsource hz.1)).2
    have hweq : w = familyPoint g z hzn := Subtype.ext hwval
    rw [hweq] at hw
    have hdet : ((minimalRealization (familyPoint g z hzn)).reachFrame
        (quotientFramedPoint q).1).det ≠ 0 := by
      apply (transferQuotientMk_mem_frameDomain_iff _ _).mp
      change transferQuotientMk (familyPoint g z hzn) ∈
        (quotientChart (quotientFramedPoint q).1 (quotientFramedPoint q).2).source at hw
      obtain ⟨u, _, hu⟩ := hw
      exact ⟨u, hu⟩
    change c.symm (e₀ z) = _
    rw [he₀]
    change c.symm (quotientCoordinates v (family g z).coordinates) = _
    exact (congrArg c.symm (quotientCoordinates_eq_chart v (familyPoint g z hzn) hdet).symm).trans
      (c.left_inv hw)
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, TransferModel n 1 1)) (n := ⊤)).comp
      (hf.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  · exact hi.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓘(ℂ, TransferModel n 1 1)) (n := ⊤)).mono
        (fun _ hz => hz.1)) (fun _ hz => hz.2)

  · have heq : (fun z => c (e z)) =ᶠ[𝓝 (point l r)] coordinateFunction g l r hl hr := by
      filter_upwards [e.open_source.mem_nhds hemem] with z hz
      change c (c.symm (e₀ z)) = coordinateFunction g l r hl hr z
      exact (c.right_inv (show e₀ z ∈ c.target from hz.2)).trans (congrFun he₀ z)
    exact (coordinateFunction_hasFDerivAt g l r hl hr).congr_of_eventuallyEq heq

end KempfNess.SISOFrame
