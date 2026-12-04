import KempfNess.ReachFrameDerivative
import KempfNess.FrameNormalization

/-!
# Complex local defining charts for identity-frame slices

The actual frame map is a complex submersion at an identity frame. Its local
coordinates are restricted to minimal realizations with invertible frame and
have complex smooth inverses. Every slice uses the fixed complex model of
dimension n(m+p). Transfer fibers meet a slice at most once by the previously
proved realization theorem; quotient topology and chart descent are separate.
-/

namespace KempfNess

open scoped Topology Matrix.Norms.Elementwise

theorem complexSmoothPartialHomeomorph_restrict
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : PartialHomeomorph E F) (he : ContDiff ℂ ⊤ e) (a : E)
    (ha : a ∈ e.source) (e₀ : E ≃L[ℂ] F) (hd : HasFDerivAt e (e₀ : E →L[ℂ] F) a)
    (s : Set E) (hs : IsOpen s) (has : a ∈ s) :
    ∃ e' : PartialHomeomorph E F,
      a ∈ e'.source ∧ e'.source ⊆ s ∧
      (e' : E → F) = e ∧ ContDiff ℂ ⊤ e' ∧ ContDiffOn ℂ ⊤ e'.symm e'.target := by
  have hmem : {x : E | ∃ f' : E ≃L[ℂ] F,
      (f' : E →L[ℂ] F) = fderiv ℂ e x} ∈ 𝓝 a := by
    have he₀ := e₀.nhds
    rw [← hd.fderiv] at he₀
    exact (he.continuous_fderiv (by simp)).continuousAt.preimage_mem_nhds he₀
  obtain ⟨U, hU, hu, haU⟩ := mem_nhds_iff.mp (Filter.inter_mem (hs.mem_nhds has) hmem)
  let e' := e.restrOpen U hu
  refine ⟨e', ⟨ha, haU⟩, ?_, rfl, he, ?_⟩
  · intro x hx
    exact (hU hx.2).1
  · intro y hy
    have hx : e'.symm y ∈ e'.source := e'.map_target hy
    obtain ⟨f', hf'⟩ := (hU hx.2).2
    have hd' : HasFDerivAt e' (f' : E →L[ℂ] F) (e'.symm y) := by
      change HasFDerivAt e (f' : E →L[ℂ] F) (e'.symm y)
      rw [hf']
      exact (he.differentiable (by simp) _).hasFDerivAt
    exact (e'.contDiffAt_symm hy hd' he.contDiffAt).contDiffWithinAt

namespace Realization

noncomputable def reachFrameChart {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    PartialHomeomorph (Ambient n m p)
      (Matrix (Fin n) (Fin n) ℂ × LinearMap.ker (v.reachFrameDerivative c)) :=
  (reachFrame_hasStrictFDerivAt v c).implicitToPartialHomeomorph
    (reachFrameCoordinates c) (v.reachFrameDerivative c) (reachFrameDerivative_range v c hc)

noncomputable def reachFrameChartData {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    ImplicitFunctionData ℂ (Ambient n m p) (Matrix (Fin n) (Fin n) ℂ)
      (LinearMap.ker (v.reachFrameDerivative c)) :=
  (reachFrame_hasStrictFDerivAt v c).implicitFunctionDataOfComplemented
    (reachFrameCoordinates c) (v.reachFrameDerivative c) (reachFrameDerivative_range v c hc)
    (v.reachFrameDerivative c).ker_closedComplemented_of_finiteDimensional_range

theorem reachFrameChart_fst {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) (x : Ambient n m p) :
    (v.reachFrameChart c hc x).1 = reachFrameCoordinates c x := rfl

theorem reachFrameChart_self {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    v.reachFrameChart c hc v.coordinates = (1, 0) := by
  have h := (reachFrame_hasStrictFDerivAt v c).implicitToPartialHomeomorph_self
    (reachFrameDerivative_range v c hc)
  change v.reachFrameChart c hc v.coordinates = (v.reachFrame c, 0) at h
  simpa only [hc] using h

theorem reachFrameChart_mem_source {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    v.coordinates ∈ (v.reachFrameChart c hc).source :=
  (reachFrame_hasStrictFDerivAt v c).mem_implicitToPartialHomeomorph_source
    (reachFrameDerivative_range v c hc)

theorem reachFrameChart_contDiff {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    ContDiff ℂ ⊤ (v.reachFrameChart c hc) := by
  change ContDiff ℂ ⊤ (fun x : Ambient n m p =>
    (reachFrameCoordinates c x,
      Classical.choose (v.reachFrameDerivative c).ker_closedComplemented_of_finiteDimensional_range
        (x - v.coordinates)))
  let P := Classical.choose
    (v.reachFrameDerivative c).ker_closedComplemented_of_finiteDimensional_range
  exact (reachFrameCoordinates_contDiff c).prodMk
    (P.contDiff.comp (contDiff_id.sub contDiff_const))

theorem reachFrameChart_hasFDerivAt_equiv {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    ∃ e : Ambient n m p ≃L[ℂ]
        (Matrix (Fin n) (Fin n) ℂ × LinearMap.ker (v.reachFrameDerivative c)),
      HasFDerivAt (v.reachFrameChart c hc) (e : Ambient n m p →L[ℂ]
        (Matrix (Fin n) (Fin n) ℂ × LinearMap.ker (v.reachFrameDerivative c))) v.coordinates := by
  let d := v.reachFrameChartData c hc
  refine ⟨d.leftDeriv.equivProdOfSurjectiveOfIsCompl d.rightDeriv d.left_range
    d.right_range d.isCompl_ker, ?_⟩
  exact d.hasStrictFDerivAt.hasFDerivAt

theorem exists_complex_minimal_frameChart {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    ∃ e : PartialHomeomorph (Ambient n m p)
        (Matrix (Fin n) (Fin n) ℂ × LinearMap.ker (v.reachFrameDerivative c)),
      v.coordinates ∈ e.source ∧ e v.coordinates = (1, 0) ∧
      (∀ x ∈ e.source, ((coordinateEquiv n m p).symm x).Minimal ∧
        (reachFrameCoordinates c x).det ≠ 0) ∧
      (∀ x, (e x).1 = reachFrameCoordinates c x) ∧
      ContDiff ℂ ⊤ e ∧ ContDiffOn ℂ ⊤ e.symm e.target := by
  obtain ⟨e₀, hd⟩ := reachFrameChart_hasFDerivAt_equiv v c hc
  have hs : IsOpen {x : Ambient n m p | ((coordinateEquiv n m p).symm x).Minimal ∧
      (reachFrameCoordinates c x).det ≠ 0} :=
    (isOpen_minimal_coordinates n m p).inter
      (isOpen_ne.preimage (continuous_reachFrame_coordinates n m p c).matrix_det)
  obtain ⟨e, ha, hsource, he, hf, hi⟩ := complexSmoothPartialHomeomorph_restrict
    (v.reachFrameChart c hc) (reachFrameChart_contDiff v c hc) v.coordinates
    (reachFrameChart_mem_source v c hc) e₀ hd _ hs
    (show ((coordinateEquiv n m p).symm v.coordinates).Minimal ∧
      (reachFrameCoordinates c v.coordinates).det ≠ 0 from
        ⟨hv, by change (v.reachFrame c).det ≠ 0; rw [hc, Matrix.det_one]; exact one_ne_zero⟩)
  refine ⟨e, ha, ?_, fun x hx => hsource hx, ?_, hf, hi⟩
  · rw [he]
    exact reachFrameChart_self v c hc
  · intro x
    rw [he]
    exact reachFrameChart_fst v c hc x

abbrev TransferModel (n m p : ℕ) := Fin (n * (m + p)) → ℂ

theorem transferModel_finrank (n m p : ℕ) :
    Module.finrank ℂ (TransferModel n m p) = n * (m + p) := by simp [TransferModel]

noncomputable def frameModelEquiv {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    LinearMap.ker (v.reachFrameDerivative c) ≃L[ℂ] TransferModel n m p :=
  (LinearEquiv.ofFinrankEq (R := ℂ) (LinearMap.ker (v.reachFrameDerivative c))
    (TransferModel n m p) ((reachFrameDerivative_kernel_finrank v c hc).trans
      (transferModel_finrank n m p).symm)).toContinuousLinearEquiv

theorem exists_complex_frame_model_chart {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    ∃ e : PartialHomeomorph (Ambient n m p)
        (Matrix (Fin n) (Fin n) ℂ × TransferModel n m p),
      v.coordinates ∈ e.source ∧ e v.coordinates = (1, 0) ∧
      (∀ x ∈ e.source, ((coordinateEquiv n m p).symm x).Minimal ∧
        (reachFrameCoordinates c x).det ≠ 0) ∧
      (∀ x, (e x).1 = reachFrameCoordinates c x) ∧
      ContDiff ℂ ⊤ e ∧ ContDiffOn ℂ ⊤ e.symm e.target := by
  obtain ⟨e, ha, he, hs, hF, hf, hi⟩ := exists_complex_minimal_frameChart v hv c hc
  let k := (ContinuousLinearEquiv.refl ℂ (Matrix (Fin n) (Fin n) ℂ)).prodCongr
    (v.frameModelEquiv c hc)
  let e' := e.transHomeomorph k.toHomeomorph
  refine ⟨e', ha, ?_, hs, ?_, k.contDiff.comp hf, ?_⟩
  · change k (e v.coordinates) = (1, 0)
    rw [he]
    change (1, v.frameModelEquiv c hc 0) = (1, 0)
    rw [map_zero]
  · intro x
    exact hF x
  · exact hi.comp k.symm.contDiff.contDiffOn (fun _ hx => hx)

end Realization
end KempfNess
