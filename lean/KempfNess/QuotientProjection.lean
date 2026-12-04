import KempfNess.QuotientManifold

/-!
# Smooth projection from realizations to the gauge quotient

Every complex smooth family of minimal realization coordinates projects
complex smoothly to the quotient. This applies to the inherited open
manifold of minimal realizations and to each identity-frame slice.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem quotientChart_minimal_apply {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (w : FramedLocus n m p c) (v : MinimalLocus n m p)
    (hv : ((minimalRealization v).reachFrame c).det ≠ 0) :
    quotientChart c w (transferQuotientMk v) =
      (framedAmbientChart c w (frameNormalizeCoordinates c v.val)).2 := by
  rw [← framedProjection_normalize c ⟨v, hv⟩, quotientChart_project, framedChart_apply]
  rfl

theorem contMDiff_quotient_of_coordinates {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    (I : ModelWithCorners ℂ E H) [TopologicalSpace M] [ChartedSpace H M]
    {n m p : ℕ} (f : M → MinimalLocus n m p)
    (hf : ContMDiff I (𝓘(ℂ, Ambient n m p)) ⊤ (fun x => (f x).val)) :
    ContMDiff I (𝓘(ℂ, TransferModel n m p)) ⊤ (fun x => transferQuotientMk (f x)) := by
  intro x
  apply contMDiffAt_iff_target.mpr
  refine ⟨(transferQuotientMk_isOpenQuotientMap n m p).continuous.continuousAt.comp
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt), ?_⟩
  let u := quotientFramedPoint (transferQuotientMk (f x))
  have hu : framedProjection u.1 u.2 = transferQuotientMk (f x) :=
    quotientFramedPoint_spec _
  have hd : ((minimalRealization (f x)).reachFrame u.1).det ≠ 0 :=
    (transferQuotientMk_mem_frameDomain_iff u.1 (f x)).mp ⟨u.2, hu⟩
  have hnorm : ContMDiffAt (𝓘(ℂ, Ambient n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
      (frameNormalizeCoordinates u.1) (f x).val :=
    (frameNormalizeCoordinates_contDiffAt u.1 (f x).val hd).contMDiffAt
  have hn : ContMDiffAt I (𝓘(ℂ, Ambient n m p)) ⊤
      (fun y => frameNormalizeCoordinates u.1 (f y).val) x :=
    hnorm.comp (f := fun y => (f y).val) x (hf x)
  have hc : ContMDiffAt I (𝓘(ℂ, TransferModel n m p)) ⊤
      (fun y => (framedAmbientChart u.1 u.2 (frameNormalizeCoordinates u.1 (f y).val)).2) x :=
    (framedAmbientChart_spec u.1 u.2).2.2.2.2.1.snd.contMDiff.contMDiffAt.comp x hn
  simp only [mfld_simps, quotient_chartAt, Function.comp_def]
  apply hc.congr_of_eventuallyEq
  have he := ((continuous_reachFrame_coordinates n m p u.1).matrix_det.continuousAt.comp
    (hf x).continuousAt).eventually_ne hd
  filter_upwards [he] with y hy
  exact quotientChart_minimal_apply u.1 u.2 (f y) hy

def minimalOpenSet (n m p : ℕ) : TopologicalSpace.Opens (Ambient n m p) :=
  ⟨{x | ((coordinateEquiv n m p).symm x).Minimal}, isOpen_minimal_coordinates n m p⟩

noncomputable def minimalLocusChartedSpace (n m p : ℕ) :
    ChartedSpace (Ambient n m p) (MinimalLocus n m p) :=
  inferInstanceAs (ChartedSpace (Ambient n m p) (minimalOpenSet n m p))

attribute [instance] minimalLocusChartedSpace

theorem minimalLocus_isManifold (n m p : ℕ) :
    IsManifold (𝓘(ℂ, Ambient n m p)) ⊤ (MinimalLocus n m p) :=
  inferInstanceAs (IsManifold (𝓘(ℂ, Ambient n m p)) ⊤ (minimalOpenSet n m p))

attribute [instance] minimalLocus_isManifold

theorem minimalLocus_inclusion_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℂ, Ambient n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
      (Subtype.val : MinimalLocus n m p → Ambient n m p) :=
  contMDiff_subtype_val (U := minimalOpenSet n m p)

theorem transferQuotientMk_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℂ, Ambient n m p)) (𝓘(ℂ, TransferModel n m p)) ⊤
      (@transferQuotientMk n m p) :=
  contMDiff_quotient_of_coordinates (𝓘(ℂ, Ambient n m p)) id
    (minimalLocus_inclusion_contMDiff n m p)

theorem framedProjection_contMDiff {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContMDiff (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, TransferModel n m p)) ⊤
      (framedProjection (p := p) c) :=
  contMDiff_quotient_of_coordinates (𝓘(ℂ, TransferModel n m p)) (framedMinimal c)
    (framed_inclusion_contMDiff n m p c)

end KempfNess.Realization
