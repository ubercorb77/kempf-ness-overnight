import KempfNess.SpectralModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Complex local charts on the original transfer quotient
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem exists_complex_local_coordinate_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (a : E) (hf : ContDiffAt ℂ ⊤ f a)
    (d : E ≃L[ℂ] F) (hd : HasFDerivAt f (d : E →L[ℂ] F) a)
    (s : Set E) (hs : IsOpen s) (has : a ∈ s) :
    ∃ e : PartialHomeomorph E F,
      a ∈ e.source ∧ e.source ⊆ s ∧ (e : E → F) = f ∧
      ContDiffOn ℂ ⊤ e e.source ∧ ContDiffOn ℂ ⊤ e.symm e.target := by
  have hder : {x : E | ∃ d' : E ≃L[ℂ] F,
      (d' : E →L[ℂ] F) = fderiv ℂ f x} ∈ 𝓝 a := by
    have hn := d.nhds
    rw [← hd.fderiv] at hn
    exact (hf.fderiv_right (m := 0) (by simp)).continuousAt.preimage_mem_nhds hn
  have hsm : {x : E | ContDiffAt ℂ ⊤ f x} ∈ 𝓝 a := hf.eventually (by simp)
  obtain ⟨U, hU, hopen, haU⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hs.mem_nhds has) (Filter.inter_mem hsm hder))
  let e₀ := hf.toPartialHomeomorph f hd (by simp)
  let e := e₀.restrOpen U hopen
  have he : (e : E → F) = f := rfl
  refine ⟨e, ⟨hf.mem_toPartialHomeomorph_source hd (by simp), haU⟩,
    fun x hx => (hU hx.2).1, he, ?_, ?_⟩
  · intro x hx
    rw [he]
    have hfx : ContDiffAt ℂ ⊤ f x := (hU hx.2).2.1
    exact hfx.contDiffWithinAt
  · intro y hy
    have hx := e.map_target hy
    obtain ⟨d', hd'⟩ := (hU hx.2).2.2
    have hfx : ContDiffAt ℂ ⊤ f (e.symm y) := (hU hx.2).2.1
    apply (e.contDiffAt_symm hy (f₀' := d') ?_ ?_).contDiffWithinAt
    · rw [he, hd']
      exact (hfx.differentiableAt (by simp)).hasFDerivAt
    · rwa [he]

theorem spectralSimple_isOpen {n m p : ℕ} (pivot : Fin n → Fin m) :
    IsOpen {x : SpectralModel p pivot | Function.Injective x.1} := by
  have he : {x : SpectralModel p pivot | Function.Injective x.1} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x : SpectralModel p pivot | i = j ∨ x.1 i ≠ x.1 j} := by
    ext x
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
    exact isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply j).comp continuous_fst)

def spectralDomain {n m p : ℕ} (pivot : Fin n → Fin m) : Set (SpectralModel p pivot) :=
  {x | (spectralRealization pivot x).Minimal ∧ Function.Injective x.1}

theorem spectralDomain_isOpen {n m p : ℕ} (pivot : Fin n → Fin m) :
    IsOpen (spectralDomain (p := p) pivot) :=
  ((isOpen_minimal_coordinates n m p).preimage (spectralCoordinates_contDiff pivot).continuous).inter
    (spectralSimple_isOpen pivot)

noncomputable def spectralQuotientCoordinates {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (hx : (spectralRealization pivot x).Minimal) :
    SpectralModel p pivot → TransferModel n m p :=
  quotientCoordinates (spectralMinimalPoint pivot x hx) ∘ spectralCoordinates pivot

theorem spectralQuotientCoordinates_contDiffAt {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (hx : (spectralRealization pivot x).Minimal) :
    ContDiffAt ℂ ⊤ (spectralQuotientCoordinates pivot x hx) x :=
  (quotientCoordinates_contDiffAt (spectralMinimalPoint pivot x hx)).comp x
    (spectralCoordinates_contDiff pivot).contDiffAt

theorem spectralQuotientCoordinates_hasFDerivAt {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (hx : (spectralRealization pivot x).Minimal) :
    HasFDerivAt (spectralQuotientCoordinates pivot x hx)
      ((quotientDerivative (spectralMinimalPoint pivot x hx)).comp
        (spectralDirection pivot).toContinuousLinearMap) x :=
  (quotientCoordinates_hasFDerivAt (spectralMinimalPoint pivot x hx)).comp x
    (spectralCoordinates_hasFDerivAt pivot x)

theorem exists_spectral_local_coordinate_chart {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (hx : (spectralRealization pivot x).Minimal)
    (hl : Function.Injective x.1) :
    ∃ e : PartialHomeomorph (SpectralModel p pivot) (TransferModel n m p),
      x ∈ e.source ∧ e.source ⊆ spectralDomain pivot ∧
      (e : SpectralModel p pivot → TransferModel n m p) = spectralQuotientCoordinates pivot x hx ∧
      ContDiffOn ℂ ⊤ e e.source ∧ ContDiffOn ℂ ⊤ e.symm e.target := by
  let D := (quotientDerivative (spectralMinimalPoint pivot x hx)).comp
    (spectralDirection pivot).toContinuousLinearMap
  let d : SpectralModel p pivot ≃L[ℂ] TransferModel n m p :=
    (LinearEquiv.ofBijective D.toLinearMap
      (spectralQuotientDerivative_bijective pivot x hx hl)).toContinuousLinearEquiv
  have hd : HasFDerivAt (spectralQuotientCoordinates pivot x hx)
      (d : SpectralModel p pivot →L[ℂ] TransferModel n m p) x :=
    spectralQuotientCoordinates_hasFDerivAt pivot x hx
  exact exists_complex_local_coordinate_chart _ x
    (spectralQuotientCoordinates_contDiffAt pivot x hx) d hd _
    (spectralDomain_isOpen pivot) ⟨hx, hl⟩

theorem exists_spectral_quotient_chart {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (hx : (spectralRealization pivot x).Minimal)
    (hl : Function.Injective x.1) :
    ∃ e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p),
      x ∈ e.source ∧ e.source ⊆ spectralDomain pivot ∧
      (∀ y ∈ e.source, ∀ hy : (spectralRealization pivot y).Minimal,
        e y = transferQuotientMk (spectralMinimalPoint pivot y hy)) ∧
      ContMDiffOn (𝓘(ℂ, SpectralModel p pivot)) (𝓘(ℂ, TransferModel n m p)) ⊤ e e.source ∧
      ContMDiffOn (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, SpectralModel p pivot)) ⊤ e.symm e.target := by
  let v := spectralMinimalPoint pivot x hx
  let q := transferQuotientMk v
  let c := chartAt (TransferModel n m p) q
  let U : Set (Ambient n m p) := Subtype.val '' (transferQuotientMk ⁻¹' c.source)
  have hU : IsOpen U := (isOpen_minimal_coordinates n m p).isOpenMap_subtype_val _
    (c.open_source.preimage (transferQuotientMk_isOpenQuotientMap n m p).continuous)
  let s := spectralDomain pivot ∩ spectralCoordinates pivot ⁻¹' U
  have hs : IsOpen s := (spectralDomain_isOpen pivot).inter
    (hU.preimage (spectralCoordinates_contDiff pivot).continuous)
  have hxs : x ∈ s := ⟨⟨hx, hl⟩, v, mem_chart_source (TransferModel n m p) q, rfl⟩
  let D := (quotientDerivative v).comp (spectralDirection pivot).toContinuousLinearMap
  let d : SpectralModel p pivot ≃L[ℂ] TransferModel n m p :=
    (LinearEquiv.ofBijective D.toLinearMap
      (spectralQuotientDerivative_bijective pivot x hx hl)).toContinuousLinearEquiv
  have hd : HasFDerivAt (spectralQuotientCoordinates pivot x hx)
      (d : SpectralModel p pivot →L[ℂ] TransferModel n m p) x :=
    spectralQuotientCoordinates_hasFDerivAt pivot x hx
  obtain ⟨e₀, hx₀, hsource, he₀, hf, hi⟩ := exists_complex_local_coordinate_chart _ x
    (spectralQuotientCoordinates_contDiffAt pivot x hx) d hd s hs hxs
  have hvalue : e₀ x = c q := by
    rw [he₀]
    exact (quotientCoordinates_eq_chart v v (quotientCoordinates_frame v)).symm
  let e := e₀.trans c.symm
  have hemem : x ∈ e.source := by
    refine ⟨hx₀, ?_⟩
    change e₀ x ∈ c.target
    rw [hvalue]
    exact c.map_source (mem_chart_source (TransferModel n m p) q)
  refine ⟨e, hemem, fun y hy => (hsource hy.1).1, ?_, ?_, ?_⟩
  · intro y hy hym
    obtain ⟨w, hw, hwval⟩ := (hsource hy.1).2
    have hweq : w = spectralMinimalPoint pivot y hym := Subtype.ext hwval
    rw [hweq] at hw
    have hdet : ((minimalRealization (spectralMinimalPoint pivot y hym)).reachFrame
        (quotientFramedPoint q).1).det ≠ 0 := by
      apply (transferQuotientMk_mem_frameDomain_iff _ _).mp
      change transferQuotientMk (spectralMinimalPoint pivot y hym) ∈
        (quotientChart (quotientFramedPoint q).1 (quotientFramedPoint q).2).source at hw
      obtain ⟨u, _, hu⟩ := hw
      exact ⟨u, hu⟩
    change c.symm (e₀ y) = _
    rw [he₀]
    change c.symm (quotientCoordinates v (spectralCoordinates pivot y)) = _
    exact (congrArg c.symm
      (quotientCoordinates_eq_chart v (spectralMinimalPoint pivot y hym) hdet).symm).trans
        (c.left_inv hw)
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, TransferModel n m p)) (n := ⊤)).comp
      (hf.contMDiffOn.mono (fun _ hy => hy.1)) (fun _ hy => hy.2)
  · exact hi.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓘(ℂ, TransferModel n m p)) (n := ⊤)).mono
        (fun _ hy => hy.1)) (fun _ hy => hy.2)

end KempfNess.Realization
