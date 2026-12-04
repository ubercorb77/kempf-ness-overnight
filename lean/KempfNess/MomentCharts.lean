import KempfNess.MomentSubmersion
import KempfNess.MinimalOpen

/-!
# Smooth local coordinates for the balanced minimal locus

The submersion coordinates are restricted to a neighborhood where their
derivative stays invertible and minimality persists. Both coordinate maps
are smooth there, and moment-zero realizations are exactly those with first
coordinate zero. This constructs local defining charts; a bundled global
manifold and the transfer quotient are separate constructions.
-/

namespace KempfNess

open scoped Topology Matrix.Norms.Elementwise

theorem smoothPartialHomeomorph_restrict
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : PartialHomeomorph E F) (he : ContDiff ℝ ⊤ e) (a : E)
    (ha : a ∈ e.source) (e₀ : E ≃L[ℝ] F) (hd : HasFDerivAt e (e₀ : E →L[ℝ] F) a)
    (s : Set E) (hs : IsOpen s) (has : a ∈ s) :
    ∃ e' : PartialHomeomorph E F,
      a ∈ e'.source ∧ e'.source ⊆ s ∧
      (e' : E → F) = e ∧ ContDiff ℝ ⊤ e' ∧ ContDiffOn ℝ ⊤ e'.symm e'.target := by
  have hmem : {x : E | ∃ f' : E ≃L[ℝ] F,
      (f' : E →L[ℝ] F) = fderiv ℝ e x} ∈ 𝓝 a := by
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
    have hd' : HasFDerivAt e' (f' : E →L[ℝ] F) (e'.symm y) := by
      change HasFDerivAt e (f' : E →L[ℝ] F) (e'.symm y)
      rw [hf']
      exact (he.differentiable (by simp) _).hasFDerivAt
    exact (e'.contDiffAt_symm hy hd' he.contDiffAt).contDiffWithinAt

namespace Realization

noncomputable def momentChartData {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) :
    ImplicitFunctionData ℝ (Ambient n m p) (HermitianMatrix n)
      (LinearMap.ker v.momentDerivative) :=
  (momentHermitian_hasStrictFDerivAt v).implicitFunctionDataOfComplemented
    momentHermitian v.momentDerivative (momentDerivative_range v hv)
    v.momentDerivative.ker_closedComplemented_of_finiteDimensional_range

theorem momentChart_eq_data {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : v.momentChart hv = (v.momentChartData hv).toPartialHomeomorph := rfl

theorem momentChart_contDiff {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : ContDiff ℝ ⊤ (v.momentChart hv) := by
  change ContDiff ℝ ⊤ (fun x : Ambient n m p =>
    (momentHermitian x,
      Classical.choose v.momentDerivative.ker_closedComplemented_of_finiteDimensional_range
        (x - v.coordinates)))
  let P := Classical.choose v.momentDerivative.ker_closedComplemented_of_finiteDimensional_range
  exact (momentHermitian_contDiff n m p).prodMk
    (P.contDiff.comp (contDiff_id.sub contDiff_const))

theorem momentChart_hasFDerivAt_equiv {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) :
    ∃ e : Ambient n m p ≃L[ℝ] (HermitianMatrix n × LinearMap.ker v.momentDerivative),
      HasFDerivAt (v.momentChart hv) (e : Ambient n m p →L[ℝ]
        (HermitianMatrix n × LinearMap.ker v.momentDerivative)) v.coordinates := by
  let d := v.momentChartData hv
  refine ⟨d.leftDeriv.equivProdOfSurjectiveOfIsCompl d.rightDeriv d.left_range
    d.right_range d.isCompl_ker, ?_⟩
  exact d.hasStrictFDerivAt.hasFDerivAt

theorem exists_smooth_minimal_momentChart {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃ e : PartialHomeomorph (Ambient n m p)
        (HermitianMatrix n × LinearMap.ker v.momentDerivative),
      v.coordinates ∈ e.source ∧
      (∀ x ∈ e.source, ((coordinateEquiv n m p).symm x).Minimal) ∧
      (∀ x, (e x).1 = momentHermitian x) ∧
      e v.coordinates = (momentHermitian v.coordinates, 0) ∧
      ContDiff ℝ ⊤ e ∧ ContDiffOn ℝ ⊤ e.symm e.target := by
  obtain ⟨e₀, hd⟩ := momentChart_hasFDerivAt_equiv v hv.1
  obtain ⟨e, ha, hs, he, hf, hi⟩ := smoothPartialHomeomorph_restrict
    (v.momentChart hv.1) (momentChart_contDiff v hv.1) v.coordinates
    (momentChart_mem_source v hv.1) e₀ hd
    {x : Ambient n m p | ((coordinateEquiv n m p).symm x).Minimal}
    (isOpen_minimal_coordinates n m p) hv
  refine ⟨e, ha, fun x hx => hs hx, ?_, ?_, hf, hi⟩
  · intro x
    rw [he]
    exact momentChart_fst v hv.1 x
  · rw [he]
    exact momentChart_self v hv.1

theorem exists_smooth_balanced_defining_chart {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero) :
    ∃ e : PartialHomeomorph (Ambient n m p)
        (HermitianMatrix n × LinearMap.ker v.momentDerivative),
      v.coordinates ∈ e.source ∧ e v.coordinates = (0, 0) ∧
      (∀ x ∈ e.source, ((coordinateEquiv n m p).symm x).Minimal) ∧
      (∀ x, (e x).1 = 0 ↔ ((coordinateEquiv n m p).symm x).MomentZero) ∧
      ContDiff ℝ ⊤ e ∧ ContDiffOn ℝ ⊤ e.symm e.target := by
  obtain ⟨e, ha, hs, he, hc, hf, hi⟩ := exists_smooth_minimal_momentChart v hv
  have hm : momentHermitian v.coordinates = 0 :=
    (momentHermitian_zero_iff v.coordinates).mpr hmu
  refine ⟨e, ha, hc.trans (by rw [hm]), hs, ?_, hf, hi⟩
  intro x
  rw [he]
  exact momentHermitian_zero_iff x

end Realization
end KempfNess
