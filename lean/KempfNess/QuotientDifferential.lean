import KempfNess.OpenManifoldCalculus

/-!
# The actual quotient differential and gauge directions

The differential is mathlib's manifold derivative of the original quotient
projection. Its local expression is the derivative of the proved frame
normalization coordinates. Differentiating actual gauge curves shows that
every native gauge tangent lies in its kernel.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def quotientDerivative {n m p : ℕ} (v : MinimalLocus n m p) :
    Ambient n m p →L[ℂ] TransferModel n m p :=
  mfderiv (𝓘(ℂ, Ambient n m p)) (𝓘(ℂ, TransferModel n m p)) transferQuotientMk v

noncomputable def quotientCoordinates {n m p : ℕ} (v : MinimalLocus n m p) :
    Ambient n m p → TransferModel n m p :=
  let u := quotientFramedPoint (transferQuotientMk v)
  fun x => (framedAmbientChart u.1 u.2 (frameNormalizeCoordinates u.1 x)).2

theorem quotientCoordinates_frame {n m p : ℕ} (v : MinimalLocus n m p) :
    ((minimalRealization v).reachFrame (quotientFramedPoint (transferQuotientMk v)).1).det ≠ 0 :=
  (transferQuotientMk_mem_frameDomain_iff _ v).mp
    ⟨(quotientFramedPoint (transferQuotientMk v)).2, quotientFramedPoint_spec _⟩

theorem quotientCoordinates_contDiffAt {n m p : ℕ} (v : MinimalLocus n m p) :
    ContDiffAt ℂ ⊤ (quotientCoordinates v) v.val :=
  (framedAmbientChart_spec (quotientFramedPoint (transferQuotientMk v)).1
    (quotientFramedPoint (transferQuotientMk v)).2).2.2.2.2.1.snd.contDiffAt.comp v.val
      (frameNormalizeCoordinates_contDiffAt _ v.val (quotientCoordinates_frame v))

theorem quotientCoordinates_eq_chart {n m p : ℕ} (v w : MinimalLocus n m p)
    (hw : ((minimalRealization w).reachFrame (quotientFramedPoint (transferQuotientMk v)).1).det ≠ 0) :
    chartAt (TransferModel n m p) (transferQuotientMk v) (transferQuotientMk w) =
      quotientCoordinates v w.val :=
  quotientChart_minimal_apply _ _ w hw

theorem quotientDerivative_eq_fderiv {n m p : ℕ} (v : MinimalLocus n m p) :
    quotientDerivative v = fderiv ℂ (quotientCoordinates v) v.val := by
  have hd := (transferQuotientMk_contMDiff n m p).mdifferentiableAt (x := v) (by simp)
  unfold quotientDerivative
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, minimal_chartAt_apply, fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  have he := (continuous_reachFrame_coordinates n m p
    (quotientFramedPoint (transferQuotientMk v)).1).matrix_det.continuousAt.eventually_ne
      (quotientCoordinates_frame v)
  filter_upwards [minimal_chartAt_symm_eventuallyEq v, he] with x hx hdet
  have hw : ((minimalRealization ((chartAt (Ambient n m p) v).symm x)).reachFrame
      (quotientFramedPoint (transferQuotientMk v)).1).det ≠ 0 := by
    change (((coordinateEquiv n m p).symm
      (((chartAt (Ambient n m p) v).symm x).val)).reachFrame _).det ≠ 0
    rwa [hx]
  exact (quotientCoordinates_eq_chart v _ hw).trans (congrArg (quotientCoordinates v) hx)

theorem quotientCoordinates_hasFDerivAt {n m p : ℕ} (v : MinimalLocus n m p) :
    HasFDerivAt (quotientCoordinates v) (quotientDerivative v) v.val := by
  rw [quotientDerivative_eq_fderiv]
  exact ((quotientCoordinates_contDiffAt v).differentiableAt (by simp)).hasFDerivAt

theorem quotientCoordinates_gauge {n m p : ℕ} (v : MinimalLocus n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    quotientCoordinates v (gauge g (minimalRealization v)).coordinates =
      quotientCoordinates v v.val :=
  congrArg (fun w : KempfNess.Realization n m p =>
    (framedAmbientChart (quotientFramedPoint (transferQuotientMk v)).1
    (quotientFramedPoint (transferQuotientMk v)).2 w.coordinates).2)
    (frameNormalize_gauge (minimalRealization v) v.property _ (quotientCoordinates_frame v) g)

theorem quotientDerivative_orbitTangent {n m p : ℕ} (v : MinimalLocus n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    quotientDerivative v ((minimalRealization v).orbitTangent X).coordinates = 0 := by
  have hc := ((quotientCoordinates_hasFDerivAt v).restrictScalars ℝ).comp_hasDerivAt_of_eq 0
    (gauge_coordinates_hasDerivAt (minimalRealization v) (gaugeLine X) (gaugeLine_zero X) X
      (gaugeLine_hasDerivAt_entry X)) (by simp [gaugeLine_zero]; rfl)
  change HasDerivAt (fun t => quotientCoordinates v
    (gauge (gaugeLine X t) (minimalRealization v)).coordinates)
    (quotientDerivative v ((minimalRealization v).orbitTangent X).coordinates) 0 at hc
  simp only [quotientCoordinates_gauge] at hc
  exact hc.unique (hasDerivAt_const _ _)

end KempfNess.Realization
