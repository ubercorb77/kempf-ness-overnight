import KempfNess.MomentCharts

/-!
# The tangent kernel consists of actual balanced velocities

Every vector in the moment-derivative kernel is the derivative of a curve
through the given balanced minimal realization which remains balanced and
minimal in a neighborhood. Conversely, every such velocity lies in that
kernel. This connects the linear kernel to actual realization paths.
-/

namespace KempfNess.Realization

open scoped Topology Matrix.Norms.Elementwise

noncomputable def momentParametrization {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) :
    LinearMap.ker v.momentDerivative → Ambient n m p :=
  (momentHermitian_hasStrictFDerivAt v).implicitFunction
    momentHermitian v.momentDerivative (momentDerivative_range v hv)
    (momentHermitian v.coordinates)

theorem momentParametrization_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) :
    v.momentParametrization hv 0 = v.coordinates :=
  (momentHermitian_hasStrictFDerivAt v).implicitFunction_apply_image
    (momentDerivative_range v hv)

theorem momentParametrization_hasStrictFDerivAt {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) :
    HasStrictFDerivAt (v.momentParametrization hv)
      (LinearMap.ker v.momentDerivative).subtypeL 0 :=
  (momentHermitian_hasStrictFDerivAt v).to_implicitFunction (momentDerivative_range v hv)

theorem momentParametrization_contDiffAt {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) :
    ContDiffAt ℝ ⊤ (v.momentParametrization hv) 0 := by
  obtain ⟨e₀, hd⟩ := momentChart_hasFDerivAt_equiv v hv
  have htarget : v.momentChart hv v.coordinates ∈ (v.momentChart hv).target :=
    (v.momentChart hv).map_source (momentChart_mem_source v hv)
  have hi : ContDiffAt ℝ ⊤ (v.momentChart hv).symm (v.momentChart hv v.coordinates) := by
    apply (v.momentChart hv).contDiffAt_symm htarget
    · simpa only [(v.momentChart hv).left_inv (momentChart_mem_source v hv)] using hd
    · exact (momentChart_contDiff v hv).contDiffAt
  rw [momentChart_self] at hi
  exact hi.comp 0 (contDiffAt_const.prodMk contDiffAt_id)

theorem exists_balanced_curve_of_momentVariation_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero)
    (w : KempfNess.Realization n m p) (hw : v.momentVariation w = 0) :
    ∃ γ : ℝ → Ambient n m p,
      γ 0 = v.coordinates ∧ HasDerivAt γ w.coordinates 0 ∧ ContDiffAt ℝ ⊤ γ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ((coordinateEquiv n m p).symm (γ t)).Minimal ∧
        ((coordinateEquiv n m p).symm (γ t)).MomentZero := by
  let z : LinearMap.ker v.momentDerivative :=
    ⟨w.coordinates, (momentDerivative_zero_iff v w).mpr hw⟩
  let γ : ℝ → Ambient n m p := fun t => v.momentParametrization hv.1 (t • z)
  have hγ0 : γ 0 = v.coordinates := by
    simp only [γ, zero_smul, momentParametrization_zero]
  have hl : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
  have hγ : HasDerivAt γ w.coordinates 0 := by
    have hd := (momentParametrization_hasStrictFDerivAt v hv.1).hasFDerivAt
    exact hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hsm : ContDiffAt ℝ ⊤ γ 0 := by
    have hp : ContDiffAt ℝ ⊤ (v.momentParametrization hv.1) ((0 : ℝ) • z) := by
      simpa only [zero_smul] using momentParametrization_contDiffAt v hv.1
    exact hp.comp 0 (contDiffAt_id.smul contDiffAt_const)
  refine ⟨γ, hγ0, hγ, hsm, ?_⟩
  have hminimal : ∀ᶠ t in 𝓝 (0 : ℝ), ((coordinateEquiv n m p).symm (γ t)).Minimal := by
    change γ ⁻¹' {x : Ambient n m p | ((coordinateEquiv n m p).symm x).Minimal} ∈ 𝓝 0
    apply hγ.continuousAt.preimage_mem_nhds
    apply (isOpen_minimal_coordinates n m p).mem_nhds
    simpa only [hγ0, Equiv.symm_apply_apply] using hv
  have ht : Filter.Tendsto (fun t : ℝ => (momentHermitian v.coordinates, t • z))
      (𝓝 0) (𝓝 (momentHermitian v.coordinates, 0)) := by
    have hp : ContinuousAt (fun t : ℝ => (momentHermitian v.coordinates, t • z)) 0 :=
      continuousAt_const.prodMk hl.continuousAt
    simpa only [ContinuousAt, zero_smul] using hp
  have hlevel := ht.eventually
    ((momentHermitian_hasStrictFDerivAt v).map_implicitFunction_eq (momentDerivative_range v hv.1))
  filter_upwards [hminimal, hlevel] with t hmin hm
  refine ⟨hmin, (momentHermitian_zero_iff (γ t)).mp ?_⟩
  have hz : momentHermitian v.coordinates = 0 :=
    (momentHermitian_zero_iff v.coordinates).mpr hmu
  change momentHermitian (γ t) = momentHermitian v.coordinates at hm
  exact hm.trans hz

theorem momentVariation_zero_of_balanced_curve {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (γ : ℝ → Ambient n m p)
    (hγ0 : γ 0 = v.coordinates) (hγ : HasDerivAt γ w.coordinates 0)
    (hlevel : ∀ᶠ t in 𝓝 (0 : ℝ), ((coordinateEquiv n m p).symm (γ t)).MomentZero) :
    v.momentVariation w = 0 := by
  have hd := (momentHermitian_hasFDerivAt v).comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have he : (fun t => momentHermitian (γ t)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) :=
    hlevel.mono (fun t ht => (momentHermitian_zero_iff (γ t)).mpr ht)
  have hz := hd.congr_of_eventuallyEq he.symm
  exact (momentDerivative_zero_iff v w).mp (hz.unique (hasDerivAt_const 0 0))

theorem balanced_velocity_iff_momentVariation_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero)
    (w : KempfNess.Realization n m p) :
    (∃ γ : ℝ → Ambient n m p,
      γ 0 = v.coordinates ∧ HasDerivAt γ w.coordinates 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ((coordinateEquiv n m p).symm (γ t)).Minimal ∧
        ((coordinateEquiv n m p).symm (γ t)).MomentZero) ↔
      v.momentVariation w = 0 := by
  constructor
  · rintro ⟨γ, hγ0, hγ, hlevel⟩
    exact momentVariation_zero_of_balanced_curve v w γ hγ0 hγ
      (hlevel.mono (fun _ h => h.2))
  · intro hw
    obtain ⟨γ, hγ0, hγ, _, hlevel⟩ :=
      exists_balanced_curve_of_momentVariation_zero v hv hmu w hw
    exact ⟨γ, hγ0, hγ, hlevel⟩

end KempfNess.Realization
