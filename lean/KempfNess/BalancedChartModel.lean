import KempfNess.BalancedDimension

/-!
# A common finite-dimensional model for all balanced charts

Each local moment kernel is identified with the same real coordinate space
of dimension `n² + 2 n (m + p)`. Postcomposing the submersion chart with that
linear equivalence preserves smoothness, minimality and the zero-level
description. The models therefore do not vary in dimension with the point.
-/

namespace KempfNess.Realization

open scoped Matrix.Norms.Elementwise

abbrev BalancedModel (n m p : ℕ) := Fin (n * n + 2 * n * (m + p)) → ℝ

theorem balancedModel_finrank (n m p : ℕ) :
    Module.finrank ℝ (BalancedModel n m p) = n * n + 2 * n * (m + p) := by
  simp [BalancedModel]

noncomputable def balancedModelEquiv {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) :
    LinearMap.ker v.momentDerivative ≃L[ℝ] BalancedModel n m p :=
  (LinearEquiv.ofFinrankEq (R := ℝ) (LinearMap.ker v.momentDerivative) (BalancedModel n m p)
    ((momentDerivative_kernel_finrank v hv).trans (balancedModel_finrank n m p).symm)).toContinuousLinearEquiv

theorem exists_smooth_balanced_model_chart {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (hmu : v.MomentZero) :
    ∃ e : PartialHomeomorph (Ambient n m p) (HermitianMatrix n × BalancedModel n m p),
      v.coordinates ∈ e.source ∧ e v.coordinates = (0, 0) ∧
      (∀ x ∈ e.source, ((coordinateEquiv n m p).symm x).Minimal) ∧
      (∀ x, (e x).1 = 0 ↔ ((coordinateEquiv n m p).symm x).MomentZero) ∧
      ContDiff ℝ ⊤ e ∧ ContDiffOn ℝ ⊤ e.symm e.target := by
  obtain ⟨e, ha, hc, hs, he, hf, hi⟩ := exists_smooth_balanced_defining_chart v hv hmu
  let k := (ContinuousLinearEquiv.refl ℝ (HermitianMatrix n)).prodCongr
    (v.balancedModelEquiv hv.1)
  let e' := e.transHomeomorph k.toHomeomorph
  refine ⟨e', ha, ?_, hs, ?_, k.contDiff.comp hf, ?_⟩
  · change k (e v.coordinates) = (0, 0)
    rw [hc]
    exact k.map_zero
  · intro x
    exact he x
  · exact hi.comp k.symm.contDiff.contDiffOn (fun _ hx => hx)

end KempfNess.Realization
