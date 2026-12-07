import KempfNess.CollidingOrbit

/-! The exact quadratic asymptotic refutes the nonzero orbit-determinant limit in Proposition 4.4. -/

namespace KempfNess.CollidingOrbit

open Matrix Realization Filter
open scoped Topology Matrix.Norms.Elementwise

theorem family_normal (t : ℝ) :
    (family t).A * (family t).Aᴴ = (family t).Aᴴ * (family t).A :=
  Conformal.diagonal_normal (poles t)

theorem poles_collide :
    Tendsto (fun t : ℝ => poles t 1 - poles t 0) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  simpa [poles] using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)

theorem orbitDeterminant_normalized_formula (t : ℝ) (ht : t ≠ 0) :
    orbitDeterminant t / t ^ 2 = 4 * (t ^ 2 + 2) := by
  rw [orbitDeterminant_formula t ht]
  field_simp [ht]
  ring

theorem orbitDeterminant_normalized_limit :
    Tendsto (fun t : ℝ => orbitDeterminant t / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 8) := by
  have hc : Continuous (fun t : ℝ => 4 * (t ^ 2 + 2)) := by fun_prop
  have hp : Tendsto (fun t : ℝ => 4 * (t ^ 2 + 2)) (𝓝[≠] (0 : ℝ)) (𝓝 8) := by
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    norm_num at h0
    exact h0
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (orbitDeterminant_normalized_formula t ht).symm

theorem source_nonzero_orbit_limit_counterexample :
    (∀ t : ℝ, t ≠ 0 → (family t).Minimal) ∧
    (∀ t : ℝ, (family t).MomentZero ∧
      (family t).A * (family t).Aᴴ = (family t).Aᴴ * (family t).A ∧
      ∀ i : Fin 2, Conformal.modalResidue (family t) i = (fun _ _ => (1 : ℂ)) ∧
        Conformal.rowSize (family t) i = 1) ∧
    Tendsto (fun t : ℝ => poles t 1 - poles t 0) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) ∧
    Tendsto orbitDeterminant (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
    ¬ Tendsto orbitDeterminant (𝓝[≠] (0 : ℝ)) (𝓝 (1 + 1)) := by
  refine ⟨family_minimal, ?_, poles_collide, orbitDeterminant_tendsto_zero, ?_⟩
  · exact fun t => ⟨family_balanced t, family_normal t,
      fun i => ⟨family_residue t i, family_rowSize t i⟩⟩
  · simpa only [family_rowSize] using orbitDeterminant_not_tendsto_residue_sum

end KempfNess.CollidingOrbit
