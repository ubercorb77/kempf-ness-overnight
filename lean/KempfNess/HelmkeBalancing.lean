import KempfNess.HelmkeConvergence
import KempfNess.SmoothGradientFlow
import KempfNess.BalanceUniqueness

/-! The native forward trajectory is unique and converges to a global minimum on its full Markov fiber. -/

namespace KempfNess.HelmkeFlow

open Matrix Realization Filter
open scoped Topology Matrix.Norms.Elementwise

theorem solution_unique {n m p : ℕ} {v w : ℝ → Realization n m p}
    (h : IsSolutionOn v (Set.Ici 0)) (hw : IsSolutionOn w (Set.Ici 0))
    (hv : (v 0).Minimal) (h0 : v 0 = w 0) : ∀ t ∈ Set.Ici 0, v t = w t := by
  obtain ⟨φ,_,hφK,_,hφsmooth,_⟩ := CompactFlow.smooth_cutoff (@field n m p)
    (invariantSet_compact (v 0) hv) (isOpen_controllable_coordinates n m p)
    (fun x hx => (invariantSet_minimal (v 0) hv hx).1)
    (fun x hx => (field_contDiffAt ((coordinateEquiv n m p).symm x) hx).of_le le_top)
  have hwmin : (w 0).Minimal := h0 ▸ hv
  have hvK (t : ℝ) (ht : 0 ≤ t) : (v t).coordinates ∈ invariantSet (v 0) :=
    solution_invariantSet h hv t ht
  have hwK (t : ℝ) (ht : 0 ≤ t) : (w t).coordinates ∈ invariantSet (v 0) := by
    rw [h0]
    exact solution_invariantSet hw hwmin t ht
  intro t ht
  have he := ode_unique_on_closed_interval (fun x => φ x • field x)
    (hφsmooth.of_le (by simp))
    (fun s => (v s).coordinates) (fun s => (w s).coordinates) 0 t
    (fun s hs => by simpa only [hφK _ (hvK s hs.1),one_smul] using (h s hs.1).2)
    (fun s hs => by simpa only [hφK _ (hwK s hs.1),one_smul] using (hw s hs.1).2)
    (Or.inl (congrArg coordinates h0))
  exact (coordinateEquiv n m p).injective (he ⟨ht,le_rfl⟩)

theorem global_balancing_minimum {n m p : ℕ} (v₀ : Realization n m p) (hv₀ : v₀.Minimal) :
    ∃ (v : ℝ → Realization n m p) (b : Realization n m p),
      v 0 = v₀ ∧ IsSolutionOn v (Set.Ici 0) ∧ b.Minimal ∧ b.MomentZero ∧
      b.coordinates ∈ orbitSet v₀ ∧
      (∀ w : Realization n m p, (∀ k, v₀.markov k = w.markov k) → b.energy ≤ w.energy) ∧
      Tendsto (fun t => (v t).coordinates) atTop (𝓝 b.coordinates) := by
  obtain ⟨v,b,hv0,hv,hbm,hbz,hbo,hlim⟩ := global_balancing v₀ hv₀
  refine ⟨v,b,hv0,hv,hbm,hbz,hbo,?_,hlim⟩
  intro w hw
  have hb := (mem_orbitSet_iff_markov_eq v₀ b hv₀).mp hbo
  obtain ⟨g,hg,_⟩ := existsUnique_gauge_of_minimal_markov_eq b w hbm
    (fun k => (hb k).symm.trans (hw k))
  simpa only [hg] using minimal_balanced_global_minimum b hbm hbz g

end KempfNess.HelmkeFlow
