import KempfNess.RealizationHankel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Minimality is forced by minimal Markov data in the same state dimension

The Hankel factorization has rank equal to the state dimension at a minimal
realization. Equality of that factorization forces every realization of the
same dimension and data to be both controllable and observable.
-/

namespace KempfNess.Realization

theorem hankelMap_range_of_controllable {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : LinearMap.range v.hankelMap = LinearMap.range v.observeMap := by
  exact LinearMap.range_comp_of_range_eq_top v.observeMap
    (LinearMap.range_eq_top.mpr ((controllable_iff_reachMap_surjective v).mp hv))

theorem hankelMap_finrank_of_minimal {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) : Module.finrank ℂ (LinearMap.range v.hankelMap) = n := by
  rw [hankelMap_range_of_controllable v hv.1,
    LinearMap.finrank_range_of_inj ((observable_iff_observeMap_injective v).mp hv.2)]
  exact Module.finrank_fin_fun ℂ

theorem minimal_of_markov_eq {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Minimal) (h : ∀ k, v.markov k = w.markov k) : w.Minimal := by
  have hh := hankelMap_eq_of_markov_eq v w h
  have hr : Module.finrank ℂ (LinearMap.range w.hankelMap) = n := by
    rw [← hh]
    exact hankelMap_finrank_of_minimal v hv
  have hp : n ≤ Module.finrank ℂ (LinearMap.range w.reachMap) := by
    calc
      n = Module.finrank ℂ (LinearMap.range w.hankelMap) := hr.symm
      _ = Module.finrank ℂ ((LinearMap.range w.reachMap).map w.observeMap) := by
        rw [hankelMap, LinearMap.range_comp]
      _ ≤ Module.finrank ℂ (LinearMap.range w.reachMap) :=
        Submodule.finrank_map_le w.observeMap (LinearMap.range w.reachMap)
  have htop : LinearMap.range w.reachMap = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    simpa only [Module.finrank_fin_fun] using hp
  have hc : w.Controllable := (controllable_iff_reachMap_surjective w).mpr
    (LinearMap.range_eq_top.mp htop)
  have ho : Module.finrank ℂ (LinearMap.range w.observeMap) = n := by
    rw [← hankelMap_range_of_controllable w hc]
    exact hr
  have hn := w.observeMap.finrank_range_add_finrank_ker
  rw [ho, Module.finrank_fin_fun] at hn
  have hker : LinearMap.ker w.observeMap = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨hc, (observable_iff_observeMap_injective w).mpr (LinearMap.ker_eq_bot.mp hker)⟩

end KempfNess.Realization
