import KempfNess.Energy
import KempfNess.OrbitTopology
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Criticality along gauge curves and the zero realization

Source: reference notes §1.2. Gauge curves are differentiable in each matrix
entry, the usual finite-dimensional smoothness condition. Criticality is the
vanishing of the actual real derivative of energy along every such curve
through the identity, not a definition in terms of the intended moment equation.
-/

namespace KempfNess.Realization

open Matrix

def OrbitEnergyCritical {n m p : ℕ} (v : KempfNess.Realization n m p) : Prop :=
  ∀ g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ, g 0 = 1 →
    (∀ i j, DifferentiableAt ℝ (fun t => ((g t : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ) i j) 0) →
    HasDerivAt (fun t => (gauge (g t) v).energy) 0 0

theorem zeroSystem_orbitEnergyCritical (n m p : ℕ) :
    (zeroSystem n m p).OrbitEnergyCritical := by
  intro g _ _
  simpa only [gauge_zeroSystem, zeroSystem_energy] using
    (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem zeroSystem_global_minimum (n m p : ℕ) (v : KempfNess.Realization n m p) :
    (zeroSystem n m p).energy ≤ v.energy := by
  rw [zeroSystem_energy]
  exact energy_nonneg v

theorem nonminimal_critical_counterexample :
    ¬ (zeroSystem 1 1 1).Minimal ∧ (zeroSystem 1 1 1).OrbitEnergyCritical :=
  ⟨zeroSystem_not_minimal (by decide), zeroSystem_orbitEnergyCritical 1 1 1⟩

theorem not_critical_representative_iff_minimal :
    ¬ ∀ v : KempfNess.Realization 1 1 1,
      ((∃ g : (Matrix (Fin 1) (Fin 1) ℂ)ˣ, (gauge g v).OrbitEnergyCritical) ↔
        v.Minimal) := by
  intro h
  apply nonminimal_critical_counterexample.1
  apply (h (zeroSystem 1 1 1)).mp
  exact ⟨1, by simpa only [gauge_one] using nonminimal_critical_counterexample.2⟩

end KempfNess.Realization
