import KempfNess.LossGradients

/-!
# Gauge-operator corrections vanish on invariant-loss gradients

The orbit operator acts on state endomorphisms. An ambient gradient enters
that space through the orbit adjoint, which is zero for an invariant loss.
Every linear correction applied to those gauge coefficients is therefore
zero, including the inverse orbit operator. This does not rule out other
preconditioners acting on horizontal directions.
-/

namespace KempfNess.Realization

open scoped Matrix.Norms.Elementwise

theorem invariant_gradient_gaugeCorrection_zero {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : KempfNess.Realization n m p)
    (hG : IsFrobeniusGradient L v G)
    (R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    R (v.orbitAdjoint G) = 0 := by
  rw [invariant_gradient_orbitAdjoint_zero L hL v G hG, map_zero]

theorem invariant_gradient_inverseOrbitCorrection_zero {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : KempfNess.Realization n m p)
    (hv : v.Controllable) (hG : IsFrobeniusGradient L v G) :
    (v.orbitOperatorEquiv hv).symm (v.orbitAdjoint G) = 0 := by
  rw [invariant_gradient_orbitAdjoint_zero L hL v G hG, map_zero]

theorem invariant_gradient_horizontalProjection {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : KempfNess.Realization n m p)
    (hv : v.Controllable) (hG : IsFrobeniusGradient L v G) :
    v.horizontalProjection hv G = G :=
  horizontalProjection_fixes_adjoint_kernel v hv G (invariant_gradient_orbitAdjoint_zero L hL v G hG)

end KempfNess.Realization
