import KempfNess.MarkovMultiplierCalculus

/-! Constrained stationarity and the actual data-fit gradient use the same adjoint with multipliers or residuals. -/

namespace KempfNess.MarkovMultipliers

open Matrix Realization DenseMarkov
open scoped Topology Matrix.Norms.Elementwise

def IsStationary {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p) : Prop :=
  fderiv ℝ (lagrangian K theta target) v.coordinates = 0

theorem stationary_iff_adjoint {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p) :
    IsStationary K theta target v ↔ v = denseAdjoint v theta K := by
  constructor
  · intro h
    apply (coordinateEquiv n m p).injective
    apply positiveForm_injective (ambientRealPairing n m p) ambientRealPairing_pos
    apply LinearMap.ext
    intro x
    let w := (coordinateEquiv n m p).symm x
    change ambientRealPairing n m p v.coordinates w.coordinates =
      ambientRealPairing n m p (denseAdjoint v theta K).coordinates w.coordinates
    rw [ambientRealPairing_apply,ambientRealPairing_apply]
    have he := lagrangian_fderiv_apply K theta target v w
    rw [h,ContinuousLinearMap.zero_apply] at he
    linarith
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    let w := (coordinateEquiv n m p).symm x
    change fderiv ℝ (lagrangian K theta target) v.coordinates w.coordinates = 0
    rw [lagrangian_fderiv_apply]
    rw [← h]
    simp

theorem multiplierFunctional_gaugeInvariant {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    GaugeInvariant (@multiplierFunctional n m p K theta target) := by
  intro v g
  unfold multiplierFunctional
  apply Finset.sum_congr rfl
  intro k _
  change matrixPairCLM (theta k) ((gauge g v).markov k-target k) =
    matrixPairCLM (theta k) (v.markov k-target k)
  rw [markov_gauge]

theorem stationary_momentZero {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p)
    (h : IsStationary K theta target v) : v.MomentZero := by
  have hv := (stationary_iff_adjoint K theta target v).mp h
  have he := invariant_gradient_orbitAdjoint_zero (multiplierFunctional K theta target)
    (multiplierFunctional_gaugeInvariant K theta target) v (denseAdjoint v theta K)
    (multiplierFunctional_gradient K theta target v)
  rw [← hv,orbitAdjoint_self] at he
  exact he

theorem stationary_iff_source_equations {n m p : ℕ}
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p) :
    IsStationary (2*n) theta target v ↔
      v.A = ∑ k ∈ Finset.range (2*n), ∑ j ∈ Finset.range k,
        ((v.C*v.A^j)ᴴ*theta k)*(v.A^(k-1-j)*v.B)ᴴ ∧
      v.B = ∑ k ∈ Finset.range (2*n), (v.C*v.A^k)ᴴ*theta k ∧
      v.C = ∑ k ∈ Finset.range (2*n), theta k*(v.A^k*v.B)ᴴ := by
  rw [stationary_iff_adjoint]
  constructor
  · intro h
    exact ⟨congrArg KempfNess.Realization.A h,congrArg KempfNess.Realization.B h,
      congrArg KempfNess.Realization.C h⟩
  · rintro ⟨hA,hB,hC⟩
    apply (coordinateEquiv n m p).injective
    exact Prod.ext hA (Prod.ext hB hC)

theorem residual_substitution_gradient {n m p : ℕ} (K : ℕ)
    (theta : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p) :
    IsFrobeniusGradient (markovFitLoss K (fun k => v.markov k-theta k)) v
      ((denseAdjoint v theta K).smul 2) := by
  simpa only [sub_sub_cancel] using
    denseAdjoint_gradient v (fun k => v.markov k-theta k) K

theorem stationary_self_referential_gradient {n m p : ℕ}
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p)
    (h : IsStationary (2*n) theta target v) :
    IsFrobeniusGradient (markovFitLoss (2*n) (fun k => v.markov k-theta k)) v (v.smul 2) := by
  have hg := residual_substitution_gradient (2*n) theta v
  rwa [← (stationary_iff_adjoint (2*n) theta target v).mp h] at hg

def IsConstrainedStationary {n m p : ℕ}
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p) : Prop :=
  (∀ k < 2*n, v.markov k = target k) ∧ IsStationary (2*n) theta target v

theorem constrained_stationarity_iff {n m p : ℕ}
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p) :
    IsConstrainedStationary theta target v ↔
      (∀ k < 2*n, v.markov k = target k) ∧ v = denseAdjoint v theta (2*n) := by
  unfold IsConstrainedStationary
  rw [stationary_iff_adjoint]

theorem constrained_stationary_balanced {n m p : ℕ}
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p)
    (h : IsConstrainedStationary theta target v) : v.MomentZero :=
  stationary_momentZero (2*n) theta target v h.2

theorem source_gradient_correspondence {n m p : ℕ}
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p) :
    (IsStationary (2*n) theta target v ↔ v = denseAdjoint v theta (2*n)) ∧
    IsFrobeniusGradient (markovFitLoss (2*n) target) v
      ((denseAdjoint v (fun k => v.markov k-target k) (2*n)).smul 2) :=
  ⟨stationary_iff_adjoint (2*n) theta target v,denseAdjoint_gradient v target (2*n)⟩

end KempfNess.MarkovMultipliers
