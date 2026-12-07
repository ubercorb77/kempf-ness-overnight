import KempfNess.EntropyChartVelocity
import KempfNess.EntropyHessianVelocity
import KempfNess.EntropyHessianChain
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! Smooth source gauge curves identify the complete native reduced-energy Hessian with the orbit Gram pairing. -/

namespace KempfNess.EntropyChart

open Matrix EntropyTwo Realization ReducedEnergy EntropyHessian GramNormal
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

noncomputable def sourceCurve {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : realSkewSpace n) (q : ℝ × ℝ) : realSkewSpace n :=
  inverseChart g (frameGram (sourceCurveGauge g (realEntries X) (realEntries Y) q.1 q.2))

theorem sourceCurve_zero {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : realSkewSpace n) : sourceCurve g X Y (0,0) = 0 := by
  rw [sourceCurve, sourceCurveGauge_zero, inverseChart_gram]

theorem sourceCurve_value {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (X Y : realSkewSpace n) (s t : ℝ) :
    value g l psi (sourceCurve g X Y (s,t)) =
      (gauge (exponentialGauge (halfGenerator (realEntries X)) s)
        (gauge (exponentialGauge (halfGenerator (realEntries Y)) t)
          (symmetricSpectralFamily g l psi))).energy := by
  have ho := sourceCurveGauge_orthogonal g hg (realEntries X) (realEntries Y)
    (realEntries_skew X) (realEntries_skew Y) s t
  rw [value, sourceCurve, chart_inverseChart g hg
    (frameGram (sourceCurveGauge g (realEntries X) (realEntries Y) s t)) (gauge_gram_posDef _)
    (SISOGram.orthogonal_frameGram_orthogonal _ ho),
    source_value_at_orthogonal_gram _ ho l r psi hp hroot]
  simp only [symmetricSpectralFamily, sourceCurveGauge, gauge_mul]

open scoped Matrix.Norms.Operator in
theorem exponentialGauge_entry_contDiff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : ContDiff ℝ ⊤ (fun t : ℝ => (exponentialGauge H t).val i j) := by
  have he : ContDiff ℝ ⊤ (NormedSpace.exp ℂ : Matrix (Fin n) (Fin n) ℂ → _) := by
    apply contDiff_iff_contDiffAt.mpr
    intro M
    exact (NormedSpace.exp_analytic (𝕂 := ℂ) M).contDiffAt.restrict_scalars ℝ
  have hl : ContDiff ℝ ⊤ (fun t : ℝ => (t : ℂ) • H) := by
    change ContDiff ℝ ⊤ (fun t : ℝ => t • H)
    exact contDiff_id.smul contDiff_const
  let e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := e.toContinuousLinearMap.contDiff.comp (he.comp hl)
  simpa only [exponentialGauge_val] using h

theorem sourceCurveGram_contDiff {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : realSkewSpace n) : ContDiff ℝ ⊤ (fun q : ℝ × ℝ =>
      frameGram (sourceCurveGauge g (realEntries X) (realEntries Y) q.1 q.2)) := by
  have hX (i j : Fin n) : ContDiff ℝ ⊤ (fun q : ℝ × ℝ =>
      (exponentialGauge (halfGenerator (realEntries X)) q.1).val i j) :=
    (exponentialGauge_entry_contDiff _ i j).comp contDiff_fst
  have hY (i j : Fin n) : ContDiff ℝ ⊤ (fun q : ℝ × ℝ =>
      (exponentialGauge (halfGenerator (realEntries Y)) q.2).val i j) :=
    (exponentialGauge_entry_contDiff _ i j).comp contDiff_snd
  have hG (i j : Fin n) : ContDiff ℝ ⊤ (fun q : ℝ × ℝ =>
      (sourceCurveGauge g (realEntries X) (realEntries Y) q.1 q.2).val i j) := by
    simp only [sourceCurveGauge, Units.val_mul, Matrix.mul_apply]
    exact ContDiff.sum (fun k _ =>
      (ContDiff.sum (fun a _ => (hX i a).mul (hY a k))).mul contDiff_const)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [frameGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact ContDiff.sum (fun k _ =>
    ((starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp (hG k i)).mul (hG k j))

theorem sourceCurve_contDiff {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : realSkewSpace n) : ContDiff ℝ ⊤ (sourceCurve g X Y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  exact (inverseChart_positive_contDiffAt g _ (gauge_gram_posDef _)).comp q
    (sourceCurveGram_contDiff g X Y).contDiffAt

theorem inverseChart_gauge_gram_hasDerivAt {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : realSkewSpace n) :
    HasDerivAt (fun t : ℝ => inverseChart g
      (frameGram (exponentialGauge (halfGenerator (realEntries X)) t * g))) X 0 := by
  have hg : HasDerivAt (fun t : ℝ =>
      frameGram (exponentialGauge (halfGenerator (realEntries X)) t * g))
      (g.valᴴ*(Complex.I • X.val)*g.val) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [realEntries_generator] using
      left_half_gram_hasDerivAt_entry g (realEntries X) (realEntries_skew X) i j
  have hi : HasFDerivAt (inverseChart g) (fderiv ℝ (inverseChart g) (frameGram g)) (frameGram g) :=
    ((inverseChart_positive_contDiffAt g (frameGram g) (gauge_gram_posDef g)).differentiableAt
      (by simp)).hasFDerivAt
  have h := hi.comp_hasDerivAt_of_eq 0 hg (by rw [exponentialGauge_zero, one_mul])
  simpa only [inverseChart_fderiv_velocity] using h

theorem sourceCurve_left_hasDerivAt {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X Y : realSkewSpace n) :
    HasDerivAt (fun t : ℝ => sourceCurve g X Y (t,0)) X 0 := by
  simpa only [sourceCurve, sourceCurveGauge, exponentialGauge_zero, mul_one] using
    inverseChart_gauge_gram_hasDerivAt g X

theorem sourceCurve_right_hasDerivAt {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X Y : realSkewSpace n) :
    HasDerivAt (fun t : ℝ => sourceCurve g X Y (0,t)) Y 0 := by
  simpa only [sourceCurve, sourceCurveGauge, exponentialGauge_zero, one_mul] using
    inverseChart_gauge_gram_hasDerivAt g Y

set_option maxHeartbeats 800000 in
theorem sourceCurve_fderiv_left {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X Y : realSkewSpace n) :
    fderiv ℝ (sourceCurve g X Y) (0,0) (1,0) = X := by
  have hc := ((sourceCurve_contDiff g X Y).differentiable (by simp) (0,0)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (t,(0 : ℝ))) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
  have he : HasDerivAt (fun t : ℝ => sourceCurve g X Y (t,0))
      (fderiv ℝ (sourceCurve g X Y) (0,0) (1,0)) 0 :=
    hc.comp_hasDerivAt (f := fun t : ℝ => (t,(0 : ℝ))) 0 hl
  exact he.unique (sourceCurve_left_hasDerivAt g X Y)

set_option maxHeartbeats 800000 in
theorem sourceCurve_fderiv_right {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X Y : realSkewSpace n) :
    fderiv ℝ (sourceCurve g X Y) (0,0) (0,1) = Y := by
  have hc := ((sourceCurve_contDiff g X Y).differentiable (by simp) (0,0)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => ((0 : ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  have he : HasDerivAt (fun t : ℝ => sourceCurve g X Y (0,t))
      (fderiv ℝ (sourceCurve g X Y) (0,0) (0,1)) 0 :=
    hc.comp_hasDerivAt (f := fun t : ℝ => ((0 : ℝ),t)) 0 hl
  exact he.unique (sourceCurve_right_hasDerivAt g X Y)

theorem value_critical_of_balanced {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (hmu : (symmetricSpectralFamily g l psi).MomentZero) :
    fderiv ℝ (value g l psi) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro X
  have hd := ((value_contDiffAt g l psi 0 (by simp [parameter])).differentiableAt
    (by simp)).hasFDerivAt
  have hx := hd.comp_hasDerivAt_of_eq 0 (sourceCurve_left_hasDerivAt g X 0)
    (sourceCurve_zero g X 0).symm
  have hz : deriv (fun t : ℝ => value g l psi (sourceCurve g X 0 (t,0))) 0 = 0 := by
    simp only [sourceCurve_value g hg l r psi hp hroot, exponentialGauge_zero, gauge_one]
    rw [exponential_energy_deriv_zero]
    change 2 * (KempfNess.frobenius _ (symmetricSpectralFamily g l psi).moment).re = 0
    rw [hmu]
    simp [KempfNess.frobenius]
  exact hx.deriv.symm.trans hz

theorem value_native_hessian {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (hmu : (symmetricSpectralFamily g l psi).MomentZero) (X Y : realSkewSpace n) :
    fderiv ℝ (fderiv ℝ (value g l psi)) 0 Y X =
      (KempfNess.frobenius X.val ((symmetricSpectralFamily g l psi).orbitOperator Y.val)).re := by
  have hf : ContDiffAt ℝ 2 (value g l psi) (sourceCurve g X Y (0,0)) := by
    rw [sourceCurve_zero]
    exact (value_contDiffAt g l psi 0 (by simp [parameter])).of_le (by simp)
  have hc : ContDiffAt ℝ 2 (sourceCurve g X Y) (0,0) :=
    (sourceCurve_contDiff g X Y).contDiffAt.of_le (by simp)
  have hcrit : fderiv ℝ (value g l psi) (sourceCurve g X Y (0,0)) = 0 := by
    rw [sourceCurve_zero]
    exact value_critical_of_balanced g hg l r psi hp hroot hmu
  have hh := native_hessian_of_critical_curve (value g l psi) (sourceCurve g X Y) hf hc hcrit
  rw [sourceCurve_zero, sourceCurve_fderiv_left, sourceCurve_fderiv_right] at hh
  rw [← hh]
  simp only [sourceCurve_value g hg l r psi hp hroot]
  rw [mixed_half_generator_gram _ _ _ (realEntries_skew X), realEntries_complex,
    realEntries_complex, orbitAdjoint_pairing]
  rfl

end KempfNess.EntropyChart
