import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! The native second Frechet derivative equals mixed curve derivatives at a critical point. -/

namespace KempfNess.EntropyHessian

open Filter
open scoped Topology

set_option maxHeartbeats 800000 in
theorem native_hessian_of_critical_curve {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (c : ℝ × ℝ → E)
    (hf : ContDiffAt ℝ 2 f (c (0,0)))
    (hc : ContDiffAt ℝ 2 c (0,0))
    (hcrit : fderiv ℝ f (c (0,0)) = 0) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => f (c (s,t))) 0) 0 =
      fderiv ℝ (fderiv ℝ f) (c (0,0))
        (fderiv ℝ c (0,0) (0,1)) (fderiv ℝ c (0,0) (1,0)) := by
  have hv : HasDerivAt (fun t : ℝ => ((0 : ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)
  have hb : HasDerivAt (fun t : ℝ => c (0,t))
      (fderiv ℝ c (0,0) (0,1)) 0 :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hv
  have hcf : ContDiffAt ℝ 1 (fderiv ℝ c) (0,0) := hc.fderiv_right (by norm_num)
  have hff : ContDiffAt ℝ 1 (fderiv ℝ f) (c (0,0)) := hf.fderiv_right (by norm_num)
  have ha := ((hcf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hv).clm_apply
    (hasDerivAt_const 0 ((1 : ℝ),(0 : ℝ)))
  have hd := ((hff.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hb).clm_apply ha
  have he : (fun t : ℝ => deriv (fun s : ℝ => f (c (s,t))) 0) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ f (c (0,t)) (fderiv ℝ c (0,t) (1,0))) := by
    filter_upwards [hv.continuousAt.eventually (hc.eventually (by norm_num)),
      hb.continuousAt.eventually (hf.eventually (by norm_num))] with t hct hft
    have hh : HasDerivAt (fun s : ℝ => (s,t)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)
    exact ((hft.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      ((hct.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hh)).deriv
  have hder := hd.congr_of_eventuallyEq he
  simpa only [Function.comp_apply, hcrit, ContinuousLinearMap.zero_apply, add_zero] using hder.deriv

end KempfNess.EntropyHessian
