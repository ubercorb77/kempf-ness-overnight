import KempfNess.ConstantSpeedNative
import KempfNess.QuotientGradientFlow

/-! The real differential of the plane embedding is the actual quotient derivative of its ambient variation. -/

namespace KempfNess.ConstantSpeedNative

open Matrix Realization
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

noncomputable def minimalPoint (z : ℂ) : MinimalLocus 1 1 1 :=
  balancedToMinimal (point z)

theorem minimalPoint_contMDiff :
    ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, Ambient 1 1 1)) ⊤ minimalPoint := by
  apply (contMDiff_intoOpen_iff (𝓘(ℝ, ℂ)) (minimalOpenSet 1 1 1) minimalPoint).mpr
  apply ContDiff.contMDiff
  change ContDiff ℝ ⊤ (fun z : ℂ =>
    (((fun (_ _ : Fin 1) => z), 1, 1) : Ambient 1 1 1))
  exact (contDiff_pi.mpr (fun _ => contDiff_pi.mpr (fun _ => contDiff_id))).prodMk
    (contDiff_const.prodMk contDiff_const)

theorem polePoint_contMDiff :
    ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, TransferModel 1 1 1)) ⊤ polePoint :=
  (transferQuotientMk_real_contMDiff 1 1 1).comp minimalPoint_contMDiff

theorem minimalPoint_curve_derivative (c : ℝ → ℂ) (u : ℂ) (t : ℝ)
    (hc : HasDerivAt c u t) :
    HasDerivAt (fun s => (minimalPoint (c s)).val) (variation u).coordinates t := by
  change HasDerivAt (fun s => ((fun _ _ => c s),
      (1 : Matrix (Fin 1) (Fin 1) ℂ),(1 : Matrix (Fin 1) (Fin 1) ℂ)))
    ((fun _ _ => u),(0 : Matrix (Fin 1) (Fin 1) ℂ),(0 : Matrix (Fin 1) (Fin 1) ℂ)) t
  exact (hasDerivAt_pi.mpr (fun _ => hasDerivAt_pi.mpr (fun _ => hc))).prodMk
    ((hasDerivAt_const t (1 : Matrix (Fin 1) (Fin 1) ℂ)).prodMk
      (hasDerivAt_const t (1 : Matrix (Fin 1) (Fin 1) ℂ)))

theorem polePoint_curve_mfderiv (c : ℝ → ℂ) (u : ℂ) (t : ℝ)
    (hc : HasDerivAt c u t) :
    mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) (fun s => polePoint (c s)) t (1 : ℝ) =
      quotientDerivative (minimalPoint (c t)) (variation u).coordinates := by
  have hmc : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, Ambient 1 1 1)) (minimalPoint ∘ c) t :=
    (minimalPoint_contMDiff.mdifferentiableAt (by simp)).comp t
      hc.differentiableAt.mdifferentiableAt
  have he := (minimalCurve_hasDerivAt_coordinates (minimalPoint ∘ c) t hmc).unique
    (minimalPoint_curve_derivative c u t hc)
  have hp := mfderiv_comp t
    ((transferQuotientMk_real_contMDiff 1 1 1).mdifferentiableAt (by simp)) hmc
  change mfderiv 𝓘(ℝ) (𝓘(ℝ, TransferModel 1 1 1)) (fun s => polePoint (c s)) t = _ at hp
  rw [hp,transferQuotientMk_real_mfderiv]
  change quotientDerivative (minimalPoint (c t))
    (mfderiv 𝓘(ℝ) (𝓘(ℝ, Ambient 1 1 1)) (minimalPoint ∘ c) t (1 : ℝ)) = _
  rw [he]

end KempfNess.ConstantSpeedNative
