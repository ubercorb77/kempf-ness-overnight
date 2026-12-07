import KempfNess.QuotientObservables
import KempfNess.QuotientRealGeometry
import Mathlib.Tactic

/-! State trace descends smoothly through the actual minimal transfer quotient. -/

namespace KempfNess.ConstantSpeedNative

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem state_trace_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).A.trace = v.A.trace := by
  change Matrix.trace ((g : Matrix (Fin n) (Fin n) ℂ)*v.A*(↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) = _
  rw [Matrix.trace_mul_cycle,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul]

noncomputable def quotientTrace {n m p : ℕ} : TransferQuotient n m p → ℂ :=
  Quotient.lift (fun v => (minimalRealization v).A.trace) (by
    intro v w h
    change MulAction.orbitRel (Matrix (Fin n) (Fin n) ℂ)ˣ (MinimalLocus n m p) v w at h
    rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff] at h
    obtain ⟨g,rfl⟩ := h
    exact state_trace_gauge _ g)

theorem quotientTrace_mk {n m p : ℕ} (v : MinimalLocus n m p) :
    quotientTrace (transferQuotientMk v) = (minimalRealization v).A.trace := rfl

theorem state_trace_coordinates_contDiff (n m p : ℕ) :
    ContDiff ℂ ⊤ (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).A.trace) := by
  change ContDiff ℂ ⊤ (fun x : Ambient n m p => ∑ i : Fin n, x.1 i i)
  exact ContDiff.sum (fun i _ => (contDiff_apply_apply ℂ ℂ i i).comp contDiff_fst)

theorem quotientTrace_continuous (n m p : ℕ) : Continuous (@quotientTrace n m p) := by
  apply (transferQuotientMk_isOpenQuotientMap n m p).isQuotientMap.continuous_iff.mpr
  exact (state_trace_coordinates_contDiff n m p).continuous.comp continuous_subtype_val

theorem quotientTrace_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℂ, TransferModel n m p)) 𝓘(ℂ) ⊤ (@quotientTrace n m p) := by
  apply contMDiff_iff.mpr
  refine ⟨quotientTrace_continuous n m p,?_⟩
  intro q y
  have h := (state_trace_coordinates_contDiff n m p).comp_contDiffOn
    (framedChart_inv_contDiff (quotientFramedPoint q).1 (quotientFramedPoint q).2)
  simpa only [mfld_simps,quotient_chartAt,quotientChart_symm,quotientChart_target,
    framedProjection,quotientTrace_mk,framedMinimal,minimalRealization,Function.comp_def] using h

theorem quotientTrace_real_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, ℂ)) ⊤ (@quotientTrace n m p) :=
  contMDiff_complex_to_real (quotientTrace_contMDiff n m p)

end KempfNess.ConstantSpeedNative
