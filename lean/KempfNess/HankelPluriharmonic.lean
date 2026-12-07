import KempfNess.HankelDeterminant
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Local pluriharmonicity of the native Markov-Hankel logarithm on a common neighborhood of source parameters. -/

namespace KempfNess.HankelPluriharmonic

open Matrix InnerProductSpace
open scoped Topology

/-- The C² complex-line characterization on a common neighborhood, using
mathlib's native harmonicity and Laplacian. -/
def IsPluriharmonicAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y ∧
    ∀ d : E, HarmonicAt (fun z : ℂ => f (y+z • d)) 0

theorem analytic_log_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (h0 : f x ≠ 0) :
    IsPluriharmonicAt (fun y => Real.log ‖f y‖) x := by
  filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne h0] with y hy hy0
  have hc : ContDiffAt ℝ 2 f y :=
    (hy.contDiffAt : ContDiffAt ℂ 2 f y).restrict_scalars ℝ
  refine ⟨(hc.norm ℂ hy0).log (norm_ne_zero_iff.mpr hy0), ?_⟩
  intro d
  have hl : AnalyticAt ℂ (fun z : ℂ => y+z • d) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hy' : AnalyticAt ℂ f (y+(0:ℂ) • d) := by simpa using hy
  have ha : AnalyticAt ℂ (fun z : ℂ => f (y+z • d)) 0 :=
    AnalyticAt.comp (f := fun z : ℂ => y+z • d) hy' hl
  exact ha.harmonicAt_log_norm (by simpa using hy0)

theorem IsPluriharmonicAt.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℝ} {x : E} (hf : IsPluriharmonicAt f x)
    (he : f =ᶠ[𝓝 x] g) : IsPluriharmonicAt g x := by
  filter_upwards [hf, he.eventually_nhds] with y hy hey
  have hey' : f =ᶠ[𝓝 y] g := hey
  refine ⟨hy.1.congr_of_eventuallyEq hey'.symm, ?_⟩
  intro d
  have hc : ContinuousAt (fun z : ℂ => y+z • d) 0 := by fun_prop
  have ht : Filter.Tendsto (fun z : ℂ => y+z • d) (𝓝 0) (𝓝 y) := by
    simpa using hc.tendsto
  exact (harmonicAt_congr_nhds (hey'.comp_tendsto ht)).mp (hy.2 d)

theorem IsPluriharmonicAt.const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} {x : E} (hf : IsPluriharmonicAt f x) (c : ℝ) :
    IsPluriharmonicAt (fun y => c*f y) x := by
  filter_upwards [hf] with y hy
  refine ⟨contDiffAt_const.mul hy.1, ?_⟩
  intro d
  simpa only [Pi.smul_apply, smul_eq_mul] using (hy.2 d).const_smul (c := c)

abbrev Data (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)

noncomputable def hankelPolynomial {n : ℕ} (z : Data n) : ℂ :=
  (∏ i, z.2 i) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z.1 j-z.1 i))^2

theorem hankelPolynomial_analytic {n : ℕ} (z : Data n) :
    AnalyticAt ℂ (@hankelPolynomial n) z := by
  have hl (i : Fin n) : AnalyticAt ℂ (fun w : Data n => w.1 i) z :=
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z.1).comp
      (f := fun w : Data n => w.1) analyticAt_fst
  have hr (i : Fin n) : AnalyticAt ℂ (fun w : Data n => w.2 i) z :=
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z.2).comp
      (f := fun w : Data n => w.2) analyticAt_snd
  exact (Finset.univ.analyticAt_fun_prod (fun i _ => hr i)).mul
    ((Finset.univ.analyticAt_fun_prod (fun i _ =>
      (Finset.Ioi i).analyticAt_fun_prod (fun j _ => (hl j).sub (hl i)))).pow 2)

theorem hankelPolynomial_ne_zero {n : ℕ} (z : Data n)
    (hl : Function.Injective z.1) (hr : ∀ i, z.2 i ≠ 0) : hankelPolynomial z ≠ 0 := by
  unfold hankelPolynomial
  rw [← Matrix.det_vandermonde]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i))
    (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hl))

theorem log_hankel_pluriharmonic {n : ℕ} (z : Data n)
    (hl : Function.Injective z.1) (hr : ∀ i, z.2 i ≠ 0) :
    IsPluriharmonicAt (fun w : Data n => Real.log ‖hankelPolynomial w‖) z :=
  analytic_log_norm (hankelPolynomial_analytic z) (hankelPolynomial_ne_zero z hl hr)

theorem source_hankel_identity {n : ℕ} (v : KempfNess.Realization n 1 1) (z : Data n)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (z.2 i)/(RatFunc.X-RatFunc.C (z.1 i))) :
    (SpectralHankel.square v).det = hankelPolynomial z :=
  SpectralHankel.source_hankel_determinant v z.1 z.2 hT

theorem source_log_hankel_pluriharmonic {n : ℕ}
    (v : Data n → KempfNess.Realization n 1 1) (z : Data n)
    (hl : Function.Injective z.1) (hr : ∀ i, z.2 i ≠ 0)
    (hT : ∀ᶠ w in 𝓝 z, (v w).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (w.2 i)/(RatFunc.X-RatFunc.C (w.1 i))) :
    IsPluriharmonicAt (fun w => (1/2:ℝ) * Real.log ‖(SpectralHankel.square (v w)).det‖) z := by
  apply ((log_hankel_pluriharmonic z hl hr).const_mul (1/2)).congr
  filter_upwards [hT] with w hw
  rw [source_hankel_identity (v w) w hw]

end KempfNess.HankelPluriharmonic
