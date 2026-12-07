import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic

/-! Smooth compact extensions and global bounded-Lipschitz ODE solutions are constructed from finite-interval solutions. -/

namespace KempfNess.CompactFlow

open Set Filter Metric
open scoped Topology Manifold ContDiff NNReal

theorem smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → E) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hV : ∀ x ∈ U, ContDiffAt ℝ ∞ V x) :
    ∃ φ : E → ℝ, (∀ x, φ x ∈ Icc 0 1) ∧ (∀ x ∈ K, φ x = 1) ∧
      (∀ x ∉ U, φ x = 0) ∧ ContDiff ℝ ∞ (fun x => φ x • V x) ∧
      HasCompactSupport (fun x => φ x • V x) := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨φ,hφK,hφL,hφrange⟩ :=
    exists_smooth_one_nhds_of_subset_interior (𝓘(ℝ,E)) hK.isClosed hKL
  have hs : Function.support (φ : E → ℝ) ⊆ L := by
    intro x hx
    by_contra hn
    exact hx (hφL x hn)
  have hts : tsupport (φ : E → ℝ) ⊆ L := hL.isClosed.closure_subset_iff.mpr hs
  have hc : HasCompactSupport (φ : E → ℝ) := hL.of_isClosed_subset isClosed_closure hts
  refine ⟨φ,hφrange,hφK.self_of_nhdsSet,?_,?_,hc.smul_right⟩
  · intro x hx
    exact hφL x (fun hl => hx (hLU hl))
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ L
    · exact φ.contMDiff.contDiff.contDiffAt.smul (hV x (hLU hx))
    · have hz : (fun y => φ y • V y) =ᶠ[𝓝 x] (fun _ => (0 : E)) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
        rw [hφL y hy,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz

theorem global_solution_of_bounded_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (V : E → E) (x₀ : E)
    (L K : ℝ≥0) (hb : ∀ x, ‖V x‖ ≤ L) (hl : LipschitzWith K V) :
    ∃ f : ℝ → E, f 0 = x₀ ∧ ∀ t, HasDerivAt f (V (f t)) t := by
  have hex (r : ℝ) (hr : 0 < r) : ∃ f : ℝ → E, f 0 = x₀ ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt f (V (f t)) t := by
    let a : ℝ≥0 := L * ⟨r,hr.le⟩
    let t₀ : Icc (-r) r := ⟨0,by constructor <;> linarith⟩
    have hp : IsPicardLindelof (fun _ => V) t₀ x₀ a 0 L K := by
      apply IsPicardLindelof.of_time_independent
      · exact fun x _ => hb x
      · exact hl.lipschitzOnWith
      · simp [t₀,a]
    obtain ⟨f,hf0,hf⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨f,hf0,fun t ht => (hf t (Ioo_subset_Icc_self ht)).hasDerivAt ?_⟩
    exact Icc_mem_nhds ht.1 ht.2
  choose f hf0 hf using fun r : {r : ℝ // 0 < r} => hex r r.property
  have heq (r s : {r : ℝ // 0 < r}) {t : ℝ} (hr : |t| < r) (hs : |t| < s) :
      f r t = f s t := by
    let R := min r.val s.val
    have hR : 0 < R := lt_min r.property s.property
    have hri : Ioo (-R) R ⊆ Ioo (-r.val) r.val := by
      intro u hu
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hu.1,
        lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
    have hsi : Ioo (-R) R ⊆ Ioo (-s.val) s.val := by
      intro u hu
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hu.1,
        lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
    have h := ODE_solution_unique_of_mem_Ioo
      (s := fun _ => (univ : Set E)) (v := fun _ => V)
      (fun _ _ => hl.lipschitzOnWith) (show (0 : ℝ) ∈ Ioo (-R) R by
        constructor <;> linarith)
      (fun u hu => ⟨hf r u (hri hu),mem_univ _⟩)
      (fun u hu => ⟨hf s u (hsi hu),mem_univ _⟩) ((hf0 r).trans (hf0 s).symm)
    apply h
    exact abs_lt.mp (lt_min hr hs)
  let g : ℝ → E := fun t => f ⟨|t|+1,by positivity⟩ t
  refine ⟨g,by dsimp [g]; exact hf0 _,?_⟩
  intro t
  let r : {r : ℝ // 0 < r} := ⟨|t|+1,by positivity⟩
  have htr : |t| < r := by dsimp [r]; linarith
  have hlocal : g =ᶠ[𝓝 t] f r := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds htr] with u hu
    exact heq ⟨|u|+1,by positivity⟩ r (by simp) hu
  have hgt : g t = f r t := hlocal.self_of_nhds
  rw [hgt]
  exact (hf r t (abs_lt.mp htr)).congr_of_eventuallyEq hlocal

theorem global_solution_of_smooth_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (V : E → E) (x₀ : E)
    (hc : HasCompactSupport V) (hV : ContDiff ℝ ∞ V) :
    ∃ f : ℝ → E, f 0 = x₀ ∧ ∀ t, HasDerivAt f (V (f t)) t := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hV (by simp)
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuous hV.continuous
  exact global_solution_of_bounded_lipschitz V x₀ ⟨max L 0,le_max_right _ _⟩ K
    (fun x => (hL x).trans (le_max_left _ _)) hK

end KempfNess.CompactFlow
