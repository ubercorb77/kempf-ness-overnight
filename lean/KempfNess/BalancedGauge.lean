import KempfNess.BalancedEmbedding
import KempfNess.SymmetricExistence

/-!
# Smooth maps into the balanced locus and fixed unitary gauge maps

A map into the balanced manifold is smooth exactly when its actual ambient
inclusion is smooth. A fixed unitary gauge preserves the locus and acts
smoothly in the constructed atlas. The smooth transfer quotient is a separate
construction.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem contMDiff_balanced_iff {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    {n m p : ℕ} {r : WithTop ℕ∞} (f : M → BalancedLocus n m p) :
    ContMDiff I (𝓘(ℝ, BalancedModel n m p)) r f ↔
      ContMDiff I (𝓘(ℝ, Ambient n m p)) r (fun x => (f x).val) := by
  constructor
  · intro hf
    exact ((balanced_inclusion_contMDiff n m p).of_le le_top).comp hf
  · intro hf x
    apply contMDiffAt_iff_target.mpr
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt, ?_⟩
    have hc := (((balancedAmbientChart_spec (f x)).2.2.2.2.1.snd).of_le
      (show r ≤ ⊤ from le_top)).contMDiff
    have hh := hc.contMDiffAt.comp x (hf x)
    simpa only [mfld_simps, balanced_chartAt, Function.comp_def, balancedChart_apply] using hh

noncomputable def balancedGauge {n m p : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (v : BalancedLocus n m p) : BalancedLocus n m p :=
  ⟨(gauge g (balancedRealization v)).coordinates,
    minimal_gauge (balancedRealization v) v.property.1 g,
    momentZero_gauge_unitary (balancedRealization v) v.property.2 g hu⟩

theorem balancedGauge_coe {n m p : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (v : BalancedLocus n m p) :
    (balancedGauge g hu v).val = (gauge g (balancedRealization v)).coordinates := rfl

theorem gauge_coordinates_contDiff {n m p : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ContDiff ℝ ⊤ (fun x : Ambient n m p =>
      (gauge g ((coordinateEquiv n m p).symm x)).coordinates) := by
  change ContDiff ℝ ⊤ (fun x : Ambient n m p =>
    ((g : Matrix (Fin n) (Fin n) ℂ) * x.1 * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ),
      (g : Matrix (Fin n) (Fin n) ℂ) * x.2.1,
      x.2.2 * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)))
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    fun_prop
  · apply ContDiff.prodMk
    · apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      simp only [Matrix.mul_apply]
      fun_prop
    · apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      simp only [Matrix.mul_apply]
      fun_prop

theorem balancedGauge_contMDiff {n m p : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    ContMDiff (𝓘(ℝ, BalancedModel n m p)) (𝓘(ℝ, BalancedModel n m p)) ⊤
      (balancedGauge (m := m) (p := p) g hu) := by
  apply (contMDiff_balanced_iff _ _).mpr
  exact (gauge_coordinates_contDiff g).contMDiff.comp (balanced_inclusion_contMDiff n m p)

theorem balancedGauge_one {n m p : ℕ} (v : BalancedLocus n m p) :
    balancedGauge 1 (by simp) v = v := by
  apply Subtype.ext
  change (gauge 1 (balancedRealization v)).coordinates = v.val
  rw [gauge_one, balancedRealization_coordinates]

theorem balancedGauge_comp {n m p : ℕ}
    (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (hh : (h : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑h⁻¹)
    (hgh : (g * h : (Matrix (Fin n) (Fin n) ℂ)ˣ).valᴴ = ↑(g * h)⁻¹)
    (v : BalancedLocus n m p) :
    balancedGauge g hg (balancedGauge h hh v) = balancedGauge (g * h) hgh v := by
  apply Subtype.ext
  change (gauge g (gauge h (balancedRealization v))).coordinates =
    (gauge (g * h) (balancedRealization v)).coordinates
  rw [gauge_mul]

end KempfNess.Realization
