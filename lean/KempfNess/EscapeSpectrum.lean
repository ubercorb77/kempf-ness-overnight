import KempfNess.BrockettCritical
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! A uniform spectral norm bound proved by compactness, with concrete determinant and off-diagonal definitions. -/

namespace KempfNess.Escape
open Matrix
open scoped Topology Matrix.Norms.Operator

noncomputable def offDiagonal {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun Y := Y - Matrix.diagonal (Matrix.diag Y)
  map_add' A B := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c A := by ext i j; by_cases h : i = j <;> simp [h]

theorem offDiagonal_apply {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    offDiagonal Y i j = if i = j then 0 else Y i j := by
  by_cases h : i = j <;> simp [offDiagonal, h]

def HasSpectrum {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) : Prop :=
  ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Y).det = ∏ i, (z - u i)

theorem hasSpectrum_smul {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (h : HasSpectrum Y u) (c : ℂ) (hc : c ≠ 0) :
    HasSpectrum (c • Y) (c • u) := by
  intro z
  have he : z • (1 : Matrix (Fin n) (Fin n) ℂ) - c • Y =
      c • ((z / c) • 1 - Y) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ z hc]
  rw [he, Matrix.det_smul, h]
  calc
    c ^ Fintype.card (Fin n) * ∏ i, (z / c - u i) =
        ∏ i, c * (z / c - u i) := by rw [Finset.prod_mul_distrib]; simp
    _ = ∏ i, (z - (c • u) i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp

theorem diagonal_zero_of_zero_spectrum {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : offDiagonal Y = 0) (hu : HasSpectrum Y 0) : Y = 0 := by
  have hd : Y = Matrix.diagonal (Matrix.diag Y) := sub_eq_zero.mp hY
  ext i j
  by_cases hij : i = j
  · subst j
    have he := hu (Y i i)
    have hz : (Y i i • (1 : Matrix (Fin n) (Fin n) ℂ) - Y).det = 0 := by
      rw [hd]
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]
      have heq : Y i i • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal (Matrix.diag Y) =
          Matrix.diagonal (fun j => Y i i - Y j j) := by
        ext a b
        by_cases hab : a = b <;> simp [hab]
      rw [heq, Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hz] at he
    simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at he
    exact pow_eq_zero he.symm
  · rw [hd]
    simp [hij]

theorem hasSpectrum_closed {n : ℕ} :
    IsClosed {p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) | HasSpectrum p.1 p.2} := by
  simp only [HasSpectrum, Set.setOf_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_eq
  · exact (continuous_const.sub continuous_fst).matrix_det
  · exact continuous_finset_prod _ (fun i _ => continuous_const.sub
      ((continuous_apply i).comp continuous_snd))

end KempfNess.Escape


namespace KempfNess.Escape
open Matrix
open scoped Topology Matrix.Norms.Operator

def spectralUnitSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ)) :=
  {p | ‖p.1‖ + ‖p.2‖ = 1 ∧ HasSpectrum p.1 p.2}

theorem spectralUnitSet_compact (n : ℕ) : IsCompact (spectralUnitSet n) := by
  have hs : IsClosed (spectralUnitSet n) :=
    (isClosed_eq (continuous_fst.norm.add continuous_snd.norm) continuous_const).inter
      hasSpectrum_closed
  apply (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ)) 1).of_isClosed_subset hs
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor <;> nlinarith [hp.1, norm_nonneg p.1, norm_nonneg p.2]

theorem spectral_unit_gap (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ p ∈ spectralUnitSet n, δ ≤ ‖offDiagonal p.1‖ + ‖p.2‖ := by
  apply (spectralUnitSet_compact n).exists_forall_le'
    (((offDiagonal (n := n)).toContinuousLinearMap.continuous.comp continuous_fst).norm.add
      continuous_snd.norm).continuousOn
  intro p hp
  have hnn : 0 ≤ ‖offDiagonal p.1‖ + ‖p.2‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply lt_of_le_of_ne hnn
  intro hzero
  have hdiag : offDiagonal p.1 = 0 := norm_eq_zero.mp
    (by nlinarith [norm_nonneg p.2, norm_nonneg (offDiagonal p.1)])
  have hu : p.2 = 0 := norm_eq_zero.mp
    (by nlinarith [norm_nonneg p.2, norm_nonneg (offDiagonal p.1)])
  have hY : p.1 = 0 := diagonal_zero_of_zero_spectrum p.1 hdiag (hu ▸ hp.2)
  have hn := hp.1
  simp only [hY, hu, norm_zero, zero_add] at hn
  norm_num at hn

theorem spectral_norm_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ),
      HasSpectrum Y u → ‖Y‖ ≤ C * (‖offDiagonal Y‖ + ‖u‖) := by
  obtain ⟨δ, hδ, hgap⟩ := spectral_unit_gap n
  refine ⟨δ⁻¹, inv_pos.mpr hδ, ?_⟩
  intro Y u hs
  by_cases hzero : Y = 0
  · simp only [hzero, norm_zero, map_zero, zero_add]
    positivity
  have ha : 0 < ‖Y‖ + ‖u‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hzero) (norm_nonneg _)
  let a : ℝ := ‖Y‖ + ‖u‖
  let c : ℂ := ((a⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    change ((a⁻¹ : ℝ) : ℂ) ≠ 0
    exact_mod_cast (inv_ne_zero (ne_of_gt ha))
  have hcnorm : ‖c‖ = a⁻¹ := by
    rw [show c = ((a⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)]
  have hp : (c • Y, c • u) ∈ spectralUnitSet n := by
    constructor
    · simp only [norm_smul, hcnorm]
      rw [← mul_add]
      exact inv_mul_cancel₀ (ne_of_gt ha)
    · exact hasSpectrum_smul Y u hs c hc
  have hg := hgap (c • Y, c • u) hp
  simp only [map_smul, norm_smul, hcnorm] at hg
  have hmul : δ * a ≤ ‖offDiagonal Y‖ + ‖u‖ := by
    have h := mul_le_mul_of_nonneg_right hg (le_of_lt ha)
    calc
      δ * a ≤ (a⁻¹ * ‖offDiagonal Y‖ + a⁻¹ * ‖u‖) * a := h
      _ = ‖offDiagonal Y‖ + ‖u‖ := by field_simp
  have hY : δ * ‖Y‖ ≤ ‖offDiagonal Y‖ + ‖u‖ := by
    calc
      δ * ‖Y‖ ≤ δ * a := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg u)) hδ.le
      _ ≤ _ := hmul
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hY)

end KempfNess.Escape

