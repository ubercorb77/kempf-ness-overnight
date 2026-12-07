import KempfNess.EscapeMoments
import KempfNess.EscapeRate
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The exact higher-moment Big-O exponent, its justified threshold and the asymptotic-limit bridge. -/

namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem normalized_power_norm_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (M e C : ℝ) (hM : 0 < M) (_he : 0 ≤ e) (hC : 0 ≤ C)
    (hs : 1 ≤ e * M) (hA : ‖A‖ ≤ C * (e * M + 1)) (k : ℕ) :
    ‖((M⁻¹ : ℂ) ^ 2) • A ^ k‖ ≤
      (2 * C) ^ k * (e ^ k * M ^ ((k : ℝ) - 2)) := by
  have hb : ‖A‖ ≤ 2 * C * e * M := by
    calc
      ‖A‖ ≤ C * (e * M + 1) := hA
      _ ≤ C * (2 * (e * M)) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ = _ := by ring
  have hp := (native_matrix_pow_norm_le A k).trans (pow_le_pow_left₀ (norm_nonneg _) hb k)
  rw [norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  rw [Real.rpow_sub hM, Real.rpow_natCast, Real.rpow_two]
  calc
    (M⁻¹) ^ 2 * ‖A ^ k‖ ≤ (M⁻¹) ^ 2 * (2 * C * e * M) ^ k :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = (2 * C) ^ k * (e ^ k * (M ^ k / M ^ 2)) := by
      simp only [mul_pow]
      field_simp
      ring

theorem power_law_scalar_bound (e M a b g : ℝ) (he : 0 < e) (hM : 0 < M)
    (ha : 0 < a) (hlo : a ≤ M * e ^ g) (hhi : M * e ^ g ≤ b) (k : ℕ) :
    e ^ k * M ^ ((k : ℝ) - 2) ≤
      max (a ^ ((k : ℝ) - 2)) (b ^ ((k : ℝ) - 2)) *
        e ^ ((k : ℝ) - g * ((k : ℝ) - 2)) := by
  let d : ℝ := (k : ℝ) - 2
  have hscale : 0 < M * e ^ g := mul_pos hM (Real.rpow_pos_of_pos he _)
  have hdpow : (M * e ^ g) ^ d ≤ max (a ^ d) (b ^ d) := by
    by_cases hd : 0 ≤ d
    · exact (Real.rpow_le_rpow hscale.le hhi hd).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hlo (le_of_not_ge hd)).trans (le_max_left _ _)
  have hid : e ^ k * M ^ d = (M * e ^ g) ^ d * e ^ ((k : ℝ) - g * d) := by
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg he.le _), ← Real.rpow_mul he.le,
      mul_assoc, ← Real.rpow_add he]
    rw [show g * d + ((k : ℝ) - g * d) = (k : ℝ) by ring, Real.rpow_natCast]
    ring
  change e ^ k * M ^ d ≤ max (a ^ d) (b ^ d) * e ^ ((k : ℝ) - g * d)
  rw [hid]
  exact mul_le_mul_of_nonneg_right hdpow (Real.rpow_nonneg he.le _)

theorem positive_scale_bounds_of_tendsto {α : Type*} {l : Filter α}
    (s : α → ℝ) (L : ℝ) (hL : 0 < L) (hs : Tendsto s l (𝓝 L)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ t in l, a ≤ s t ∧ s t ≤ b := by
  refine ⟨L / 2, 2 * L, by positivity, by positivity, ?_⟩
  filter_upwards [hs.eventually_const_lt (by linarith : L / 2 < L),
    hs.eventually_lt_const (by linarith : L < 2 * L)] with t hlow hhigh
  exact ⟨hlow.le, hhigh.le⟩

end KempfNess.Escape


namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem scaled_left_diagonal_moment {n : ℕ} (u : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (k : ℕ) :
    (a • E) * Matrix.diagonal (fun i => u i ^ k) * (a • E)ᵀ =
      a ^ 2 • (E * Matrix.diagonal (fun i => u i ^ k) * Eᵀ) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

theorem critical_power_law_bigO {n : ℕ} {α : Type*} {l : Filter α}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ) (g a b₀ : ℝ) (ha : 0 < a) (hb₀ : 0 < b₀)
    (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t))
    (hlaw : ∀ᶠ t in l, a ≤ ‖E t‖ * ‖epsilon t‖ ^ g ∧
      ‖E t‖ * ‖epsilon t‖ ^ g ≤ b₀) (k : ℕ) :
    Asymptotics.IsBigO l (fun t => (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ *
      Matrix.diagonal (fun i => u i ^ k) * (((‖E t‖)⁻¹ : ℂ) • E t))
      (fun t => ‖epsilon t‖ ^ ((k : ℝ) - g * ((k : ℝ) - 2))) ∧
    Asymptotics.IsBigO l (fun t => (((‖E t‖)⁻¹ : ℂ) • E t) *
      Matrix.diagonal (fun i => v i ^ k) * (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ)
      (fun t => ‖epsilon t‖ ^ ((k : ℝ) - g * ((k : ℝ) - 2))) := by
  obtain ⟨C,hC,hbound⟩ := both_critical_spectral_bounds u v hu hv b
  have hs := critical_control_parameter_tendsto_atTop u v hu hv b epsilon E hescape hc
  let K : ℝ := (2 * C) ^ k * max (a ^ ((k : ℝ) - 2)) (b₀ ^ ((k : ℝ) - 2))
  have hK : 0 < K := mul_pos (pow_pos (mul_pos (by norm_num) hC) _)
    (lt_of_lt_of_le (Real.rpow_pos_of_pos hb₀ _) (le_max_right _ _))
  have hall : ∀ᶠ t in l,
      ‖(((‖E t‖)⁻¹ : ℂ) • E t)ᵀ * Matrix.diagonal (fun i => u i ^ k) *
        (((‖E t‖)⁻¹ : ℂ) • E t)‖ ≤ K * ‖epsilon t‖ ^ ((k : ℝ) - g * ((k : ℝ) - 2)) ∧
      ‖(((‖E t‖)⁻¹ : ℂ) • E t) * Matrix.diagonal (fun i => v i ^ k) *
        (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ‖ ≤ K * ‖epsilon t‖ ^ ((k : ℝ) - g * ((k : ℝ) - 2)) := by
    filter_upwards [hc, hlaw, hs.eventually_ge_atTop 1, hescape.eventually_gt_atTop 0]
      with t hct hlt hst hEt
    have hepos : 0 < ‖epsilon t‖ := by
      by_contra he
      have hez : ‖epsilon t‖ = 0 := le_antisymm (le_of_not_gt he) (norm_nonneg _)
      rw [hez, zero_mul] at hst
      norm_num at hst
    have hp := power_law_scalar_bound ‖epsilon t‖ ‖E t‖ a b₀ g hepos hEt ha hlt.1 hlt.2 k
    have hpoint : ∀ A : Matrix (Fin n) (Fin n) ℂ,
        ‖A‖ ≤ C * (‖epsilon t‖ * ‖E t‖ + 1) →
        ‖(((‖E t‖)⁻¹ : ℂ) ^ 2) • A ^ k‖ ≤
          K * ‖epsilon t‖ ^ ((k : ℝ) - g * ((k : ℝ) - 2)) := by
      intro A hA
      calc
        ‖(((‖E t‖)⁻¹ : ℂ) ^ 2) • A ^ k‖ ≤
            (2 * C) ^ k * (‖epsilon t‖ ^ k * ‖E t‖ ^ ((k : ℝ) - 2)) :=
          normalized_power_norm_bound A _ _ C hEt hepos.le hC.le hst hA k
        _ ≤ (2 * C) ^ k * (max (a ^ ((k : ℝ) - 2)) (b₀ ^ ((k : ℝ) - 2)) *
            ‖epsilon t‖ ^ ((k : ℝ) - g * ((k : ℝ) - 2))) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = K * ‖epsilon t‖ ^ ((k : ℝ) - g * ((k : ℝ) - 2)) := by dsimp [K]; ring
    have hb := hbound (epsilon t) (E t) hct.1 hct.2
    constructor
    · rw [scaled_diagonal_moment, diagonal_moment_pow u (E t) hct.1 k]
      exact hpoint _ hb.1
    · have hpv := diagonal_moment_pow v (E t)ᵀ (transpose_mem_specialOrthogonal _ hct.1) k
      rw [Matrix.transpose_transpose] at hpv
      rw [scaled_left_diagonal_moment, hpv]
      exact hpoint _ hb.2
  constructor
  · apply Asymptotics.isBigO_iff'.mpr
    refine ⟨K,hK,?_⟩
    filter_upwards [hall] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (epsilon t)) _)] using ht.1
  · apply Asymptotics.isBigO_iff'.mpr
    refine ⟨K,hK,?_⟩
    filter_upwards [hall] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (epsilon t)) _)] using ht.2

end KempfNess.Escape


namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem critical_power_law_exponent_gt_one {n : ℕ} {α : Type*} {l : Filter α} [l.NeBot]
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ) (g B : ℝ) (hB : 0 ≤ B)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t))
    (hlaw : ∀ᶠ t in l, ‖E t‖ * ‖epsilon t‖ ^ g ≤ B) : 1 < g := by
  by_contra hnot
  have hg : g ≤ 1 := le_of_not_gt hnot
  have hs := critical_control_parameter_tendsto_atTop u v hu hv b epsilon E hescape hc
  have he : Tendsto (fun t => ‖epsilon t‖) l (𝓝 0) := by simpa using hepsilon.norm
  have hfalse : ∀ᶠ t in l, False := by
    filter_upwards [hlaw, hs.eventually_ge_atTop 1, hs.eventually_ge_atTop (B + 1),
      he.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with t hlt hst hbig hsmall
    have hepos : 0 < ‖epsilon t‖ := by
      by_contra he0
      have hez : ‖epsilon t‖ = 0 := le_antisymm (le_of_not_gt he0) (norm_nonneg _)
      rw [hez, zero_mul] at hst
      norm_num at hst
    have hp : ‖epsilon t‖ ^ (1 - g) ≤ 1 :=
      Real.rpow_le_one hepos.le hsmall.le (sub_nonneg.mpr hg)
    have hid : ‖epsilon t‖ * ‖E t‖ =
        (‖E t‖ * ‖epsilon t‖ ^ g) * ‖epsilon t‖ ^ (1 - g) := by
      rw [mul_assoc, ← Real.rpow_add hepos, show g + (1 - g) = 1 by ring, Real.rpow_one]
      ring
    have hbound : ‖epsilon t‖ * ‖E t‖ ≤ B := by
      calc
        ‖epsilon t‖ * ‖E t‖ = (‖E t‖ * ‖epsilon t‖ ^ g) * ‖epsilon t‖ ^ (1 - g) := hid
        _ ≤ B * ‖epsilon t‖ ^ (1 - g) :=
          mul_le_mul_of_nonneg_right hlt (Real.rpow_nonneg hepos.le _)
        _ ≤ B := mul_le_of_le_one_right hB hp
    linarith
  obtain ⟨t,ht⟩ := hfalse.exists
  exact ht

theorem critical_power_law_higher_limits {n : ℕ} {α : Type*} {l : Filter α} [l.NeBot]
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ) (g a b₀ : ℝ) (ha : 0 < a) (hb₀ : 0 < b₀)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t))
    (hlaw : ∀ᶠ t in l, a ≤ ‖E t‖ * ‖epsilon t‖ ^ g ∧
      ‖E t‖ * ‖epsilon t‖ ^ g ≤ b₀) :
    1 < g ∧ ∀ k : ℕ, (k : ℝ) < 2 * g / (g - 1) →
      Tendsto (fun t => (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ *
        Matrix.diagonal (fun i => u i ^ k) * (((‖E t‖)⁻¹ : ℂ) • E t)) l (𝓝 0) ∧
      Tendsto (fun t => (((‖E t‖)⁻¹ : ℂ) • E t) *
        Matrix.diagonal (fun i => v i ^ k) * (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ) l (𝓝 0) := by
  have hg := critical_power_law_exponent_gt_one u v hu hv b epsilon E g b₀ hb₀.le
    hepsilon hescape hc (hlaw.mono (fun _ h => h.2))
  refine ⟨hg,?_⟩
  intro k hk
  have hdelta : 0 < (k : ℝ) - g * ((k : ℝ) - 2) := by
    have hprod := (lt_div_iff₀ (sub_pos.mpr hg)).mp hk
    nlinarith
  have he : Tendsto (fun t => ‖epsilon t‖) l (𝓝 0) := by simpa using hepsilon.norm
  have hpow : Tendsto (fun t => ‖epsilon t‖ ^ ((k : ℝ) - g * ((k : ℝ) - 2))) l (𝓝 0) := by
    simpa only [Real.zero_rpow (ne_of_gt hdelta)] using he.rpow_const (Or.inr hdelta.le)
  have ho := critical_power_law_bigO u v hu hv b epsilon E g a b₀ ha hb₀ hescape hc hlaw k
  exact ⟨ho.1.trans_tendsto hpow, ho.2.trans_tendsto hpow⟩

theorem escape_power_law_direction_moments {n : ℕ} {α : Type*} {l : Filter α} [l.NeBot]
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin n) ℂ)
    (g a b₀ : ℝ) (ha : 0 < a) (hb₀ : 0 < b₀)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t))
    (hlaw : ∀ᶠ t in l, a ≤ ‖E t‖ * ‖epsilon t‖ ^ g ∧
      ‖E t‖ * ‖epsilon t‖ ^ g ≤ b₀)
    (hF : Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) • E t) l (𝓝 F)) :
    ‖F‖ = 1 ∧ 1 < g ∧ ∀ k : ℕ, (k : ℝ) < 2 * g / (g - 1) →
      Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0 ∧
      F * Matrix.diagonal (fun i => v i ^ k) * Fᵀ = 0 := by
  have hh := critical_power_law_higher_limits u v hu hv b epsilon E g a b₀ ha hb₀
    hepsilon hescape hc hlaw
  refine ⟨normalized_direction_norm_one E F hescape hF,hh.1,?_⟩
  intro k hk
  have hz := hh.2 k hk
  have hFt : Tendsto (fun t => (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ) l (𝓝 Fᵀ) :=
    (continuous_id.matrix_transpose.tendsto F).comp hF
  exact ⟨tendsto_nhds_unique ((hFt.mul_const _).mul hF) hz.1,
    tendsto_nhds_unique ((hF.mul_const _).mul hFt) hz.2⟩

theorem escape_asymptotic_direction_moments {n : ℕ} {α : Type*} {l : Filter α} [l.NeBot]
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin n) ℂ)
    (g L : ℝ) (hL : 0 < L)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t))
    (hlaw : Tendsto (fun t => ‖E t‖ * ‖epsilon t‖ ^ g) l (𝓝 L))
    (hF : Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) • E t) l (𝓝 F)) :
    ‖F‖ = 1 ∧ 1 < g ∧ ∀ k : ℕ, (k : ℝ) < 2 * g / (g - 1) →
      Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0 ∧
      F * Matrix.diagonal (fun i => v i ^ k) * Fᵀ = 0 := by
  obtain ⟨a,b₀,ha,hb₀,hbounds⟩ := positive_scale_bounds_of_tendsto _ L hL hlaw
  exact escape_power_law_direction_moments u v hu hv b epsilon E F g a b₀ ha hb₀
    hepsilon hescape hc hbounds hF

end KempfNess.Escape

