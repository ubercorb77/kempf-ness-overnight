import KempfNess.EscapePowers

/-! Actual normalized escape directions have norm one and both weighted moment families vanish through order two. -/

namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem scaled_tendsto_zero_of_bound {n : ℕ} {α : Type*} {l : Filter α}
    (Y : α → Matrix (Fin n) (Fin n) ℂ) (r e : α → ℝ) (C : ℝ)
    (hr : Tendsto r l atTop) (he : Tendsto e l (𝓝 0))
    (hb : ∀ᶠ t in l, ‖Y t‖ ≤ C * (e t * r t + 1)) :
    Tendsto (fun t => ((r t)⁻¹ : ℂ) • Y t) l (𝓝 0) := by
  have hinv : Tendsto (fun t => (r t)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hlim : Tendsto (fun t => C * (e t + (r t)⁻¹)) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (he.add hinv)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hb, hr.eventually_gt_atTop 0] with t ht hpos
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  calc
    (r t)⁻¹ * ‖Y t‖ ≤ (r t)⁻¹ * (C * (e t * r t + 1)) :=
      mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hpos.le)
    _ = C * (e t + (r t)⁻¹) := by field_simp

theorem critical_scaled_sandwiches_tendsto_zero {n : ℕ} {α : Type*} {l : Filter α}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t)) :
    Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) • ((E t)ᵀ * Matrix.diagonal u * E t)) l (𝓝 0) ∧
    Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) • (E t * Matrix.diagonal v * (E t)ᵀ)) l (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := both_critical_spectral_bounds u v hu hv b
  have he : Tendsto (fun t => ‖epsilon t‖) l (𝓝 0) := by simpa using hepsilon.norm
  constructor
  · apply scaled_tendsto_zero_of_bound _ (fun t => ‖E t‖) (fun t => ‖epsilon t‖) C hescape he
    filter_upwards [hc] with t ht
    exact (hb (epsilon t) (E t) ht.1 ht.2).1
  · apply scaled_tendsto_zero_of_bound _ (fun t => ‖E t‖) (fun t => ‖epsilon t‖) C hescape he
    filter_upwards [hc] with t ht
    exact (hb (epsilon t) (E t) ht.1 ht.2).2

theorem scaled_diagonal_moment {n : ℕ} (u : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (k : ℕ) :
    (a • E)ᵀ * Matrix.diagonal (fun i => u i ^ k) * (a • E) =
      a ^ 2 • (Eᵀ * Matrix.diagonal (fun i => u i ^ k) * E) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

theorem first_three_moments_tendsto_zero {n : ℕ} {α : Type*} {l : Filter α}
    (u : Fin n → ℂ) (E : α → Matrix (Fin n) (Fin n) ℂ) (a : α → ℂ)
    (ha : Tendsto a l (𝓝 0))
    (hE : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ)
    (hY : Tendsto (fun t => a t • ((E t)ᵀ * Matrix.diagonal u * E t)) l (𝓝 0))
    (k : ℕ) (hk : k ≤ 2) :
    Tendsto (fun t => (a t • E t)ᵀ * Matrix.diagonal (fun i => u i ^ k) *
      (a t • E t)) l (𝓝 0) := by
  have heq : (fun t => (a t • E t)ᵀ * Matrix.diagonal (fun i => u i ^ k) *
      (a t • E t)) =ᶠ[l] (fun t => a t ^ 2 • ((E t)ᵀ * Matrix.diagonal u * E t) ^ k) := by
    filter_upwards [hE] with t ht
    rw [scaled_diagonal_moment, diagonal_moment_pow u (E t) ht k]
  apply (tendsto_congr' heq).mpr
  interval_cases k
  · simpa using (ha.pow 2).smul_const (1 : Matrix (Fin n) (Fin n) ℂ)
  · simpa only [pow_one, pow_two, smul_smul, zero_smul] using ha.smul hY
  · simpa only [smul_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hY.pow 2

end KempfNess.Escape


namespace KempfNess.Escape
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem critical_normalized_moments_tendsto_zero {n : ℕ} {α : Type*} {l : Filter α}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t)) (k : ℕ) (hk : k ≤ 2) :
    Tendsto (fun t => (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ *
      Matrix.diagonal (fun i => u i ^ k) * (((‖E t‖)⁻¹ : ℂ) • E t)) l (𝓝 0) ∧
    Tendsto (fun t => (((‖E t‖)⁻¹ : ℂ) • E t) *
      Matrix.diagonal (fun i => v i ^ k) * (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ) l (𝓝 0) := by
  have ha : Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ)) l (𝓝 0) := by
    simpa only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_zero] using
      (tendsto_inv_atTop_zero.comp hescape).ofReal
  have hs := critical_scaled_sandwiches_tendsto_zero u v hu hv b epsilon E hepsilon hescape hc
  have hE : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ := hc.mono (fun _ h => h.1)
  constructor
  · exact first_three_moments_tendsto_zero u E _ ha hE hs.1 k hk
  · have hEt : ∀ᶠ t in l, (E t)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ :=
      hE.mono (fun t ht => transpose_mem_specialOrthogonal (E t) ht)
    have hz : Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) •
        (((E t)ᵀ)ᵀ * Matrix.diagonal v * (E t)ᵀ)) l (𝓝 0) := by
      simpa only [Matrix.transpose_transpose] using hs.2
    simpa only [Matrix.transpose_smul, Matrix.transpose_transpose] using
      first_three_moments_tendsto_zero v (fun t => (E t)ᵀ) _ ha hEt hz k hk

theorem normalized_direction_norm_one {n : ℕ} {α : Type*} {l : Filter α} [l.NeBot]
    (E : α → Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin n) ℂ)
    (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hF : Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) • E t) l (𝓝 F)) : ‖F‖ = 1 := by
  have hn : (fun t => ‖((‖E t‖)⁻¹ : ℂ) • E t‖) =ᶠ[l] (fun _ => (1 : ℝ)) := by
    filter_upwards [hescape.eventually_gt_atTop 0] with t ht
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, inv_mul_cancel₀ (ne_of_gt ht)]
  exact tendsto_nhds_unique (hF.norm.congr' hn) tendsto_const_nhds

theorem escape_direction_moments {n : ℕ} {α : Type*} {l : Filter α} [l.NeBot]
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (b : Matrix (Fin n) (Fin n) ℂ) (epsilon : α → ℂ)
    (E : α → Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin n) ℂ)
    (hepsilon : Tendsto epsilon l (𝓝 0)) (hescape : Tendsto (fun t => ‖E t‖) l atTop)
    (hc : ∀ᶠ t in l, E t ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧
      Brockett.IsCritical u v (epsilon t • b) (E t))
    (hF : Tendsto (fun t => ((‖E t‖)⁻¹ : ℂ) • E t) l (𝓝 F)) :
    ‖F‖ = 1 ∧ ∀ k : ℕ, k ≤ 2 →
      Fᵀ * Matrix.diagonal (fun i => u i ^ k) * F = 0 ∧
      F * Matrix.diagonal (fun i => v i ^ k) * Fᵀ = 0 := by
  refine ⟨normalized_direction_norm_one E F hescape hF, ?_⟩
  intro k hk
  have hz := critical_normalized_moments_tendsto_zero u v hu hv b epsilon E
    hepsilon hescape hc k hk
  have hFt : Tendsto (fun t => (((‖E t‖)⁻¹ : ℂ) • E t)ᵀ) l (𝓝 Fᵀ) :=
    (continuous_id.matrix_transpose.tendsto F).comp hF
  exact ⟨tendsto_nhds_unique ((hFt.mul_const _).mul hF) hz.1,
    tendsto_nhds_unique ((hF.mul_const _).mul hFt) hz.2⟩

end KempfNess.Escape

