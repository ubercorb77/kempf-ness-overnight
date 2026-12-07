import KempfNess.GramNormal

/-!
# Schur inequality and equality for positive definite Gram matrices

Source: reference notes, printed page 4, section 3.1 and Proposition 3.1.
-/

namespace KempfNess.Schur

open Matrix Realization GramNormal
open scoped Topology ComplexOrder

noncomputable def regularizedDiagonal {n : ℕ} (l : Fin n → ℂ) (t : ℝ) :
    KempfNess.Realization n n n where
  A := Matrix.diagonal l
  B := (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  C := (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

theorem regularizedDiagonal_minimal {n : ℕ} (l : Fin n → ℂ) (t : ℝ) (ht : t ≠ 0) :
    (regularizedDiagonal l t).Minimal := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  constructor
  · let c : Fin n → (ℕ × Fin n) →₀ ℂ := fun i => Finsupp.single (0, i) 1
    apply controllable_of_reachFrame_det_ne_zero _ c
    have he : (regularizedDiagonal l t).reachFrame c =
        (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp [reachFrame, c, reachMap_single, reachableColumn, regularizedDiagonal]
    rw [he, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ htC
  · intro x hx
    have he := hx 0
    change (((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (Matrix.diagonal l) ^ 0) *ᵥ x = 0 at he
    simp only [pow_zero, Matrix.mul_one, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at he
    exact (smul_eq_zero.mp he).resolve_left htC

theorem regularizedDiagonal_balanced {n : ℕ} (l : Fin n → ℂ) (t : ℝ) :
    (regularizedDiagonal l t).MomentZero := by
  change (regularizedDiagonal l t).moment = 0
  have hd : Matrix.diagonal l * (Matrix.diagonal l)ᴴ =
      (Matrix.diagonal l)ᴴ * Matrix.diagonal l := by
    rw [Master.diagonal_conjTranspose_function]
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  simp only [moment, regularizedDiagonal]
  rw [hd, sub_self]
  simp [Matrix.conjTranspose_smul]

theorem regularized_energy_continuous {n : ℕ} (l : Fin n → ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Continuous (fun t : ℝ => (gauge g (regularizedDiagonal l t)).energy) := by
  simp only [energy_eq_sum_norm_sq, Realization.gauge, regularizedDiagonal, conjugate,
    Matrix.mul_apply, Matrix.smul_apply]
  fun_prop

theorem regularized_energy_zero {n : ℕ} (l : Fin n → ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g (regularizedDiagonal l 0)).energy =
      (KempfNess.frobenius (conjugate g (Matrix.diagonal l))
        (conjugate g (Matrix.diagonal l))).re := by
  simp [energy, Realization.frobenius, regularizedDiagonal, Realization.gauge, KempfNess.frobenius]

theorem diagonal_frobenius {n : ℕ} (l : Fin n → ℂ) :
    (KempfNess.frobenius (Matrix.diagonal l) (Matrix.diagonal l)).re =
      ∑ i, Complex.normSq (l i) := by
  rw [KempfNess.frobenius_self_re]
  simp [Matrix.diagonal, apply_ite]

theorem conjugate_diagonal_frobenius_lower_bound {n : ℕ} (l : Fin n → ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ∑ i, Complex.normSq (l i) ≤
      (KempfNess.frobenius (conjugate g (Matrix.diagonal l))
        (conjugate g (Matrix.diagonal l))).re := by
  have h0 : Continuous (fun t : ℝ => (regularizedDiagonal l t).energy) := by
    simpa only [gauge_one] using regularized_energy_continuous l 1
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (regularizedDiagonal l t).energy ≤ (gauge g (regularizedDiagonal l t)).energy := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact minimal_balanced_global_minimum _ (regularizedDiagonal_minimal l t (ne_of_gt ht))
      (regularizedDiagonal_balanced l t) g
  haveI : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  have hlim : (regularizedDiagonal l 0).energy ≤
      (gauge g (regularizedDiagonal l 0)).energy := le_of_tendsto_of_tendsto
    (b := 𝓝[>] (0 : ℝ))
    (h0.continuousAt.tendsto.mono_left inf_le_left)
    ((regularized_energy_continuous l g).continuousAt.tendsto.mono_left inf_le_left) he
  have hb : (regularizedDiagonal l 0).energy = ∑ i, Complex.normSq (l i) := by
    have h := regularized_energy_zero l 1
    simpa [gauge_one, conjugate, diagonal_frobenius] using h
  simpa only [hb, regularized_energy_zero] using hlim

theorem trace_conjugate {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix.trace (conjugate g X) = Matrix.trace X := by
  rw [conjugate, Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem conjugate_diagonal_frobenius_eq_iff {n : ℕ} (l : Fin n → ℂ)
    (hl : Function.Injective l) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (KempfNess.frobenius (conjugate g (Matrix.diagonal l))
      (conjugate g (Matrix.diagonal l))).re = ∑ i, Complex.normSq (l i) ↔
      frameGram g = Matrix.diagonal (fun i => frameGram g i i) := by
  constructor
  · intro he
    have hm : (gauge g (regularizedDiagonal l 0)).MomentZero := by
      apply momentZero_of_energy_minimum
      intro q
      rw [← gauge_mul, regularized_energy_zero, regularized_energy_zero, he]
      exact conjugate_diagonal_frobenius_lower_bound l (q * g)
    have hn : conjugate g (Matrix.diagonal l) * (conjugate g (Matrix.diagonal l))ᴴ =
        (conjugate g (Matrix.diagonal l))ᴴ * conjugate g (Matrix.diagonal l) := by
      change (gauge g (regularizedDiagonal l 0)).moment = 0 at hm
      simpa only [moment, Realization.gauge, regularizedDiagonal, Complex.ofReal_zero, zero_smul,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.conjTranspose_zero, add_zero, sub_zero,
        sub_eq_zero] using hm
    exact normal_implies_diagonal_gram g l hl hn
  · intro hd
    rw [KempfNess.frobenius_eq_trace, adjoint_conjugate_of_diagonal_gram g l hd,
      conjugate_mul, trace_conjugate, ← KempfNess.frobenius_eq_trace, diagonal_frobenius]

noncomputable def positiveSqrtGauge {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) : (Matrix (Fin n) (Fin n) ℂ)ˣ := hG.posDef_sqrt.isUnit.unit

theorem positiveSqrtGauge_gram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) : frameGram (positiveSqrtGauge G hG) = G := by
  simp only [frameGram, positiveSqrtGauge, hG.posDef_sqrt.isUnit.unit_spec,
    hG.posDef_sqrt.isHermitian.eq, hG.posSemidef.sqrt_mul_self]

theorem positiveSqrtGauge_conjugate {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) (l : Fin n → ℂ) :
    conjugate (positiveSqrtGauge G hG) (Matrix.diagonal l) =
      hG.posSemidef.sqrt * Matrix.diagonal l * hG.posSemidef.sqrt⁻¹ := by
  simp only [conjugate, Matrix.coe_units_inv, positiveSqrtGauge,
    hG.posDef_sqrt.isUnit.unit_spec]

theorem positive_gram_schur_inequality {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) (l : Fin n → ℂ) :
    ∑ i, ‖l i‖ ^ 2 ≤
      (KempfNess.frobenius (hG.posSemidef.sqrt * Matrix.diagonal l * hG.posSemidef.sqrt⁻¹)
        (hG.posSemidef.sqrt * Matrix.diagonal l * hG.posSemidef.sqrt⁻¹)).re := by
  simpa only [positiveSqrtGauge_conjugate, Complex.normSq_eq_norm_sq] using
    conjugate_diagonal_frobenius_lower_bound l (positiveSqrtGauge G hG)

theorem positive_gram_schur_equality_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) (l : Fin n → ℂ) (hl : Function.Injective l) :
    (KempfNess.frobenius (hG.posSemidef.sqrt * Matrix.diagonal l * hG.posSemidef.sqrt⁻¹)
      (hG.posSemidef.sqrt * Matrix.diagonal l * hG.posSemidef.sqrt⁻¹)).re =
      ∑ i, ‖l i‖ ^ 2 ↔ G = Matrix.diagonal (fun i => G i i) := by
  simpa only [positiveSqrtGauge_conjugate, positiveSqrtGauge_gram,
    Complex.normSq_eq_norm_sq] using
    conjugate_diagonal_frobenius_eq_iff l hl (positiveSqrtGauge G hG)

end KempfNess.Schur
