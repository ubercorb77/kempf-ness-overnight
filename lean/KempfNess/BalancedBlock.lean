import KempfNess.GeneralBalance
import Mathlib.Tactic

/-! Balanced invariant input blocks split orthogonally and contain the outputs. -/

namespace KempfNess.Realization

open Matrix

theorem balanced_input_invariant_block_splits {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (S : Finset (Fin n))
    (hA : ∀ i, i ∉ S → ∀ j, j ∈ S → v.A i j = 0)
    (hB : ∀ i, i ∉ S → ∀ b, v.B i b = 0) :
    (∀ i, i ∈ S → ∀ j, j ∉ S → v.A i j = 0) ∧
      (∀ a j, j ∉ S → v.C a j = 0) := by
  classical
  let d : Fin n → ℝ := fun i => if i ∈ S then 0 else -1
  have hn : ∀ index : EnergyIndex n m p,
      0 ≤ energyExponent d index * v.energyWeight index := by
    rintro ((⟨i, j⟩ | ⟨i, b⟩) | ⟨a, j⟩)
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [energyExponent, energyWeight, d, hi, hj]
      · simp only [energyExponent, energyWeight, d, if_pos hi, if_neg hj]
        exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
      · simp [energyExponent, energyWeight, d, hi, hj, hA i hi j hj]
      · simp [energyExponent, energyWeight, d, hi, hj]
    · by_cases hi : i ∈ S
      · simp [energyExponent, energyWeight, d, hi]
      · simp [energyExponent, energyWeight, d, hi, hB i hi b]
    · by_cases hj : j ∈ S
      · simp [energyExponent, energyWeight, d, hj]
      · simp only [energyExponent, energyWeight, d, if_neg hj]
        exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hs := balanced_diagonal_slope_zero v hv d
  have hz : ∀ index : EnergyIndex n m p,
      energyExponent d index * v.energyWeight index = 0 := by
    intro index
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun index _ => hn index)).mp hs index (Finset.mem_univ _)
  constructor
  · intro i hi j hj
    have he : 2 * Complex.normSq (v.A i j) = 0 := by
      simpa [energyExponent, energyWeight, d, hi, hj] using hz (.inl (.inl (i, j)))
    apply Complex.normSq_eq_zero.mp
    linarith
  · intro a j hj
    have he : 2 * Complex.normSq (v.C a j) = 0 := by
      simpa [energyExponent, energyWeight, d, hj] using hz (.inr (a, j))
    apply Complex.normSq_eq_zero.mp
    linarith

theorem balanced_output_coinvariant_block_splits {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) (S : Finset (Fin n))
    (hA : ∀ i, i ∈ S → ∀ j, j ∉ S → v.A i j = 0)
    (hC : ∀ a j, j ∉ S → v.C a j = 0) :
    (∀ i, i ∉ S → ∀ j, j ∈ S → v.A i j = 0) ∧
      (∀ i, i ∉ S → ∀ b, v.B i b = 0) := by
  have hd : v.dual.MomentZero := by
    unfold MomentZero at hv ⊢
    rw [moment_dual, hv, neg_zero]
  have hAd : ∀ i, i ∉ S → ∀ j, j ∈ S → v.dual.A i j = 0 := by
    intro i hi j hj
    simp only [dual, Matrix.conjTranspose_apply, hA j hj i hi, star_zero]
  have hBd : ∀ i, i ∉ S → ∀ a, v.dual.B i a = 0 := by
    intro i hi a
    simp only [dual, Matrix.conjTranspose_apply, hC a i hi, star_zero]
  obtain ⟨ha, hb⟩ := balanced_input_invariant_block_splits v.dual hd S hAd hBd
  constructor
  · intro i hi j hj
    have h := ha j hj i hi
    change star (v.A i j) = 0 at h
    exact star_eq_zero.mp h
  · intro i hi b
    have h := hb b i hi
    change star (v.B i b) = 0 at h
    exact star_eq_zero.mp h

noncomputable def coordinateProjection {n : ℕ} (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => if i ∈ S then 1 else 0

theorem coordinateProjection_mul_entry {n q : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin n) (Fin q) ℂ) (i : Fin n) (j : Fin q) :
    (coordinateProjection S * M) i j = if i ∈ S then M i j else 0 := by
  by_cases hi : i ∈ S <;> simp [coordinateProjection, Matrix.diagonal_mul, hi]

theorem mul_coordinateProjection_entry {n q : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin q) (Fin n) ℂ) (i : Fin q) (j : Fin n) :
    (M * coordinateProjection S) i j = if j ∈ S then M i j else 0 := by
  by_cases hj : j ∈ S <;> simp [coordinateProjection, Matrix.mul_diagonal, hj]

theorem balanced_coordinate_projection_reduces {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) (S : Finset (Fin n))
    (hA : v.A * coordinateProjection S = coordinateProjection S * v.A * coordinateProjection S)
    (hB : coordinateProjection S * v.B = v.B) :
    coordinateProjection S * v.A = v.A * coordinateProjection S ∧
      v.C * coordinateProjection S = v.C := by
  have hAz : ∀ i, i ∉ S → ∀ j, j ∈ S → v.A i j = 0 := by
    intro i hi j hj
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hA
    simpa only [mul_coordinateProjection_entry, coordinateProjection_mul_entry,
      if_neg hi, if_pos hj] using h
  have hBz : ∀ i, i ∉ S → ∀ b, v.B i b = 0 := by
    intro i hi b
    have h := congrArg (fun M : Matrix (Fin n) (Fin m) ℂ => M i b) hB
    simpa only [coordinateProjection_mul_entry, if_neg hi] using h.symm
  obtain ⟨ha, hc⟩ := balanced_input_invariant_block_splits v hv S hAz hBz
  constructor
  · ext i j
    rw [coordinateProjection_mul_entry, mul_coordinateProjection_entry]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]
    · simp [hi, hj, ha i hi j hj]
    · simp [hi, hj, hAz i hi j hj]
    · simp [hi, hj]
  · ext a j
    rw [mul_coordinateProjection_entry]
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj, hc a j hj]

end KempfNess.Realization
