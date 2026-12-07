import KempfNess.GeneralBalance

/-!
# One minimizing unitary orbit of critical representatives

Reference notes section 1.2. The converse closed-orbit implication remains separate.
-/

namespace KempfNess

theorem exponentialSum_eq_minimum_support {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, a i * w i = 0)
    (he : exponentialSum w a 1 = ∑ i, w i) (i : ι) : w i = 0 ∨ a i = 0 := by
  by_cases hi : w i = 0
  · exact Or.inl hi
  right
  by_contra ha
  have hip : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
  have hlt : (∑ j, w j * (a j + 1)) < ∑ j, w j * Real.exp (a j) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hw j)
    · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (Real.add_one_lt_exp ha) hip⟩
  have hb : (∑ j, w j * (a j + 1)) = ∑ j, w j := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    have hz : (∑ j, w j * a j) = 0 := by simpa only [mul_comm] using hs
    rw [hz, zero_add]
  have hh : (∑ j, w j * Real.exp (a j)) = ∑ j, w j := by
    simpa only [exponentialSum, mul_one] using he
  rw [hb, hh] at hlt
  exact lt_irrefl _ hlt

namespace Realization

open Matrix
open scoped ComplexOrder

theorem balanced_diagonal_equal_energy_fixed {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (d : Fin n → ℝ)
    (he : (gauge (diagonalGauge d 1) v).energy = v.energy) :
    gauge (diagonalGauge d 1) v = v := by
  have hsum : exponentialSum v.energyWeight (energyExponent d) 1 = ∑ i, v.energyWeight i := by
    rw [← energy_diagonalGauge, he, energyWeight_sum]
  have hs := exponentialSum_eq_minimum_support v.energyWeight (energyExponent d)
    (energyWeight_nonneg v) (balanced_diagonal_slope_zero v hv d) hsum
  change (⟨conjugate (diagonalGauge d 1) v.A,
    (diagonalGauge d 1 : Matrix (Fin n) (Fin n) ℂ) * v.B,
    v.C * (↑(diagonalGauge d 1)⁻¹ : Matrix (Fin n) (Fin n) ℂ)⟩ :
      KempfNess.Realization n m p) = ⟨v.A, v.B, v.C⟩
  rw [KempfNess.Realization.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have h := hs (.inl (.inl (i, j)))
    change Complex.normSq (v.A i j) = 0 ∨ 2 * (d i - d j) = 0 at h
    rcases h with h | h
    · have hz := Complex.normSq_eq_zero.mp h
      simp only [conjugate, diagonalGauge_val, diagonalGauge_inv_val,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hz, mul_zero, zero_mul]
    · have hd : d i = d j := by linarith
      simp only [conjugate, diagonalGauge_val, diagonalGauge_inv_val,
        Matrix.mul_diagonal, Matrix.diagonal_mul, one_mul, hd]
      have hx : (Real.exp (d j) : ℂ) * (Real.exp (-(d j)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one]
      calc
        _ = ((Real.exp (d j) : ℂ) * (Real.exp (-(d j)) : ℂ)) * v.A i j := by ring
        _ = v.A i j := by rw [hx, one_mul]
  · ext i j
    have h := hs (.inl (.inr (i, j)))
    change Complex.normSq (v.B i j) = 0 ∨ 2 * d i = 0 at h
    rcases h with h | h
    · have hz := Complex.normSq_eq_zero.mp h
      simp only [diagonalGauge_val, Matrix.diagonal_mul, hz, mul_zero]
    · have hd : d i = 0 := by linarith
      simp only [diagonalGauge_val, Matrix.diagonal_mul, hd, mul_zero,
        Real.exp_zero, Complex.ofReal_one, one_mul]
  · ext i j
    have h := hs (.inr (i, j))
    change Complex.normSq (v.C i j) = 0 ∨ -2 * d j = 0 at h
    rcases h with h | h
    · have hz := Complex.normSq_eq_zero.mp h
      simp only [diagonalGauge_inv_val, Matrix.mul_diagonal, hz, zero_mul]
    · have hd : d j = 0 := by linarith
      simp only [diagonalGauge_inv_val, Matrix.mul_diagonal, hd, mul_zero,
        neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]

theorem positive_polar_stabilizes_of_balanced {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (gauge g v).MomentZero) : gauge (positiveGauge g) v = v := by
  have he := (balanced_gauge_iff_equal_energy v hv g).mp hg
  let P := positiveGauge g
  have hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef := positiveGauge_posDef g
  let u := eigenGauge hP.isHermitian
  have hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹ := eigenGauge_unitary hP.isHermitian
  let d := fun i => Real.log (hP.isHermitian.eigenvalues i)
  have hdiag : P = u * diagonalGauge d 1 * u⁻¹ := positive_gauge_log_diagonalization P hP
  have hw := momentZero_gauge_unitary v hv u⁻¹ (unitary_inverse u hu)
  have hE : (gauge (diagonalGauge d 1) (gauge u⁻¹ v)).energy = (gauge u⁻¹ v).energy := by
    calc
      _ = (gauge P v).energy := by
        rw [hdiag]
        simp only [gauge_mul, energy_gauge_unitary _ u hu]
      _ = v.energy := (positiveGauge_energy v g).trans he
      _ = (gauge u⁻¹ v).energy := (energy_gauge_unitary v u⁻¹ (unitary_inverse u hu)).symm
  have hf := balanced_diagonal_equal_energy_fixed (gauge u⁻¹ v) hw d hE
  change gauge P v = v
  rw [hdiag, gauge_mul, gauge_mul, hf, ← gauge_mul, mul_inv_cancel, gauge_one]

theorem balanced_gauge_exists_unitary {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (gauge g v).MomentZero) :
    ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹ ∧ gauge u v = gauge g v := by
  let P := positiveGauge g
  have hf : gauge P v = v := positive_polar_stabilizes_of_balanced v hv g hg
  refine ⟨g * P⁻¹, unitary_of_same_gram g P (positiveGauge_gram g).symm, ?_⟩
  calc
    gauge (g * P⁻¹) v = gauge (g * P⁻¹) (gauge P v) := by rw [hf]
    _ = gauge g v := by
      rw [← gauge_mul]
      simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem critical_representatives_single_minimizing_unitary_orbit {n m p : ℕ}
    (v : KempfNess.Realization n m p) (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (gauge g v).OrbitEnergyCritical) (hh : (gauge h v).OrbitEnergyCritical) :
    (∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).energy ≤ (gauge q v).energy) ∧
      ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹ ∧ gauge u (gauge g v) = gauge h v := by
  have hgm := (momentZero_iff_orbitEnergyCritical _).mpr hg
  have hhm := (momentZero_iff_orbitEnergyCritical _).mpr hh
  have he (q : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      gauge (q * g⁻¹) (gauge g v) = gauge q v := by
    rw [← gauge_mul]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  constructor
  · intro q
    simpa only [he] using balanced_global_minimum (gauge g v) hgm (q * g⁻¹)
  · obtain ⟨u, hu, hf⟩ := balanced_gauge_exists_unitary (gauge g v) hgm (h * g⁻¹)
      (by simpa only [he] using hhm)
    exact ⟨u, hu, hf.trans (he h)⟩

theorem closed_orbit_has_single_minimizing_unitary_orbit {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hc : IsClosed (orbitSet v)) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (gauge g v).OrbitEnergyCritical ∧
      (∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge g v).energy ≤ (gauge q v).energy) ∧
      ∀ h : (Matrix (Fin n) (Fin n) ℂ)ˣ, (gauge h v).OrbitEnergyCritical →
        ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
          (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹ ∧ gauge u (gauge g v) = gauge h v := by
  obtain ⟨g, hg, hmin⟩ := closed_orbit_exists_critical_minimum v hc
  exact ⟨g, hg, hmin, fun h hh =>
    (critical_representatives_single_minimizing_unitary_orbit v g h hg hh).2⟩

end Realization
end KempfNess
