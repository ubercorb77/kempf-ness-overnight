import KempfNess.GaugeEnergy
import KempfNess.ExponentialSum
import KempfNess.OrbitTopology
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-!
# Exponential energy in a Hermitian eigenbasis

The finite coefficient list includes every entry of A, B and C, so the result
retains arbitrary state, input and output dimensions.
-/

namespace KempfNess

theorem normSq_exp_mul_exp (a b : ℝ) (z : ℂ) :
    Complex.normSq ((Real.exp a : ℂ) * z * (Real.exp b : ℂ)) =
      Complex.normSq z * Real.exp (2 * (a + b)) := by
  simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  rw [show 2 * (a + b) = (a + a) + (b + b) by ring]
  simp only [Real.exp_add]
  ring

namespace Realization

open Matrix

abbrev EnergyIndex (n m p : ℕ) :=
  ((Fin n × Fin n) ⊕ (Fin n × Fin m)) ⊕ (Fin p × Fin n)

noncomputable def energyWeight {n m p : ℕ} (v : KempfNess.Realization n m p) :
    EnergyIndex n m p → ℝ
  | .inl (.inl (i, j)) => Complex.normSq (v.A i j)
  | .inl (.inr (i, j)) => Complex.normSq (v.B i j)
  | .inr (i, j) => Complex.normSq (v.C i j)

def energyExponent {n m p : ℕ} (d : Fin n → ℝ) : EnergyIndex n m p → ℝ
  | .inl (.inl (i, j)) => 2 * (d i - d j)
  | .inl (.inr (i, _)) => 2 * d i
  | .inr (_, j) => -2 * d j

theorem energyWeight_nonneg {n m p : ℕ} (v : KempfNess.Realization n m p)
    (i : EnergyIndex n m p) : 0 ≤ v.energyWeight i := by
  rcases i with ((⟨i, j⟩ | ⟨i, j⟩) | ⟨i, j⟩) <;>
    exact Complex.normSq_nonneg _

theorem energyWeight_sum {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ∑ i, v.energyWeight i = v.energy := by
  simp [energy, frobenius, Complex.add_re, KempfNess.frobenius_self_re,
    EnergyIndex, Fintype.sum_sum_type, Fintype.sum_prod_type, energyWeight]

theorem energyWeight_exists_pos {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v ≠ zeroSystem n m p) : ∃ i, 0 < v.energyWeight i := by
  have hsum : 0 < ∑ i, v.energyWeight i := by
    rw [energyWeight_sum]
    exact (energy_pos_iff v).mpr hv
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i _ => energyWeight_nonneg v i)).mp hsum
  exact ⟨i, hi⟩

noncomputable def diagonalGauge {n : ℕ} (d : Fin n → ℝ) (t : ℝ) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := diagonal (fun i => (Real.exp (t * d i) : ℂ))
  inv := diagonal (fun i => (Real.exp (-(t * d i)) : ℂ))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, Matrix.diagonal_one]

theorem diagonalGauge_val {n : ℕ} (d : Fin n → ℝ) (t : ℝ) :
    (diagonalGauge d t : Matrix (Fin n) (Fin n) ℂ) =
      diagonal (fun i => (Real.exp (t * d i) : ℂ)) := rfl

theorem diagonalGauge_inv_val {n : ℕ} (d : Fin n → ℝ) (t : ℝ) :
    (↑(diagonalGauge d t)⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      diagonal (fun i => (Real.exp (-(t * d i)) : ℂ)) := rfl

theorem diagonalGauge_eq_exponential {n : ℕ} (d : Fin n → ℝ) (t : ℝ) :
    diagonalGauge d t = exponentialGauge (diagonal (fun i => (d i : ℂ))) t := by
  apply Units.ext
  rw [exponentialGauge_val, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  simp [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp]

theorem energy_diagonalGauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (d : Fin n → ℝ) (t : ℝ) :
    (gauge (diagonalGauge d t) v).energy =
      exponentialSum v.energyWeight (energyExponent d) t := by
  simp only [energy, frobenius, Complex.add_re, KempfNess.frobenius_self_re,
    gauge, conjugate, diagonalGauge_val, diagonalGauge_inv_val,
    Matrix.mul_diagonal, Matrix.diagonal_mul,
    exponentialSum, EnergyIndex, Fintype.sum_sum_type, Fintype.sum_prod_type,
    energyWeight, energyExponent]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [normSq_exp_mul_exp]
      congr 2
      ring
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have h := normSq_exp_mul_exp (t * d i) 0 (v.B i j)
      simp only [Real.exp_zero, Complex.ofReal_one, mul_one, add_zero] at h
      rw [h]
      congr 2
      ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h := normSq_exp_mul_exp 0 (-(t * d j)) (v.C i j)
    simp only [Real.exp_zero, Complex.ofReal_one, one_mul, zero_add] at h
    rw [h]
    congr 2
    ring

theorem convexOn_log_diagonalGauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v ≠ zeroSystem n m p) (d : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (gauge (diagonalGauge d t) v).energy) := by
  simp only [energy_diagonalGauge]
  exact convexOn_log_exponentialSum v.energyWeight (energyExponent d)
    (energyWeight_nonneg v) (energyWeight_exists_pos v hv)

theorem gauge_ne_zeroSystem {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v ≠ zeroSystem n m p) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    gauge g v ≠ zeroSystem n m p := by
  intro h
  have hi := congrArg (gauge g⁻¹) h
  rw [← gauge_mul, inv_mul_cancel, gauge_one, gauge_zeroSystem] at hi
  exact hv hi

noncomputable def eigenGauge {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  unitary.toUnits hH.eigenvectorUnitary

theorem eigenGauge_unitary {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    (eigenGauge hH : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(eigenGauge hH)⁻¹ := rfl

theorem exponentialGauge_eigenbasis {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    exponentialGauge H t =
      eigenGauge hH * diagonalGauge hH.eigenvalues t * (eigenGauge hH)⁻¹ := by
  have hs : H = (eigenGauge hH : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (↑(eigenGauge hH)⁻¹ : Matrix (Fin n) (Fin n) ℂ) := hH.spectral_theorem
  have ht : (t : ℂ) • H = (eigenGauge hH : Matrix (Fin n) (Fin n) ℂ) *
      ((t : ℂ) • diagonal (fun i => (hH.eigenvalues i : ℂ))) *
        (↑(eigenGauge hH)⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using
      congrArg (fun M => (t : ℂ) • M) hs
  apply Units.ext
  rw [exponentialGauge_val, ht, Matrix.exp_units_conj,
    ← exponentialGauge_val, ← diagonalGauge_eq_exponential]
  rfl

theorem energy_exponential_eigenbasis {n m p : ℕ} (v : KempfNess.Realization n m p)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    v.matrixEnergy (NormedSpace.exp ℂ ((t : ℂ) • H)) =
      exponentialSum (gauge (eigenGauge hH)⁻¹ v).energyWeight
        (energyExponent hH.eigenvalues) t := by
  rw [← exponentialGauge_val, matrixEnergy_unit, exponentialGauge_eigenbasis,
    gauge_mul, gauge_mul, energy_gauge_unitary _ _ (eigenGauge_unitary hH),
    energy_diagonalGauge]

theorem exponential_energy_positive_sum {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v ≠ zeroSystem n m p) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    ∃ w a : EnergyIndex n m p → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
      ∀ t : ℝ, v.matrixEnergy (NormedSpace.exp ℂ ((t : ℂ) • H)) =
        exponentialSum w a t := by
  exact ⟨(gauge (eigenGauge hH)⁻¹ v).energyWeight, energyExponent hH.eigenvalues,
    energyWeight_nonneg _, energyWeight_exists_pos _ (gauge_ne_zeroSystem v hv _),
    energy_exponential_eigenbasis v hH⟩

theorem convexOn_log_exponential_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v ≠ zeroSystem n m p) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    ConvexOn ℝ Set.univ (fun t : ℝ =>
      Real.log (v.matrixEnergy (NormedSpace.exp ℂ ((t : ℂ) • H)))) := by
  obtain ⟨w, a, hw, hpos, heq⟩ := exponential_energy_positive_sum v hv hH
  simpa only [heq] using convexOn_log_exponentialSum w a hw hpos

theorem convexOn_log_left_exponential_energy {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v ≠ zeroSystem n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.log
      (v.matrixEnergy (NormedSpace.exp ℂ ((t : ℂ) • H) *
        (g : Matrix (Fin n) (Fin n) ℂ)))) := by
  simpa only [exponential_left_rebase] using
    convexOn_log_exponential_energy (gauge g v) (gauge_ne_zeroSystem v hv g) hH

theorem left_exponential_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ℂ ((t : ℂ) • H) * (g : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      (NormedSpace.exp ℂ ((t : ℂ) • H) * (g : Matrix (Fin n) (Fin n) ℂ)) =
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        NormedSpace.exp ℂ (((2 * t : ℝ) : ℂ) • H) *
          (g : Matrix (Fin n) (Fin n) ℂ) := by
  have ht : ((t : ℂ) • H).IsHermitian := by
    change ((t : ℂ) • H)ᴴ = (t : ℂ) • H
    simp only [Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hH.eq]
  have he : (NormedSpace.exp ℂ ((t : ℂ) • H))ᴴ =
      NormedSpace.exp ℂ ((t : ℂ) • H) := ht.exp ℂ
  have hdouble : NormedSpace.exp ℂ ((t : ℂ) • H) *
      NormedSpace.exp ℂ ((t : ℂ) • H) =
        NormedSpace.exp ℂ (((2 * t : ℝ) : ℂ) • H) := by
    rw [← Matrix.exp_add_of_commute ℂ _ _ (Commute.refl _), ← add_smul]
    congr 2
    push_cast
    ring
  calc
    _ = (g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (NormedSpace.exp ℂ ((t : ℂ) • H) * NormedSpace.exp ℂ ((t : ℂ) • H)) *
          (g : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [Matrix.conjTranspose_mul, he, Matrix.mul_assoc]
    _ = _ := by rw [hdouble]

end Realization
end KempfNess
