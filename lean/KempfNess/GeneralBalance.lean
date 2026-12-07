import KempfNess.ExponentialEnergy
import KempfNess.SymmetricExistence
import Mathlib.Tactic

/-!
# Global minimality for arbitrary balanced realizations

Reference notes section 1.2; no minimality hypothesis is used.
-/

namespace KempfNess

open Matrix

theorem exponentialSum_minimum_of_slope_zero {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, a i * w i = 0) (t : ℝ) :
    ∑ i, w i ≤ exponentialSum w a t := by
  have he : (∑ i, w i * (a i * t + 1)) = ∑ i, w i := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    have ht : (∑ i, w i * (a i * t)) = (∑ i, a i * w i) * t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [ht, hs, zero_mul, zero_add]
  rw [← he]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hw i))

namespace Realization

open scoped ComplexOrder

theorem diagonalGauge_zero (n : ℕ) (d : Fin n → ℝ) : diagonalGauge d 0 = 1 := by
  apply Units.ext
  simp [diagonalGauge_val]

theorem diagonalGauge_entry_differentiableAt {n : ℕ} (d : Fin n → ℝ)
    (i j : Fin n) :
    DifferentiableAt ℝ (fun t : ℝ => (diagonalGauge d t : Matrix (Fin n) (Fin n) ℂ) i j) 0 := by
  simp only [diagonalGauge_val]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact Complex.ofRealCLM.differentiableAt.comp 0
      (((hasDerivAt_id (0 : ℝ)).mul_const (d i)).exp.differentiableAt)
  · simp only [Matrix.diagonal_apply_ne _ hij]
    fun_prop

theorem balanced_diagonal_slope_zero {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (d : Fin n → ℝ) :
    ∑ i, energyExponent d i * v.energyWeight i = 0 := by
  have hz := (momentZero_iff_orbitEnergyCritical v).mp hv
    (diagonalGauge d) (diagonalGauge_zero n d) (diagonalGauge_entry_differentiableAt d)
  have he : (fun t : ℝ => (gauge (diagonalGauge d t) v).energy) =
      exponentialSum v.energyWeight (energyExponent d) :=
    funext (energy_diagonalGauge v d)
  rw [he] at hz
  have hd := exponentialSum_hasDerivAt v.energyWeight (energyExponent d) 0
  simpa only [exponentialSum, mul_zero, Real.exp_zero, mul_one] using hd.unique hz

theorem balanced_diagonal_global_minimum {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (d : Fin n → ℝ) (t : ℝ) :
    v.energy ≤ (gauge (diagonalGauge d t) v).energy := by
  rw [energy_diagonalGauge, ← energyWeight_sum]
  exact exponentialSum_minimum_of_slope_zero v.energyWeight (energyExponent d)
    (energyWeight_nonneg v) (balanced_diagonal_slope_zero v hv d) t

theorem positive_gauge_log_diagonalization {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef) :
    P = eigenGauge hP.isHermitian *
      diagonalGauge (fun i => Real.log (hP.isHermitian.eigenvalues i)) 1 *
        (eigenGauge hP.isHermitian)⁻¹ := by
  apply Units.ext
  have hs : (P : Matrix (Fin n) (Fin n) ℂ) =
      (eigenGauge hP.isHermitian : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) *
          (↑(eigenGauge hP.isHermitian)⁻¹ : Matrix (Fin n) (Fin n) ℂ) :=
    hP.isHermitian.spectral_theorem
  simpa only [Units.val_mul, diagonalGauge_val, one_mul,
    Real.exp_log (hP.eigenvalues_pos _)] using hs

theorem unitary_inverse {n : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹) :
    (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(u⁻¹)⁻¹ := by
  rw [← hu, Matrix.conjTranspose_conjTranspose, inv_inv]

theorem balanced_global_minimum {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    v.energy ≤ (gauge g v).energy := by
  let P := positiveGauge g
  have hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef := positiveGauge_posDef g
  let u := eigenGauge hP.isHermitian
  have hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹ := eigenGauge_unitary hP.isHermitian
  let d := fun i => Real.log (hP.isHermitian.eigenvalues i)
  have hdiag : P = u * diagonalGauge d 1 * u⁻¹ := positive_gauge_log_diagonalization P hP
  have hw := momentZero_gauge_unitary v hv u⁻¹ (unitary_inverse u hu)
  calc
    v.energy = (gauge u⁻¹ v).energy := (energy_gauge_unitary v u⁻¹ (unitary_inverse u hu)).symm
    _ ≤ (gauge (diagonalGauge d 1) (gauge u⁻¹ v)).energy :=
      balanced_diagonal_global_minimum _ hw d 1
    _ = (gauge P v).energy := by
      rw [hdiag]
      simp only [gauge_mul, energy_gauge_unitary _ u hu]
    _ = (gauge g v).energy := positiveGauge_energy v g

theorem balanced_iff_global_minimum {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.MomentZero ↔ ∀ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      v.energy ≤ (gauge g v).energy :=
  ⟨balanced_global_minimum v, momentZero_of_energy_minimum v⟩

theorem critical_iff_global_minimum {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.OrbitEnergyCritical ↔ ∀ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      v.energy ≤ (gauge g v).energy := by
  rw [← momentZero_iff_orbitEnergyCritical, balanced_iff_global_minimum]

theorem balanced_gauge_iff_equal_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).MomentZero ↔ (gauge g v).energy = v.energy := by
  constructor
  · intro hw
    apply le_antisymm
    · simpa only [← gauge_mul, inv_mul_cancel, gauge_one] using
        balanced_global_minimum (gauge g v) hw g⁻¹
    · exact balanced_global_minimum v hv g
  · intro he
    apply momentZero_of_energy_minimum
    intro q
    rw [he, ← gauge_mul]
    exact balanced_global_minimum v hv (q * g)

end Realization
end KempfNess
