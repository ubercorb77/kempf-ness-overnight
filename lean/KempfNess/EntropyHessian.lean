import KempfNess.UnitaryTangent
import KempfNess.MetricTwo
import KempfNess.ReducedMinimum

/-! Actual mixed real gauge-energy derivatives and the half-imaginary Gram normalization. -/

namespace KempfNess.EntropyHessian

open Matrix Realization
open scoped Matrix.Norms.Elementwise

theorem exponential_energy_deriv_zero {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    deriv (fun t : ℝ => (gauge (exponentialGauge X t) v).energy) 0 =
      2 * (KempfNess.frobenius X v.moment).re :=
  (gauge_energy_hasDerivAt v (exponentialGauge X) (exponentialGauge_zero X) X
    (exponentialGauge_hasDerivAt_entry X)).deriv

theorem moment_component_exp_hasDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (H K : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ = H) :
    HasDerivAt (fun t : ℝ =>
      2 * (KempfNess.frobenius H (gauge (exponentialGauge K t) v).moment).re)
      (4 * ((v.orbitTangent H).frobenius (v.orbitTangent K)).re) 0 := by
  obtain ⟨hA, hB, hC⟩ := gauge_curve_derivative v (exponentialGauge K)
    (exponentialGauge_zero K) K (exponentialGauge_hasDerivAt_entry K)
  have hm : ∀ i j, HasDerivAt
      (fun t : ℝ => (gauge (exponentialGauge K t) v).moment i j)
      (v.momentVariation (v.orbitTangent K) i j) 0 := by
    intro i j
    simpa only [exponentialGauge_zero, gauge_one] using
      moment_hasDerivAt_entry (fun t => gauge (exponentialGauge K t) v)
        (v.orbitTangent K) 0 hA hB hC i j
  have hf := KempfNess.hasDerivAt_frobenius (fun _ : ℝ => H)
    (fun t => (gauge (exponentialGauge K t) v).moment)
    0 (v.momentVariation (v.orbitTangent K)) 0
    (fun i j => hasDerivAt_const _ _) hm
  have hz : KempfNess.frobenius (0 : Matrix (Fin n) (Fin n) ℂ)
      (gauge (exponentialGauge K 0) v).moment = 0 := by
    simp [KempfNess.frobenius]
  rw [hz, zero_add] at hf
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf).const_mul 2
  convert hr using 1
  change 4 * ((v.orbitTangent H).frobenius (v.orbitTangent K)).re =
    2 * (KempfNess.frobenius H (v.momentVariation (v.orbitTangent K))).re
  rw [momentVariation, KempfNess.frobenius_add_right, Complex.add_re,
    KempfNess.frobenius_re_hermitian_right H _ hH, ← orbitAdjoint_pairing]
  ring

theorem mixed_exponential_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (H K : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ = H) :
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
      (gauge (exponentialGauge H s) (gauge (exponentialGauge K t) v)).energy) 0) 0 =
      4 * ((v.orbitTangent H).frobenius (v.orbitTangent K)).re := by
  simp only [exponential_energy_deriv_zero]
  exact (moment_component_exp_hasDerivAt v H K hH).deriv

noncomputable def halfGenerator {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ := (1/2:ℂ) • SkewExponential.generator X

theorem halfGenerator_hermitian {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ = -X) : (halfGenerator X)ᴴ = halfGenerator X :=
  SkewExponential.half_hermitian _ (SkewExponential.generator_hermitian X hX)

theorem mixed_half_generator_gram {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = -X) :
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
      (gauge (exponentialGauge (halfGenerator X) s)
        (gauge (exponentialGauge (halfGenerator Y) t) v)).energy) 0) 0 =
      ((v.orbitTangent (X.map Complex.ofReal)).frobenius
        (v.orbitTangent (Y.map Complex.ofReal))).re := by
  rw [mixed_exponential_energy v _ _ (halfGenerator_hermitian X hX)]
  simp only [halfGenerator, SkewExponential.generator, smul_smul, orbitTangent_smul,
    Realization.frobenius_smul_left, MetricTwo.pairing_smul_right]
  norm_num [Complex.mul_re, Complex.mul_im]
  ring

end KempfNess.EntropyHessian
