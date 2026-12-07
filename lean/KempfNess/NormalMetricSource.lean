import KempfNess.NormalMetricCounterexample

/-! Actual pole-residue and quotient derivatives establish every hypothesis of the metric counterexample. -/

namespace KempfNess.NormalMetricCounterexample

open Matrix Realization MetricTwo GramNormal
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem sigma_positive (i : Fin 2) : 0 < sigma i := by
  fin_cases i <;> norm_num [sigma]

theorem system_residue (i : Fin 2) : Conformal.modalResidue system i 0 0 = (sigma i : ℂ) := by
  fin_cases i <;> norm_num [Conformal.modalResidue,system,ports,sigma]

theorem system_residue_norm (i : Fin 2) : Conformal.residueNorm system i = sigma i := by
  rw [Conformal.balanced_residueNorm system poles rfl system_balanced,
    ← Conformal.balanced_row_column system poles rfl system_balanced]
  exact system_sigma i

theorem identity_frame_gram :
    frameGram (1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) = 1 := by
  simp [frameGram]

noncomputable def variation (z : ℂ) : KempfNess.Realization 2 1 1 :=
  symmetricSpectralFamily 1 poles (ports + z • (Pi.single 0 (1/2) : Fin 2 → ℂ))

theorem variation_zero : variation 0 = system := by
  simp [variation,symmetricSpectralFamily,system]

theorem variation_poles_fixed (z : ℂ) : (variation z).A = Matrix.diagonal poles := by
  simp [variation,symmetricSpectralFamily]

theorem variation_minimal (z : ℂ) (hz : z ≠ -2) : (variation z).Minimal := by
  apply symmetricSpectralFamily_minimal _ _ _ poles_injective
  intro i
  fin_cases i
  · intro h
    norm_num [ports,Pi.single_apply] at h
    apply hz
    linear_combination 2*h
  · norm_num [ports,Pi.single_apply]

theorem variation_residue (z : ℂ) (i : Fin 2) :
    Conformal.modalResidue (variation z) i 0 0 =
      (ports i + z * (if i = 0 then 1/2 else 0))^2 := by
  simp [variation,symmetricSpectralFamily,Conformal.modalResidue,Pi.single_apply,pow_two]

theorem variation_residue_derivative (i : Fin 2) :
    HasDerivAt (fun z : ℂ => Conformal.modalResidue (variation z) i 0 0)
      (if i = 0 then 1 else 0) 0 := by
  simp_rw [variation_residue]
  fin_cases i
  · simpa [ports] using spectral_residue_line_derivative (1 : ℂ) 1 one_ne_zero
  · convert (hasDerivAt_const (0 : ℂ) (4 : ℂ)) using 1
    norm_num [ports]

theorem variation_derivative : HasDerivAt (fun z : ℂ => (variation z).coordinates)
    residueLift.coordinates 0 := by
  have h := symmetricSpectralFamily_line_hasDerivAt
    (1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) poles ports 0 (Pi.single 0 (1/2) : Fin 2 → ℂ)
  have hd : Matrix.diagonal (0 : Fin 2 → ℂ) = 0 := by
    ext i j
    simp [Matrix.diagonal_apply]
  simpa [variation,symmetricSpectralFamily,residueLift,Pi.single_apply,hd] using h

theorem variation_quotient_derivative :
    HasDerivAt (fun z : ℂ => quotientCoordinates (balancedToMinimal point) (variation z).coordinates)
      (quotientDerivative (balancedToMinimal point) residueLift.coordinates) 0 := by
  exact (quotientCoordinates_hasFDerivAt (balancedToMinimal point)).comp_hasDerivAt_of_eq
    0 variation_derivative (by rw [variation_zero]; rfl)

theorem variation_transfer (z : ℂ) :
    (variation z).rationalTransfer 0 0 =
      RatFunc.C ((1 + z/2)^2) / RatFunc.X + 4 / (RatFunc.X-1) := by
  rw [variation,symmetricSpectralFamily_transfer]
  norm_num [Fin.sum_univ_two,poles,ports,Pi.single_apply,div_eq_mul_inv,map_ofNat]

theorem source_formula_counterexample :
    system.Minimal ∧ system.MomentZero ∧ system.A = Matrix.diagonal poles ∧
    Function.Injective poles ∧
    frameGram (1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) = 1 ∧
    (∀ i : Fin 2, 0 < sigma i ∧ Conformal.residueNorm system i = sigma i) ∧
    (∀ i : Fin 2, HasDerivAt (fun z : ℂ => Conformal.modalResidue (variation z) i 0 0)
      (if i = 0 then 1 else 0) 0) ∧
    HasDerivAt (fun z : ℂ => quotientCoordinates (balancedToMinimal point) (variation z).coordinates)
      (quotientDerivative (balancedToMinimal point) residueLift.coordinates) 0 ∧
    quotientMetricForm (balancedProjection point)
      (quotientDerivative (balancedToMinimal point) residueLift.coordinates)
      (quotientDerivative (balancedToMinimal point) residueLift.coordinates) ≠ sourceMetric 0 0 := by
  exact ⟨system_minimal,system_balanced,rfl,poles_injective,identity_frame_gram,
    fun i => ⟨sigma_positive i,system_residue_norm i⟩,variation_residue_derivative,
    variation_quotient_derivative,source_metric_entry_false⟩

end KempfNess.NormalMetricCounterexample
