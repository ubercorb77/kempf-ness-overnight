import KempfNess.ShearQuadratic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Native real shear derivative and the reference Theorem 6.2 linearization.
Residue factors are held fixed while the normalized Gram matrix varies,
as in the partial derivative with respect to Gamma. No elimination of the
diagonal residue scalings or joint equilibrium response is asserted here.
-/

namespace KempfNess.Shear

open Matrix OrderTwo Realization Filter
open scoped ComplexOrder Topology

noncomputable def pairCLM (z : ℂ) : ℂ →L[ℝ] ℝ :=
  z.re • Complex.reCLM + z.im • Complex.imCLM

theorem pairCLM_apply (z h : ℂ) : pairCLM z h = (star h * z).re := by
  simp [pairCLM, Complex.mul_re]
  ring

theorem hasFDerivAt_normSq (g : ℂ) :
    HasFDerivAt Complex.normSq ((2 : ℝ) • pairCLM g) g := by
  have hr : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM g := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM g := Complex.imCLM.hasFDerivAt
  convert (hr.mul hr).add (hi.mul hi) using 1
  ext h
  simp [pairCLM]
  ring

noncomputable def scalarProfile (E Ω : ℝ) (b c g : ℂ) : ℝ :=
  E + 2 * pairCLM b g + (Ω * Complex.normSq g - 2 * pairCLM c g) /
    (1 - Complex.normSq g)

theorem gramEnergy_scalarProfile {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hA : v.A = Matrix.diagonal ![l₁, l₂]) (g : ℂ)
    (hg : Complex.normSq g ≠ 1) :
    gramEnergy v (shearGram g) =
      scalarProfile v.energy (stiffness v l₁ l₂) (inputGram v 0 1) (outputGram v 0 1) g := by
  rw [gramEnergy_shear v l₁ l₂ hA g hg]
  unfold scalarProfile
  rw [energy_diagonal_base v l₁ l₂ hA]
  simp only [stiffness, pairCLM_apply]
  have hd : 1 - Complex.normSq g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  field_simp [hd]
  ring

noncomputable def nonlinearStress (Ω : ℝ) (b c g : ℂ) : ℂ :=
  b + (1 / (1 - Complex.normSq g) ^ 2 : ℝ) • (Ω • g - c - g ^ 2 * star c)


theorem scalarProfile_hasFDerivAt (E Ω : ℝ) (b c g : ℂ)
    (hg : Complex.normSq g ≠ 1) :
    HasFDerivAt (scalarProfile E Ω b c) ((2 : ℝ) • pairCLM (nonlinearStress Ω b c g)) g := by
  have hx := hasFDerivAt_normSq g
  have hb : HasFDerivAt (fun z : ℂ => E + 2 * pairCLM b z) ((2 : ℝ) • pairCLM b) g :=
    ((pairCLM b).hasFDerivAt.const_mul 2).const_add E
  have hn := (hx.const_mul Ω).sub ((pairCLM c).hasFDerivAt.const_mul 2)
  have hd := (hasFDerivAt_const (1 : ℝ) g).sub hx
  have hd0 : 1 - Complex.normSq g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  have hi := (hasDerivAt_inv hd0).comp_hasFDerivAt g hd
  unfold scalarProfile
  simp only [div_eq_mul_inv]
  convert hb.add (hn.mul hi) using 1
  ext h
  simp [pairCLM, nonlinearStress, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply, pow_two]
  have hd1 : 1 - (g.re * g.re + g.im * g.im) ≠ 0 := by
    simpa only [Complex.normSq_apply] using hd0
  field_simp [hd1]
  ring

theorem gramEnergy_shear_hasFDerivAt {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hA : v.A = Matrix.diagonal ![l₁, l₂]) (g : ℂ)
    (hg : Complex.normSq g < 1) :
    HasFDerivAt (fun z => gramEnergy v (shearGram z))
      ((2 : ℝ) • pairCLM (nonlinearStress (stiffness v l₁ l₂)
        (inputGram v 0 1) (outputGram v 0 1) g)) g := by
  have hd := scalarProfile_hasFDerivAt v.energy (stiffness v l₁ l₂)
    (inputGram v 0 1) (outputGram v 0 1) g (ne_of_lt hg)
  apply hd.congr_of_eventuallyEq
  have hnear : ∀ᶠ z in 𝓝 g, Complex.normSq z < 1 :=
    Complex.continuous_normSq.continuousAt.tendsto.eventually_lt_const hg
  filter_upwards [hnear] with z hz
  exact gramEnergy_scalarProfile v l₁ l₂ hA z (ne_of_lt hz)

theorem nonlinearStress_zero (Ω : ℝ) (b c : ℂ) : nonlinearStress Ω b c 0 = b - c := by
  simp [nonlinearStress, sub_eq_add_neg]

theorem nonlinearStress_hasFDerivAt_zero (Ω : ℝ) (b c : ℂ) :
    HasFDerivAt (nonlinearStress Ω b c) (Ω • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hid : HasFDerivAt (fun z : ℂ => z) (ContinuousLinearMap.id ℝ ℂ) 0 := hasFDerivAt_id 0
  have hx : HasFDerivAt Complex.normSq (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa [pairCLM] using hasFDerivAt_normSq 0
  have hs : HasFDerivAt (fun z : ℂ => z ^ 2) (0 : ℂ →L[ℝ] ℂ) 0 := by
    simpa [pow_two] using hid.mul hid
  have hd : HasFDerivAt (fun z : ℂ => 1 - Complex.normSq z) (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_const (1 : ℝ) (0 : ℂ)).sub hx
  have hd2 := hd.mul hd
  have hi := (hasDerivAt_inv
    (by norm_num : (1 - Complex.normSq (0 : ℂ)) * (1 - Complex.normSq (0 : ℂ)) ≠ 0)).comp_hasFDerivAt
      (0 : ℂ) hd2
  have hc : HasFDerivAt (fun z : ℂ => 1 / (1 - Complex.normSq z) ^ 2)
      (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa [Function.comp_def, Pi.mul_apply, pow_two, one_div] using hi
  have hn : HasFDerivAt (fun z : ℂ => Ω • z - c - z ^ 2 * star c)
      (Ω • ContinuousLinearMap.id ℝ ℂ) 0 := by
    simpa using ((hid.const_smul Ω).sub (hasFDerivAt_const c (0 : ℂ))).sub
      (hs.mul_const (star c))
  convert (hc.smul hn).const_add b using 1
  ext h
  simp

theorem stress_linearization (Ω : ℝ) (b c g : ℂ) :
    nonlinearStress Ω b c 0 + (fderiv ℝ (nonlinearStress Ω b c) 0) g =
      b - c + (Ω : ℂ) * g := by
  rw [(nonlinearStress_hasFDerivAt_zero Ω b c).fderiv, nonlinearStress_zero]
  simp [Complex.real_smul]

theorem stress_linearization_solution (Ω : ℝ) (b c g : ℂ) (hΩ : Ω ≠ 0) :
    nonlinearStress Ω b c 0 + (fderiv ℝ (nonlinearStress Ω b c) 0) g = 0 ↔
      g = optimalShear Ω b c := by
  rw [stress_linearization]
  exact linearized_stress_unique Ω b c g hΩ

theorem pairCLM_injective : Function.Injective pairCLM := by
  intro a b he
  have hr := congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) he
  have hi := congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) he
  apply Complex.ext
  · simpa [pairCLM] using hr
  · simpa [pairCLM] using hi

theorem shear_stress_unique (f : ℂ → ℝ) (g a b : ℂ)
    (ha : HasFDerivAt f ((2 : ℝ) • pairCLM a) g)
    (hb : HasFDerivAt f ((2 : ℝ) • pairCLM b) g) : a = b := by
  apply pairCLM_injective
  have he := ha.unique hb
  ext h
  have hh := congrArg (fun L : ℂ →L[ℝ] ℝ => L h) he
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at hh
  linarith


/- The stress is recovered from the native real derivative of the actual
   Gram-energy function, rather than postulated by its closed formula. -/
noncomputable def shearStress {m p : ℕ} (v : KempfNess.Realization 2 m p) (g : ℂ) : ℂ :=
  ⟨(fderiv ℝ (fun z => gramEnergy v (shearGram z)) g) 1 / 2,
   (fderiv ℝ (fun z => gramEnergy v (shearGram z)) g) Complex.I / 2⟩

theorem shearStress_eq {m p : ℕ} (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ)
    (hA : v.A = Matrix.diagonal ![l₁, l₂]) (g : ℂ) (hg : Complex.normSq g < 1) :
    shearStress v g = nonlinearStress (stiffness v l₁ l₂)
      (inputGram v 0 1) (outputGram v 0 1) g := by
  unfold shearStress
  rw [(gramEnergy_shear_hasFDerivAt v l₁ l₂ hA g hg).fderiv]
  apply Complex.ext <;> simp [pairCLM]

theorem shearStress_zero {m p : ℕ} (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ)
    (hA : v.A = Matrix.diagonal ![l₁, l₂]) :
    shearStress v 0 = inputGram v 0 1 - outputGram v 0 1 := by
  rw [shearStress_eq v l₁ l₂ hA 0 (by norm_num), nonlinearStress_zero]

theorem shearStress_hasFDerivAt_zero {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hA : v.A = Matrix.diagonal ![l₁, l₂]) :
    HasFDerivAt (shearStress v) (stiffness v l₁ l₂ • ContinuousLinearMap.id ℝ ℂ) 0 := by
  apply (nonlinearStress_hasFDerivAt_zero (stiffness v l₁ l₂)
    (inputGram v 0 1) (outputGram v 0 1)).congr_of_eventuallyEq
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, Complex.normSq z < 1 :=
    Complex.continuous_normSq.continuousAt.tendsto.eventually_lt_const (by norm_num)
  filter_upwards [hnear] with z hz
  exact shearStress_eq v l₁ l₂ hA z hz

theorem source_stress_linearization_solution {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hA : v.A = Matrix.diagonal ![l₁, l₂]) (hl : l₁ ≠ l₂)
    (σ₁ σ₂ : ℝ) (h1 : (outputGram v 0 0).re = σ₁) (h2 : (outputGram v 1 1).re = σ₂)
    (g : ℂ) :
    shearStress v 0 + (fderiv ℝ (shearStress v) 0) g = 0 ↔
      g = (outputGram v 0 1 - inputGram v 0 1) /
        ((poleGap l₁ l₂ + σ₁ + σ₂ : ℝ) : ℂ) := by
  rw [(shearStress_hasFDerivAt_zero v l₁ l₂ hA).fderiv, shearStress_zero v l₁ l₂ hA]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    Complex.real_smul]
  rw [linearized_stress_unique _ _ _ _ (ne_of_gt (stiffness_pos v l₁ l₂ hl)),
    source_optimalShear v l₁ l₂ σ₁ σ₂ h1 h2]

theorem shearStress_zero_of_momentZero {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hA : v.A = Matrix.diagonal ![l₁, l₂]) (hv : v.MomentZero) :
    shearStress v 0 = 0 := by
  rw [shearStress_zero v l₁ l₂ hA]
  change v.moment = 0 at hv
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hv
  simpa [moment, hA, inputGram, outputGram, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply] using he

theorem source_quadratic_positive_gram {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (l₁ l₂ : ℂ) (hl : l₁ ≠ l₂)
    (hsmall : ‖outputGram v 0 1 - inputGram v 0 1‖ < stiffness v l₁ l₂) :
    (shearGram (optimalShear (stiffness v l₁ l₂)
      (inputGram v 0 1) (outputGram v 0 1))).PosDef := by
  have hΩ := stiffness_pos v l₁ l₂ hl
  have hn : ‖optimalShear (stiffness v l₁ l₂)
      (inputGram v 0 1) (outputGram v 0 1)‖ < 1 := by
    simp only [optimalShear, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ]
    exact (div_lt_one hΩ).mpr hsmall
  apply shearGram_posDef
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (optimalShear (stiffness v l₁ l₂)
    (inputGram v 0 1) (outputGram v 0 1))]


theorem outputGram_diag_of_normalized_column {n m p : ℕ}
    (v : KempfNess.Realization n m p) (i : Fin n) (σ : ℝ) (u : Fin p → ℂ)
    (hσ : 0 ≤ σ) (hC : ∀ k, v.C k i = (Real.sqrt σ : ℂ) * u k)
    (hu : ∑ k, Complex.normSq (u k) = 1) :
    (outputGram v i i).re = σ := by
  have he : (outputGram v i i).re = ∑ k, Complex.normSq (v.C k i) := by
    simp [outputGram, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.mul_re, Complex.normSq_apply]
  rw [he]
  simp_rw [hC, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hσ]
  rw [← Finset.mul_sum, hu, mul_one]

theorem source_stress_linearization_normalized {m p : ℕ}
    (v : KempfNess.Realization 2 m p) (l₁ l₂ : ℂ)
    (hA : v.A = Matrix.diagonal ![l₁, l₂]) (hl : l₁ ≠ l₂)
    (σ : Fin 2 → ℝ) (u : Fin 2 → Fin p → ℂ) (hσ : ∀ i, 0 ≤ σ i)
    (hC : ∀ i k, v.C k i = (Real.sqrt (σ i) : ℂ) * u i k)
    (hu : ∀ i, ∑ k, Complex.normSq (u i k) = 1) (g : ℂ) :
    shearStress v 0 + (fderiv ℝ (shearStress v) 0) g = 0 ↔
      g = (outputGram v 0 1 - inputGram v 0 1) /
        ((poleGap l₁ l₂ + σ 0 + σ 1 : ℝ) : ℂ) :=
  source_stress_linearization_solution v l₁ l₂ hA hl (σ 0) (σ 1)
    (outputGram_diag_of_normalized_column v 0 (σ 0) (u 0) (hσ 0) (hC 0) (hu 0))
    (outputGram_diag_of_normalized_column v 1 (σ 1) (u 1) (hσ 1) (hC 1) (hu 1)) g

theorem hermitian_trace_shear (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.IsHermitian) (h : ℂ) :
    (Matrix.trace (M * (shearGram h - 1))).re = 2 * pairCLM (M 0 1) h := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
    Matrix.trace_mul_comm, trace_shear M hM h, pairCLM_apply]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem hermitian_shear_stress_entry {m p : ℕ} (v : KempfNess.Realization 2 m p)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) (g : ℂ)
    (hD : ∀ h : ℂ, (fderiv ℝ (fun z => gramEnergy v (shearGram z)) g) h =
      (Matrix.trace (M * (shearGram h - 1))).re) : M 0 1 = shearStress v g := by
  have h1 := hD 1
  have hI := hD Complex.I
  rw [hermitian_trace_shear M hM] at h1 hI
  apply Complex.ext
  · simp [shearStress, h1, pairCLM]
  · simp [shearStress, hI, pairCLM]

end KempfNess.Shear
