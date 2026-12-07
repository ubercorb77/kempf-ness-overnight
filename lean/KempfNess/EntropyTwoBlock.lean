import KempfNess.EntropyTwo

/-! The full real o(2) space, its native orbit operator and the normalized Omega eigenvalue. -/

namespace KempfNess.EntropyTwo

open Matrix Realization MetricTwo

theorem generator_gram_value {m : ℕ} (v : KempfNess.Realization 2 m m)
    (hv : v.transpose = v) :
    v.orbitOperator generator =
      (((v.orbitTangent generator).energy : ℂ) / 2) • generator := by
  have hs : (v.orbitOperator generator)ᵀ = -(v.orbitOperator generator) :=
    orbitAdjoint_transpose_fixed v (v.orbitTangent generator) hv
      (orbitTangent_skew_even v hv generator generator_transpose)
  have he := skew_eq_generator (v.orbitOperator generator) hs
  have hp := orbitAdjoint_pairing v (v.orbitTangent generator) generator
  change (v.orbitTangent generator).frobenius (v.orbitTangent generator) =
    KempfNess.frobenius generator (v.orbitOperator generator) at hp
  rw [pairing_self_real, he] at hp
  norm_num [KempfNess.frobenius, generator, Fin.sum_univ_two, Matrix.smul_apply] at hp
  change ((v.orbitTangent generator).energy : ℂ) =
    (v.orbitOperator generator) 0 1 + (v.orbitOperator generator) 0 1 at hp
  have hc : (v.orbitOperator generator) 0 1 =
      ((v.orbitTangent generator).energy : ℂ) / 2 := by
    linear_combination -(1/2:ℂ) * hp
  exact he.trans (congrArg (fun z : ℂ => z • generator) hc)

def realSkewSpace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᵀ = -X ∧ Xᴴ = -X}
  zero_mem' := by simp
  add_mem' hX hY := by
    exact ⟨by rw [Matrix.transpose_add, hX.1, hY.1, neg_add],
      by rw [Matrix.conjTranspose_add, hX.2, hY.2, neg_add]⟩
  smul_mem' a X hX := by
    exact ⟨by rw [Matrix.transpose_smul, hX.1, smul_neg],
      by rw [Matrix.conjTranspose_smul, hX.2]; simp⟩

theorem realSkew_entry_im_zero {n : ℕ} (X : realSkewSpace n) (i j : Fin n) :
    (X.val i j).im = 0 := by
  have ht : X.val j i = -X.val i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) X.property.1
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).im) X.property.2
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im,
    Matrix.neg_apply, ht, Complex.neg_im, neg_neg] at hh
  linarith

theorem generator_realSkew : generator ∈ realSkewSpace 2 := by
  refine ⟨generator_transpose, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [generator]

theorem realSkew_eq_generator (X : realSkewSpace 2) :
    X.val = (X.val 0 1).re • generator := by
  have hc : ((X.val 0 1).re : ℂ) = X.val 0 1 := by
    apply Complex.ext <;> simp [realSkew_entry_im_zero]
  change X.val = ((X.val 0 1).re : ℂ) • generator
  rw [hc]
  exact skew_eq_generator X.val X.property.1

noncomputable def realSkewEquiv : ℝ ≃ₗ[ℝ] realSkewSpace 2 where
  toFun a := ⟨a • generator, (realSkewSpace 2).smul_mem a generator_realSkew⟩
  invFun X := (X.val 0 1).re
  left_inv a := by simp [generator, Complex.real_smul]
  right_inv X := Subtype.ext (realSkew_eq_generator X).symm
  map_add' a b := Subtype.ext (add_smul a b generator)
  map_smul' a b := by
    apply Subtype.ext
    change (a*b) • generator = a • (b • generator)
    exact (smul_smul a b generator).symm

theorem realSkew_finrank : Module.finrank ℝ (realSkewSpace 2) = 1 := by
  rw [← realSkewEquiv.finrank_eq]
  simp

theorem realSkew_operator_scalar {m : ℕ} (v : KempfNess.Realization 2 m m)
    (hv : v.transpose = v) (X : realSkewSpace 2) :
    v.orbitOperator X.val = ((v.orbitTangent generator).energy / 2 : ℝ) • X.val := by
  have he : v.orbitOperator generator =
      ((v.orbitTangent generator).energy / 2 : ℝ) • generator := by
    change v.orbitOperator generator =
      ((((v.orbitTangent generator).energy / 2 : ℝ) : ℂ)) • generator
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    exact generator_gram_value v hv
  rw [realSkew_eq_generator X]
  change ((orbitOperatorLinearMap v).restrictScalars ℝ) ((X.val 0 1).re • generator) = _
  rw [map_smul]
  change (X.val 0 1).re • v.orbitOperator generator = _
  rw [he, smul_comm]

noncomputable def blockOperator {m : ℕ} (v : KempfNess.Realization 2 m m)
    (hv : v.transpose = v) : realSkewSpace 2 →ₗ[ℝ] realSkewSpace 2 where
  toFun X := ⟨v.orbitOperator X.val, by
    rw [realSkew_operator_scalar v hv X]
    exact (realSkewSpace 2).smul_mem _ X.property⟩
  map_add' X Y := Subtype.ext (((orbitOperatorLinearMap v).restrictScalars ℝ).map_add X.val Y.val)
  map_smul' a X := Subtype.ext (((orbitOperatorLinearMap v).restrictScalars ℝ).map_smul a X.val)

theorem blockOperator_eq_scalar {m : ℕ} (v : KempfNess.Realization 2 m m)
    (hv : v.transpose = v) :
    blockOperator v hv = ((v.orbitTangent generator).energy / 2) • LinearMap.id := by
  apply LinearMap.ext
  intro X
  exact Subtype.ext (realSkew_operator_scalar v hv X)

theorem blockOperator_det {m : ℕ} (v : KempfNess.Realization 2 m m)
    (hv : v.transpose = v) :
    LinearMap.det (blockOperator v hv) = (v.orbitTangent generator).energy / 2 := by
  rw [blockOperator_eq_scalar, LinearMap.det_smul, LinearMap.det_id, realSkew_finrank]
  simp

theorem elementaryFamily_transpose (a : ℝ) (l psi : Fin 2 → ℂ) :
    (elementaryFamily a l psi).transpose = elementaryFamily a l psi := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![0,a;-a,0]
  have hK : Kᵀ = -K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  change (elementaryFamily (K 0 1) l psi).transpose = elementaryFamily (K 0 1) l psi
  rw [← spectralFamily_elementary K hK]
  exact symmetricSpectralFamily_transpose _ (halfGauge_transpose_inverse K hK) l psi

theorem elementary_block_determinant (a : ℝ) (l psi : Fin 2 → ℂ) :
    LinearMap.det (blockOperator (elementaryFamily a l psi)
      (elementaryFamily_transpose a l psi)) = omega a l psi := by
  rw [blockOperator_det, elementary_generator_energy]
  ring

end KempfNess.EntropyTwo
