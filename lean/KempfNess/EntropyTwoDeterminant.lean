import KempfNess.EntropyTwoBalance

/-! The native complex and real full orbit determinants for the two-state source family. -/

namespace KempfNess.EntropyTwo

open Matrix Realization MetricTwo SymmetricFrame

noncomputable def symmetricPart (X : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricSpace 2 :=
  ⟨(1/2:ℂ) • (X+Xᵀ), by
    change ((1/2:ℂ) • (X+Xᵀ))ᵀ = (1/2:ℂ) • (X+Xᵀ)
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩

noncomputable def skewCoefficient (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (X 0 1-X 1 0)/2

theorem split_reconstruct (X : Matrix (Fin 2) (Fin 2) ℂ) :
    skewCoefficient X • generator + (symmetricPart X).val = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [skewCoefficient, symmetricPart, generator, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem split_coefficient (c : ℂ) (S : symmetricSpace 2) :
    skewCoefficient (c • generator + S.val) = c := by
  have h : S.val 1 0 = S.val 0 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) S.property
  simp [skewCoefficient, generator, Matrix.smul_apply, h]

theorem split_symmetricPart (c : ℂ) (S : symmetricSpace 2) :
    symmetricPart (c • generator + S.val) = S := by
  apply Subtype.ext
  change (1/2:ℂ) • ((c • generator + S.val) + (c • generator + S.val)ᵀ) = S.val
  rw [Matrix.transpose_add, Matrix.transpose_smul, generator_transpose, S.property]
  simp only [smul_neg]
  module

noncomputable def splitEquiv : (ℂ × symmetricSpace 2) ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := x.1 • generator + x.2.val
  invFun X := (skewCoefficient X, symmetricPart X)
  left_inv x := Prod.ext (split_coefficient x.1 x.2) (split_symmetricPart x.1 x.2)
  right_inv := split_reconstruct
  map_add' x y := by
    change (x.1+y.1) • generator + (x.2.val+y.2.val) =
      (x.1 • generator+x.2.val)+(y.1 • generator+y.2.val)
    module
  map_smul' c x := by
    change (c*x.1) • generator + c • x.2.val = c • (x.1 • generator + x.2.val)
    module

theorem split_operator (v : KempfNess.Realization 2 1 1) (hs : v.transpose = v) :
    splitEquiv.symm.toLinearMap.comp ((orbitOperatorLinearMap v).comp splitEquiv.toLinearMap) =
      LinearMap.prodMap
        ((((v.orbitTangent generator).energy : ℂ)/2) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
        (restrictedOperator v hs) := by
  apply LinearMap.ext
  intro x
  apply splitEquiv.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  change (orbitOperatorLinearMap v) (x.1 • generator+x.2.val) =
    ((((v.orbitTangent generator).energy : ℂ)/2) * x.1) • generator +
      v.orbitOperator x.2.val
  rw [map_add, map_smul]
  change x.1 • v.orbitOperator generator + v.orbitOperator x.2.val = _
  rw [generator_gram_value v hs, smul_smul, mul_comm]

theorem complex_full_determinant (v : KempfNess.Realization 2 1 1) (hs : v.transpose = v) :
    LinearMap.det (orbitOperatorLinearMap v) =
      (((v.orbitTangent generator).energy : ℂ)/2) * LinearMap.det (restrictedOperator v hs) := by
  have hd := congrArg LinearMap.det (split_operator v hs)
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id] at hd
  calc
    _ = LinearMap.det (splitEquiv.symm.toLinearMap.comp
        ((orbitOperatorLinearMap v).comp splitEquiv.toLinearMap)) :=
      (LinearMap.det_conj (orbitOperatorLinearMap v) splitEquiv.symm).symm
    _ = _ := by simpa using hd

theorem real_full_determinant (v : KempfNess.Realization 2 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) :
    LinearMap.det (skewOrbitOperator v hmu) =
      ((v.orbitTangent generator).energy/2) * LinearMap.det (compactOperator v hs hmu) := by
  have he := complex_full_determinant v hs
  rw [orbitOperator_det_real v hmu, ← real_complex_restriction_det v hs hmu] at he
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using he

theorem elementaryFamily_transfer (a : ℝ) (l psi : Fin 2 → ℂ) :
    (elementaryFamily a l psi).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (psi i^2)/(RatFunc.X-RatFunc.C (l i)) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![0,a;-a,0]
  have hK : Kᵀ = -K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  change (elementaryFamily (K 0 1) l psi).rationalTransfer 0 0 = _
  rw [← spectralFamily_elementary K hK, symmetricSpectralFamily_transfer]

theorem elementary_full_determinant (a : ℝ) (l psi : Fin 2 → ℂ)
    (hl : Function.Injective l) (hp : ∀ i, psi i ≠ 0)
    (hmu : (elementaryFamily a l psi).MomentZero) :
    LinearMap.det (skewOrbitOperator (elementaryFamily a l psi) hmu) =
      4 * ‖l 1-l 0‖^2 * ‖psi 0^2‖ * ‖psi 1^2‖ * omega a l psi := by
  rw [real_full_determinant _ (elementaryFamily_transpose a l psi), elementary_generator_energy]
  rw [source_symmetric_determinant _ _ hmu l (fun i => psi i^2) hl
    (fun i => pow_ne_zero _ (hp i)) (elementaryFamily_transfer a l psi)]
  norm_num [Fin.prod_univ_two, Matrix.det_fin_two, Matrix.vandermonde]
  ring

theorem source_parameter_full_determinant (l r psi : Fin 2 → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (hmu : (symmetricSpectralFamily
      (SkewExponential.halfGauge (SkewExponential.generator K)) l psi).MomentZero)
    (t : ℝ) (ht0 : 0 ≤ t)
    (ht : OrderTwo.rootFunction (OrderTwo.poleGap (l 0) (l 1))
      (OrderTwo.residueTotal (r 0) (r 1)) t = OrderTwo.residueShear (r 0) (r 1)) :
    ∃ hb : (elementaryFamily (K 0 1) l psi).MomentZero,
      LinearMap.det (skewOrbitOperator (elementaryFamily (K 0 1) l psi) hb) =
        4 * OrderTwo.poleGap (l 0) (l 1) * ‖r 0‖ * ‖r 1‖ *
          regularOmega (OrderTwo.poleGap (l 0) (l 1)) (OrderTwo.residueTotal (r 0) (r 1))
            (OrderTwo.residueShear (r 0) (r 1)) t := by
  have hb : (elementaryFamily (K 0 1) l psi).MomentZero := by
    rw [← spectralFamily_elementary K hK]
    exact hmu
  refine ⟨hb, ?_⟩
  rw [elementary_full_determinant _ l psi hl (SISOGram.roots_ne_zero r psi hr hroot) hb,
    hroot 0, hroot 1, balanced_parameter_omega l r psi hl hr hroot K hK hmu t ht0 ht]
  rw [OrderTwo.poleGap, norm_sub_rev]

end KempfNess.EntropyTwo
