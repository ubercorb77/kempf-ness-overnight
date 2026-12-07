import KempfNess.EntropyTwoComplete

/-! The actual real unitary Lie algebra, its two restricted orbit operators and determinant product. -/

namespace KempfNess.EntropySplit

open Matrix Realization SymmetricFrame EntropyTwo

noncomputable def realSkewPart {n : ℕ} (X : SkewHermitianMatrix n) : realSkewSpace n :=
  ⟨(1/2:ℝ) • (X.val-X.valᵀ), by
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
      module
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub]
      simp only [star_trivial]
      change (1/2:ℝ) • (X.valᴴ-(X.valᴴ)ᵀ) = _
      have hX : X.valᴴ = -X.val := X.property
      rw [hX, Matrix.transpose_neg]
      module⟩

noncomputable def compactPart {n : ℕ} (X : SkewHermitianMatrix n) : compactSpace n :=
  ⟨(1/2:ℝ) • (X.val+X.valᵀ), by
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add]
      simp only [star_trivial]
      change (1/2:ℝ) • (X.valᴴ+(X.valᴴ)ᵀ) = _
      have hX : X.valᴴ = -X.val := X.property
      rw [hX, Matrix.transpose_neg]
      module⟩

noncomputable def sumUnitaryEquiv (n : ℕ) :
    (realSkewSpace n × compactSpace n) ≃ₗ[ℝ] SkewHermitianMatrix n where
  toFun x := ⟨x.1.val+x.2.val, by
    change (x.1.val+x.2.val)ᴴ = -(x.1.val+x.2.val)
    rw [Matrix.conjTranspose_add, x.1.property.2, x.2.property.2, neg_add]⟩
  invFun X := (realSkewPart X, compactPart X)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      change (1/2:ℝ) • ((x.1.val+x.2.val)-(x.1.val+x.2.val)ᵀ) = x.1.val
      rw [Matrix.transpose_add, x.1.property.1, x.2.property.1]
      module
    · apply Subtype.ext
      change (1/2:ℝ) • ((x.1.val+x.2.val)+(x.1.val+x.2.val)ᵀ) = x.2.val
      rw [Matrix.transpose_add, x.1.property.1, x.2.property.1]
      module
  right_inv X := by
    apply Subtype.ext
    change (1/2:ℝ) • (X.val-X.valᵀ)+(1/2:ℝ) • (X.val+X.valᵀ) = X.val
    module
  map_add' x y := by
    apply Subtype.ext
    change (x.1.val+y.1.val)+(x.2.val+y.2.val) = (x.1.val+x.2.val)+(y.1.val+y.2.val)
    abel
  map_smul' a x := by
    apply Subtype.ext
    change a • x.1.val+a • x.2.val = a • (x.1.val+x.2.val)
    exact (smul_add _ _ _).symm

theorem orbitOperator_preserves_realSkew {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (X : realSkewSpace n) :
    v.orbitOperator X.val ∈ realSkewSpace n := by
  refine ⟨?_, orbitOperator_preserves_skewHermitian v hmu X.val X.property.2⟩
  have he := orbitOperator_transpose v X.val
  rw [hs, X.property.1, neg_neg] at he
  exact neg_eq_iff_eq_neg.mp he.symm

noncomputable def realSkewOperator {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) : realSkewSpace n →ₗ[ℝ] realSkewSpace n where
  toFun X := ⟨v.orbitOperator X.val, orbitOperator_preserves_realSkew v hs hmu X⟩
  map_add' X Y := Subtype.ext (((orbitOperatorLinearMap v).restrictScalars ℝ).map_add X.val Y.val)
  map_smul' a X := Subtype.ext (((orbitOperatorLinearMap v).restrictScalars ℝ).map_smul a X.val)

theorem unitary_split_operator {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) :
    (sumUnitaryEquiv n).symm.toLinearMap.comp
        ((skewOrbitOperator v hmu).comp (sumUnitaryEquiv n).toLinearMap) =
      LinearMap.prodMap (realSkewOperator v hs hmu) (compactOperator v hs hmu) := by
  apply LinearMap.ext
  intro x
  apply (sumUnitaryEquiv n).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change v.orbitOperator (x.1.val+x.2.val) = v.orbitOperator x.1.val+v.orbitOperator x.2.val
  exact ((orbitOperatorLinearMap v).restrictScalars ℝ).map_add x.1.val x.2.val

theorem unitary_determinant_split {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) :
    LinearMap.det (skewOrbitOperator v hmu) =
      LinearMap.det (realSkewOperator v hs hmu) * LinearMap.det (compactOperator v hs hmu) := by
  have hd := congrArg LinearMap.det (unitary_split_operator v hs hmu)
  rw [LinearMap.det_prodMap] at hd
  calc
    _ = LinearMap.det ((sumUnitaryEquiv n).symm.toLinearMap.comp
        ((skewOrbitOperator v hmu).comp (sumUnitaryEquiv n).toLinearMap)) :=
      (LinearMap.det_conj (skewOrbitOperator v hmu) (sumUnitaryEquiv n).symm).symm
    _ = _ := hd

theorem source_determinant_factor {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i))) :
    LinearMap.det (skewOrbitOperator v hmu) =
      (2:ℝ)^n * ‖(SpectralHankel.square v).det‖ * LinearMap.det (realSkewOperator v hs hmu) := by
  rw [unitary_determinant_split v hs hmu, source_symmetric_hankel_determinant v hs hmu l r hl hr hT]
  ring

theorem realSkewOperator_two (v : KempfNess.Realization 2 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) :
    realSkewOperator v hs hmu = EntropyTwo.blockOperator v hs := by
  apply LinearMap.ext
  intro X
  rfl

end KempfNess.EntropySplit
