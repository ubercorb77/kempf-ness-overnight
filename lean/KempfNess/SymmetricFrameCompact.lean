import KempfNess.SymmetricFrameDeterminant

/-! The native real restriction on i Sym(n,R) and its complexification at balance. -/

namespace KempfNess.SymmetricFrame

open Matrix Realization

def compactSpace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᵀ = X ∧ Xᴴ = -X}
  zero_mem' := by simp
  add_mem' hX hY := by
    exact ⟨by rw [Matrix.transpose_add, hX.1, hY.1],
      by rw [Matrix.conjTranspose_add, hX.2, hY.2, neg_add]⟩
  smul_mem' a X hX := by
    exact ⟨by rw [Matrix.transpose_smul, hX.1],
      by rw [Matrix.conjTranspose_smul, hX.2]; simp⟩

noncomputable def compactEntries {n : ℕ} (x : Index n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • symmetricEntries (fun a => (x a : ℂ))

theorem symmetricEntries_conjTranspose {n : ℕ} (x : Index n → ℂ) :
    (symmetricEntries x)ᴴ = symmetricEntries (star x) := by
  rw [symmetricEntries_star]
  ext i j
  exact congrArg star (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
    (symmetricEntries_transpose x))

theorem compactEntries_mem {n : ℕ} (x : Index n → ℝ) :
    compactEntries x ∈ compactSpace n := by
  have hx : star (fun a => (x a : ℂ)) = fun a => (x a : ℂ) := by
    funext a
    simp
  constructor
  · rw [compactEntries, Matrix.transpose_smul, symmetricEntries_transpose]
  · rw [compactEntries, Matrix.conjTranspose_smul, symmetricEntries_conjTranspose, hx]
    simp [Complex.star_def]

theorem compact_entry_re_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hs : Xᵀ = X) (hk : Xᴴ = -X) (i j : Fin n) : (X i j).re = 0 := by
  have ht : X j i = X i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hs
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).re) hk
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
    Complex.conj_re, Complex.neg_re, ht] at he
  linarith

theorem compactEntries_coordinates {n : ℕ} (x : Index n → ℝ) :
    (fun a => (symmetricVector (compactEntries x) a).im) = x := by
  funext a
  rcases a with a | i
  · simp [symmetricVector, compactEntries, symmetricEntries, a.property, Complex.mul_im]
  · simp [symmetricVector, compactEntries, symmetricEntries, Complex.mul_im]

theorem compactEntries_reconstruct {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hs : Xᵀ = X) (hk : Xᴴ = -X) :
    compactEntries (fun a => (symmetricVector X a).im) = X := by
  have hY : (X.map (fun z => (z.im : ℂ)))ᵀ = X.map (fun z => (z.im : ℂ)) :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map (fun z => (z.im : ℂ))) hs
  change Complex.I • symmetricEntries (symmetricVector (X.map (fun z => (z.im : ℂ)))) = X
  rw [symmetricEntries_vector _ hY]
  ext i j
  apply Complex.ext <;>
    simp [Matrix.smul_apply, Matrix.map_apply, Complex.mul_re, Complex.mul_im,
      compact_entry_re_zero X hs hk i j]

noncomputable def compactEquiv (n : ℕ) : (Index n → ℝ) ≃ₗ[ℝ] compactSpace n where
  toFun x := ⟨compactEntries x, compactEntries_mem x⟩
  invFun X a := (symmetricVector X.val a).im
  left_inv := compactEntries_coordinates
  right_inv X := Subtype.ext (compactEntries_reconstruct X.val X.property.1 X.property.2)
  map_add' x y := by
    apply Subtype.ext
    change compactEntries (x+y) = compactEntries x + compactEntries y
    ext i j
    simp only [compactEntries, symmetricEntries, Matrix.add_apply, Matrix.smul_apply,
      Pi.add_apply, Complex.ofReal_add, smul_eq_mul]
    split_ifs <;> ring
  map_smul' a x := by
    apply Subtype.ext
    change compactEntries (a • x) = a • compactEntries x
    ext i j
    simp only [compactEntries, symmetricEntries, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, Complex.real_smul, RingHom.id_apply]
    split_ifs <;> ring

theorem compactSpace_finrank (n : ℕ) :
    Module.finrank ℝ (compactSpace n) = Fintype.card (Cayley.Coordinate n) + n := by
  rw [← (compactEquiv n).finrank_eq]
  simp [Index]

noncomputable def compactOperator {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) : compactSpace n →ₗ[ℝ] compactSpace n where
  toFun X := ⟨v.orbitOperator X.val,
    orbitOperator_preserves_symmetric v hs X.val X.property.1,
    orbitOperator_preserves_skewHermitian v hmu X.val X.property.2⟩
  map_add' X Y := Subtype.ext (((orbitOperatorLinearMap v).restrictScalars ℝ).map_add X.val Y.val)
  map_smul' a X := Subtype.ext (((orbitOperatorLinearMap v).restrictScalars ℝ).map_smul a X.val)

theorem symmetric_hermitian_im_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hs : Xᵀ = X) (hh : Xᴴ = X) (i j : Fin n) : (X i j).im = 0 := by
  have ht : X j i = X i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hs
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).im) hh
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, ht] at he
  linarith

theorem operatorMatrix_entry {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (i j : Index n) :
    operatorMatrix v hs i j =
      symmetricVector (v.orbitOperator (symmetricEntries (Pi.single j 1))) i := by
  have he := congrFun (operatorMatrix_mulVec v hs (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using he

theorem operatorMatrix_im_zero {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (i j : Index n) :
    (operatorMatrix v hs i j).im = 0 := by
  have hj : star (Pi.single j (1 : ℂ) : Index n → ℂ) = Pi.single j 1 := by
    funext a
    simp [Pi.star_apply, Pi.single_apply]
  have hh : (symmetricEntries (Pi.single j (1 : ℂ)))ᴴ = symmetricEntries (Pi.single j 1) := by
    rw [symmetricEntries_conjTranspose, hj]
  have hreal := symmetric_hermitian_im_zero (v.orbitOperator (symmetricEntries (Pi.single j 1)))
    (orbitOperator_preserves_symmetric v hs _ (symmetricEntries_transpose _))
    (orbitOperator_preserves_hermitian v hmu _ hh)
  rw [operatorMatrix_entry]
  rcases i with a | i
  · exact hreal a.val.1 a.val.2
  · exact hreal i i

noncomputable def realOperatorMatrix {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) : Matrix (Index n) (Index n) ℝ := (operatorMatrix v hs).map Complex.re

theorem realOperatorMatrix_complexify {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) :
    (realOperatorMatrix v hs).map Complex.ofRealHom = operatorMatrix v hs := by
  ext i j
  apply Complex.ext <;> simp [realOperatorMatrix, operatorMatrix_im_zero v hs hmu i j]

theorem realOperatorMatrix_mulVec {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (x : Index n → ℝ) :
    (fun a => ((realOperatorMatrix v hs *ᵥ x) a : ℂ)) =
      operatorMatrix v hs *ᵥ (fun a => (x a : ℂ)) := by
  funext a
  change Complex.ofRealHom ((realOperatorMatrix v hs *ᵥ x) a) = _
  rw [RingHom.map_mulVec Complex.ofRealHom, realOperatorMatrix_complexify v hs hmu]
  rfl

theorem compactEntries_operator {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (x : Index n → ℝ) :
    compactEntries (realOperatorMatrix v hs *ᵥ x) = v.orbitOperator (compactEntries x) := by
  rw [compactEntries, realOperatorMatrix_mulVec v hs hmu, operatorMatrix_reconstruct]
  exact ((orbitOperatorLinearMap v).map_smul Complex.I
    (symmetricEntries (fun a => (x a : ℂ)))).symm

theorem compactOperator_coordinates {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) :
    (compactEquiv n).symm.toLinearMap.comp ((compactOperator v hs hmu).comp (compactEquiv n).toLinearMap) =
      Matrix.toLin' (realOperatorMatrix v hs) := by
  apply LinearMap.ext
  intro x
  apply (compactEquiv n).injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (compactEntries_operator v hs hmu x).symm

theorem compactOperator_det {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) :
    (realOperatorMatrix v hs).det = LinearMap.det (compactOperator v hs hmu) := by
  have he := congrArg LinearMap.det (compactOperator_coordinates v hs hmu)
  rw [LinearMap.det_toLin'] at he
  have hc := LinearMap.det_conj (compactOperator v hs hmu) (compactEquiv n).symm
  exact he.symm.trans hc

theorem real_complex_restriction_det {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) :
    ((LinearMap.det (compactOperator v hs hmu) : ℝ) : ℂ) =
      LinearMap.det (restrictedOperator v hs) := by
  rw [← compactOperator_det, ← operatorMatrix_det]
  have he := congrArg Matrix.det (realOperatorMatrix_complexify v hs hmu)
  change (Complex.ofRealHom.mapMatrix (realOperatorMatrix v hs)).det = _ at he
  rw [← RingHom.map_det] at he
  exact he

end KempfNess.SymmetricFrame
