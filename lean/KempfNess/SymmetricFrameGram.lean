import KempfNess.SymmetricFrameCodomain

/-! The native orbit Gram form and its actual restricted complex operator. -/

namespace KempfNess.SymmetricFrame

open Matrix Realization

theorem symmetricEntries_star {n : ℕ} (x : Index n → ℂ) :
    symmetricEntries (star x) = (symmetricEntries x).map star := by
  ext i j
  simp only [symmetricEntries, Matrix.map_apply, Pi.star_apply]
  split_ifs <;> rfl

theorem skewEntries_star {n : ℕ} (x : Cayley.Coordinate n → ℂ) :
    Cayley.skewEntries (star x) = (Cayley.skewEntries x).map star := by
  ext i j
  simp only [Cayley.skewEntries, Matrix.map_apply, Pi.star_apply]
  split_ifs <;> simp

theorem frobenius_symmetricEntries {n : ℕ} (x y : Index n → ℂ) :
    KempfNess.frobenius (symmetricEntries x) (symmetricEntries y) =
      star x ⬝ᵥ (domainMetric n *ᵥ y) := by
  have he : KempfNess.frobenius (symmetricEntries x) (symmetricEntries y) =
      bilinearPairing (symmetricEntries (star x)) (symmetricEntries y) := by
    rw [symmetricEntries_star]
    rfl
  rw [he, bilinearPairing_domainMetric]

theorem frobenius_skewEntries {n : ℕ} (x y : Cayley.Coordinate n → ℂ) :
    KempfNess.frobenius (Cayley.skewEntries x) (Cayley.skewEntries y) =
      2 * ∑ a, star (x a) * y a := by
  have he : KempfNess.frobenius (Cayley.skewEntries x) (Cayley.skewEntries y) =
      bilinearPairing (Cayley.skewEntries (star x)) (Cayley.skewEntries y) := by
    rw [skewEntries_star]
    rfl
  rw [he, bilinearPairing_skewEntries]
  rfl

def oddVector {n : ℕ} (v : KempfNess.Realization n 1 1) : Index n → ℂ
  | .inl a => v.A a.val.1 a.val.2
  | .inr i => v.B i 0

theorem odd_fields {n : ℕ} (w : KempfNess.Realization n 1 1)
    (hw : w.transpose = w.smul (-1)) : w.Aᵀ = -w.A ∧ w.C = -w.Bᵀ := by
  have hA := congrArg KempfNess.Realization.A hw
  have hC := congrArg KempfNess.Realization.C hw
  change w.Aᵀ = (-1 : ℂ) • w.A at hA
  change w.Bᵀ = (-1 : ℂ) • w.C at hC
  simp only [neg_one_smul] at hA hC
  exact ⟨hA, by rw [hC, neg_neg]⟩

theorem oddVector_pairing {n : ℕ} (w z : KempfNess.Realization n 1 1)
    (hw : w.transpose = w.smul (-1)) (hz : z.transpose = z.smul (-1)) :
    w.frobenius z = 2 * (star (oddVector w) ⬝ᵥ oddVector z) := by
  have hwf := odd_fields w hw
  have hzf := odd_fields z hz
  have hwA := skewEntries_extract w.A hwf.1
  have hzA := skewEntries_extract z.A hzf.1
  rw [Realization.frobenius, hwf.2, hzf.2,
    KempfNess.frobenius_neg_left, KempfNess.frobenius_neg_right, neg_neg,
    KempfNess.frobenius_transpose, ← hwA, ← hzA, frobenius_skewEntries]
  have hB : KempfNess.frobenius w.B z.B = ∑ i, star (w.B i 0) * z.B i 0 := by
    simp [KempfNess.frobenius]
  rw [hB]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_sum_type, oddVector]
  ring

theorem squareLinear_native_gram {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) (x y : Index n → ℂ) :
    v.gram (symmetricEntries x) (symmetricEntries y) =
      2 * (star (squareLinear v x) ⬝ᵥ squareLinear v y) := by
  exact oddVector_pairing _ _
    (orbitTangent_symmetric_odd v hv _ (symmetricEntries_transpose x))
    (orbitTangent_symmetric_odd v hv _ (symmetricEntries_transpose y))

theorem orbitOperator_preserves_symmetric {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = X) :
    (v.orbitOperator X)ᵀ = v.orbitOperator X := by
  have he := orbitOperator_transpose v X
  rw [hv, hX, orbitOperator_neg] at he
  exact neg_injective he.symm

noncomputable def restrictedOperator {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) : symmetricSpace n →ₗ[ℂ] symmetricSpace n where
  toFun X := ⟨v.orbitOperator X.val, orbitOperator_preserves_symmetric v hv X.val X.property⟩
  map_add' X Y := Subtype.ext ((orbitOperatorLinearMap v).map_add X.val Y.val)
  map_smul' a X := Subtype.ext ((orbitOperatorLinearMap v).map_smul a X.val)

noncomputable def coordinateOperator {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) : (Index n → ℂ) →ₗ[ℂ] (Index n → ℂ) :=
  (symmetricEquiv n).symm.toLinearMap.comp ((restrictedOperator v hv).comp (symmetricEquiv n).toLinearMap)

noncomputable def operatorMatrix {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) : Matrix (Index n) (Index n) ℂ :=
  LinearMap.toMatrix' (coordinateOperator v hv)

theorem operatorMatrix_mulVec {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) (x : Index n → ℂ) :
    operatorMatrix v hv *ᵥ x = symmetricVector (v.orbitOperator (symmetricEntries x)) :=
  LinearMap.toMatrix'_mulVec _ x

theorem operatorMatrix_reconstruct {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) (x : Index n → ℂ) :
    symmetricEntries (operatorMatrix v hv *ᵥ x) = v.orbitOperator (symmetricEntries x) := by
  rw [operatorMatrix_mulVec]
  exact symmetricEntries_vector _ (orbitOperator_preserves_symmetric v hv _ (symmetricEntries_transpose x))

theorem operatorMatrix_pairing {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) (x y : Index n → ℂ) :
    star x ⬝ᵥ ((domainMetric n * operatorMatrix v hv) *ᵥ y) =
      2 * (star (squareMatrix v *ᵥ x) ⬝ᵥ (squareMatrix v *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec, ← frobenius_symmetricEntries,
    operatorMatrix_reconstruct]
  change KempfNess.frobenius (symmetricEntries x)
    (v.orbitAdjoint (v.orbitTangent (symmetricEntries y))) = _
  rw [← gram_eq_adjoint_pairing, squareLinear_native_gram v hv,
    squareMatrix_mulVec, squareMatrix_mulVec]

theorem operatorMatrix_gram {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) :
    domainMetric n * operatorMatrix v hv = (2 : ℂ) • ((squareMatrix v)ᴴ * squareMatrix v) := by
  ext i j
  have he := operatorMatrix_pairing v hv (Pi.single i 1) (Pi.single j 1)
  have hi : star (Pi.single i (1 : ℂ) : Index n → ℂ) = Pi.single i 1 := by
    funext a
    simp [Pi.star_apply, Pi.single_apply]
  rw [hi] at he
  simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul] at he
  simpa only [Pi.star_apply, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using he

theorem operatorMatrix_det {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) :
    (operatorMatrix v hv).det = LinearMap.det (restrictedOperator v hv) := by
  rw [operatorMatrix, LinearMap.det_toMatrix', coordinateOperator]
  exact LinearMap.det_conj (restrictedOperator v hv) (symmetricEquiv n).symm

end KempfNess.SymmetricFrame
