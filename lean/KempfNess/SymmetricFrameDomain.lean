import KempfNess.SymmetricFramePairing

/-! Complex orthogonal transport of the full symmetric domain. -/

namespace KempfNess.SymmetricFrame

open Matrix Realization

theorem weighted_congruence_of_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S D : Matrix ι ι ℂ)
    (h : ∀ x y : ι → ℂ, (S *ᵥ x) ⬝ᵥ (D *ᵥ (S *ᵥ y)) = x ⬝ᵥ (D *ᵥ y)) :
    Sᵀ * D * S = D := by
  have he (x y : ι → ℂ) : x ⬝ᵥ ((Sᵀ * D * S) *ᵥ y) = x ⬝ᵥ (D *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x Sᵀ, Matrix.vecMul_transpose]
    exact h x y
  ext i j
  simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul] using
    he (Pi.single i 1) (Pi.single j 1)

theorem det_sq_one_of_weighted_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S D : Matrix ι ι ℂ) (hD : D.det ≠ 0) (h : Sᵀ * D * S = D) : S.det ^ 2 = 1 := by
  have he := congrArg Matrix.det h
  simp only [Matrix.det_mul, Matrix.det_transpose] at he
  have hz : D.det * (S.det ^ 2 - 1) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hD)

theorem norm_one_of_sq_one (z : ℂ) (hz : z ^ 2 = 1) : ‖z‖ = 1 := by
  have he := congrArg norm hz
  rw [norm_pow, norm_one] at he
  nlinarith [norm_nonneg z]

noncomputable def domainMetric (n : ℕ) : Matrix (Index n) (Index n) ℂ :=
  Matrix.diagonal domainWeight

theorem domainMetric_det (n : ℕ) : (domainMetric n).det = 2 ^ Fintype.card (Cayley.Coordinate n) := by
  simp [domainMetric, Matrix.det_diagonal, Fintype.prod_sum_type, domainWeight]

theorem domainMetric_det_ne_zero (n : ℕ) : (domainMetric n).det ≠ 0 := by
  rw [domainMetric_det]
  exact pow_ne_zero _ (by norm_num)

theorem bilinearPairing_domainMetric {n : ℕ} (x y : Index n → ℂ) :
    bilinearPairing (symmetricEntries x) (symmetricEntries y) = x ⬝ᵥ (domainMetric n *ᵥ y) := by
  rw [bilinearPairing_symmetricEntries]
  simp only [dotProduct, domainMetric, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def domainLinear {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Index n → ℂ) →ₗ[ℂ] (Index n → ℂ) where
  toFun x := symmetricVector (conjugate g (symmetricEntries x))
  map_add' x y := by
    have he := (symmetricLinear n).map_add x y
    change symmetricEntries (x+y) = symmetricEntries x + symmetricEntries y at he
    funext a
    rcases a with a | i <;>
      simp only [he, symmetricVector, conjugate, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_apply, Pi.add_apply]
  map_smul' z x := by
    have he := (symmetricLinear n).map_smul z x
    change symmetricEntries (z • x) = z • symmetricEntries x at he
    funext a
    rcases a with a | i <;>
      simp only [he, symmetricVector, conjugate, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

noncomputable def domainMatrix {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Index n) (Index n) ℂ := LinearMap.toMatrix' (domainLinear g)

theorem domainMatrix_mulVec {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (x : Index n → ℂ) :
    domainMatrix g *ᵥ x = symmetricVector (conjugate g (symmetricEntries x)) :=
  LinearMap.toMatrix'_mulVec _ x

theorem symmetricEntries_domainMatrix {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (x : Index n → ℂ) :
    symmetricEntries (domainMatrix g *ᵥ x) = conjugate g (symmetricEntries x) := by
  rw [domainMatrix_mulVec]
  apply symmetricEntries_vector
  rw [conjugate_transpose_orthogonal g hg, symmetricEntries_transpose]

theorem domainMatrix_weighted_orthogonal {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    (domainMatrix g)ᵀ * domainMetric n * domainMatrix g = domainMetric n := by
  apply weighted_congruence_of_pairing
  intro x y
  rw [← bilinearPairing_domainMetric, ← bilinearPairing_domainMetric,
    symmetricEntries_domainMatrix g hg, symmetricEntries_domainMatrix g hg,
    bilinearPairing_conjugate g hg]

theorem domainMatrix_det_sq {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    (domainMatrix g).det ^ 2 = 1 :=
  det_sq_one_of_weighted_congruence _ _ (domainMetric_det_ne_zero n)
    (domainMatrix_weighted_orthogonal g hg)

theorem domainMatrix_det_norm {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    ‖(domainMatrix g).det‖ = 1 := norm_one_of_sq_one _ (domainMatrix_det_sq g hg)

end KempfNess.SymmetricFrame
