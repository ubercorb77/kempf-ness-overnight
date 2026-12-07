import KempfNess.SkewOrbitOperator

/-!
# Real-form complexification, determinant equality and positivity

Reference notes Theorem 4.2. All finite dimensions, including zero, are covered.
-/

namespace KempfNess.SkewComplexification

open Matrix Module

theorem sum_real_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (b : ι → KempfNess.SkewHermitianMatrix n) (c : ι → ℂ)
    (hc : ∑ i, c i • (b i : Matrix (Fin n) (Fin n) ℂ) = 0) :
    ∑ i, (c i).re • b i = 0 := by
  classical
  have hb (i : ι) : (b i : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(b i : Matrix (Fin n) (Fin n) ℂ) :=
    (b i).property
  have hs : ∑ i, star (c i) • (b i : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    have he := congrArg Matrix.conjTranspose hc
    simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hb, smul_neg,
      Finset.sum_neg_distrib, Matrix.conjTranspose_zero, neg_eq_zero] using he
  have he : (∑ i, (c i).re • (b i : Matrix (Fin n) (Fin n) ℂ)) =
      (1 / 2 : ℂ) • ((∑ i, c i • (b i : Matrix (Fin n) (Fin n) ℂ)) +
        ∑ i, star (c i) • (b i : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_smul, smul_smul, ← IsScalarTower.algebraMap_smul ℂ]
    congr 1
    change ((c i).re : ℂ) = (1 / 2 : ℂ) * (c i + star (c i))
    apply Complex.ext <;> simp
    ring
  have hz : (∑ i, (c i).re • (b i : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
    rw [he, hc, hs, add_zero, smul_zero]
  apply Subtype.ext
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using hz

theorem basis_complex_linearIndependent {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    LinearIndependent ℂ (fun i => (b i : Matrix (Fin n) (Fin n) ℂ)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hr := sum_real_eq_zero b c hc
  have hi : ∑ j, (-(Complex.I) * c j) • (b j : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    simp only [MulAction.mul_smul, ← Finset.smul_sum, hc, smul_zero]
  have him := sum_real_eq_zero b (fun j => -(Complex.I) * c j) hi
  have him' : ∑ j, (c j).im • b j = 0 := by
    simpa only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
      Complex.neg_im, Complex.I_im, neg_mul, one_mul, zero_sub, neg_neg] using him
  apply Complex.ext
  · exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hr i
  · exact Fintype.linearIndependent_iff.mp b.linearIndependent _ him' i

theorem basis_card {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    Fintype.card ι = Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) := by
  rw [← Module.finrank_eq_card_basis b, KempfNess.skewHermitianMatrix_finrank]
  simp [Matrix, Module.finrank_pi_fintype]

noncomputable def complexBasis {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    Basis ι ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Basis.mk (basis_complex_linearIndependent b)
    ((basis_complex_linearIndependent b).span_eq_top_of_card_eq_finrank' (basis_card b)).ge

theorem complexBasis_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (i : ι) :
    complexBasis b i = (b i : Matrix (Fin n) (Fin n) ℂ) :=
  Basis.mk_apply _ _ i

theorem sum_repr_complex {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (X : KempfNess.SkewHermitianMatrix n) :
    ∑ i, (b.repr X i : ℂ) • complexBasis b i = (X : Matrix (Fin n) (Fin n) ℂ) := by
  have he := congrArg (fun Y : KempfNess.SkewHermitianMatrix n =>
    (Y : Matrix (Fin n) (Fin n) ℂ)) (b.sum_repr X)
  calc
    _ = ∑ i, b.repr X i • (b i : Matrix (Fin n) (Fin n) ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [complexBasis_apply]
      exact IsScalarTower.algebraMap_smul ℂ (b.repr X i) (b i : Matrix (Fin n) (Fin n) ℂ)
    _ = (X : Matrix (Fin n) (Fin n) ℂ) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using he

theorem complexBasis_repr {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (X : KempfNess.SkewHermitianMatrix n)
    (i : ι) : (complexBasis b).repr (X : Matrix (Fin n) (Fin n) ℂ) i = (b.repr X i : ℂ) := by
  rw [← sum_repr_complex b X]
  exact congrFun ((complexBasis b).repr_sum_self (fun j => (b.repr X j : ℂ))) i

theorem matrix_restriction {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n))
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (R : KempfNess.SkewHermitianMatrix n →ₗ[ℝ] KempfNess.SkewHermitianMatrix n)
    (h : ∀ X : KempfNess.SkewHermitianMatrix n, (R X : Matrix (Fin n) (Fin n) ℂ) = L X) :
    LinearMap.toMatrix (complexBasis b) (complexBasis b) L =
      (LinearMap.toMatrix b b R).map Complex.ofRealHom := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Matrix.map_apply]
  rw [complexBasis_apply, ← h, complexBasis_repr]
  rfl

theorem determinant_restriction {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n))
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (R : KempfNess.SkewHermitianMatrix n →ₗ[ℝ] KempfNess.SkewHermitianMatrix n)
    (h : ∀ X : KempfNess.SkewHermitianMatrix n, (R X : Matrix (Fin n) (Fin n) ℂ) = L X) :
    LinearMap.det L = ((LinearMap.det R : ℝ) : ℂ) := by
  rw [← LinearMap.det_toMatrix (complexBasis b), matrix_restriction b L R h]
  change (Complex.ofRealHom.mapMatrix (LinearMap.toMatrix b b R)).det = _
  rw [← RingHom.map_det, LinearMap.det_toMatrix]
  rfl

end KempfNess.SkewComplexification

namespace KempfNess.Realization

theorem orbitOperator_det_real {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) : LinearMap.det (orbitOperatorLinearMap v) =
      ((LinearMap.det (skewOrbitOperator v hv) : ℝ) : ℂ) :=
  KempfNess.SkewComplexification.determinant_restriction
    (Module.finBasis ℝ (KempfNess.SkewHermitianMatrix n))
    (orbitOperatorLinearMap v) (skewOrbitOperator v hv) (fun _ => rfl)

end KempfNess.Realization



namespace KempfNess

open Matrix
open scoped ComplexOrder

noncomputable def stateVectorLinearEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] (StateIndex n → ℂ) where
  toFun := stateVector
  invFun := stateMatrix
  left_inv := stateMatrix_stateVector
  right_inv := stateVector_stateMatrix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Realization

theorem orbitOperator_toLin_gram {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix.toLin' (v.orbitMatrixᴴ * v.orbitMatrix) =
      (stateVectorLinearEquiv n).toLinearMap.comp
        ((orbitOperatorLinearMap v).comp (stateVectorLinearEquiv n).symm.toLinearMap) := by
  apply LinearMap.ext
  intro x
  exact orbitMatrix_gram_mulVec v x

theorem orbitOperator_det_eq_gram {n m p : ℕ} (v : KempfNess.Realization n m p) :
    LinearMap.det (orbitOperatorLinearMap v) = (v.orbitMatrixᴴ * v.orbitMatrix).det := by
  have he := LinearMap.det_toMatrix' (Matrix.toLin' (v.orbitMatrixᴴ * v.orbitMatrix))
  rw [LinearMap.toMatrix'_toLin', orbitOperator_toLin_gram, LinearMap.det_conj] at he
  exact he.symm

theorem orbitOperator_det_pos {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : 0 < LinearMap.det (orbitOperatorLinearMap v) := by
  rw [orbitOperator_det_eq_gram]
  exact (orbitMatrix_gram_posDef v hv).det_pos

theorem skewOrbitOperator_det_pos {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (hc : v.Controllable) : 0 < LinearMap.det (skewOrbitOperator v hv) := by
  have he := orbitOperator_det_pos v hc
  rw [orbitOperator_det_real v hv] at he
  exact Complex.zero_lt_real.mp he

end Realization
end KempfNess
