import KempfNess.SpectralRealForm

/-!
Remark 3.5: basis Gram normalization, positivity, determinant comparison and the complete coordinate quadratic form. No orbit-volume formula is inferred.
-/

namespace KempfNess.SpectralElliptic
open Matrix Realization GramNormal Module
open scoped ComplexOrder

noncomputable def skewPairing {n : ℕ} (X : KempfNess.SkewHermitianMatrix n) :
    KempfNess.SkewHermitianMatrix n →ₗ[ℝ] ℝ where
  toFun Y := (KempfNess.frobenius (X : Matrix (Fin n) (Fin n) ℂ) Y).re
  map_add' Y Z := by
    simp only [Submodule.coe_add, KempfNess.frobenius_add_right, Complex.add_re]
  map_smul' a Y := by
    change (KempfNess.frobenius (X : Matrix (Fin n) (Fin n) ℂ)
      (a • (Y : Matrix (Fin n) (Fin n) ℂ))).re = a * _
    simp [KempfNess.frobenius, Complex.mul_re, Complex.mul_im, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

noncomputable def basisMetricMatrix {n : ℕ} {ι : Type*}
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) : Matrix ι ι ℝ :=
  fun i j => skewPairing (b i) (b j)

noncomputable def basisOrbitMatrix {n m p : ℕ} {ι : Type*}
    (v : Realization n m p) (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) : Matrix ι ι ℝ :=
  fun i j => (v.gram (b i) (b j)).re

theorem basisOrbitMatrix_eq {n m p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Realization n m p) (hv : v.MomentZero)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    basisOrbitMatrix v b = basisMetricMatrix b * LinearMap.toMatrix b b (v.skewOrbitOperator hv) := by
  ext i j
  change (v.gram (b i) (b j)).re = _
  rw [gram_eq_adjoint_pairing]
  change skewPairing (b i) (v.skewOrbitOperator hv (b j)) = _
  rw [← b.sum_repr (v.skewOrbitOperator hv (b j)), map_sum]
  simp only [map_smul, basisMetricMatrix, Matrix.mul_apply, LinearMap.toMatrix_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem basisOrbitMatrix_det {n m p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Realization n m p) (hv : v.MomentZero)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    (basisOrbitMatrix v b).det = (basisMetricMatrix b).det * LinearMap.det (v.skewOrbitOperator hv) := by
  rw [basisOrbitMatrix_eq v hv b, Matrix.det_mul, LinearMap.det_toMatrix]

noncomputable def coordinateOrbitMatrix {n m p : ℕ} {ι : Type*}
    (v : Realization n m p) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) : Matrix ι ι ℝ :=
  fun i j => (v.gram (conjugate g (coordinateBasis g b i))
    (conjugate g (coordinateBasis g b j))).re

theorem coordinateOrbitMatrix_eq {n m p : ℕ} {ι : Type*}
    (v : Realization n m p) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    coordinateOrbitMatrix v g b = basisOrbitMatrix v b := by
  ext i j
  simp only [coordinateOrbitMatrix, coordinateBasis_apply,
    conjugate_cancel_inverse, basisOrbitMatrix]

theorem coordinateOrbitMatrix_det {n m p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Realization n m p) (hv : v.MomentZero)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    (coordinateOrbitMatrix v g b).det =
      (basisMetricMatrix b).det * LinearMap.det (v.skewOrbitOperator hv) := by
  rw [coordinateOrbitMatrix_eq, basisOrbitMatrix_det v hv b]

theorem orthonormal_coordinate_det {n m p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Realization n m p) (hv : v.MomentZero)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (hb : basisMetricMatrix b = 1) :
    (coordinateOrbitMatrix v g b).det = LinearMap.det (v.skewOrbitOperator hv) := by
  rw [coordinateOrbitMatrix_det v hv g b, hb, Matrix.det_one, one_mul]


theorem coordinateMetric_matrix {n : ℕ} {ι : Type*}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    (fun i j => coordinateMetric g (coordinateBasis g b i) (coordinateBasis g b j)) =
      basisMetricMatrix b := by
  funext i j
  simp only [coordinateMetric, coordinateBasis_apply, conjugate_cancel_inverse,
    basisMetricMatrix, skewPairing, LinearMap.coe_mk, AddHom.coe_mk]

theorem coordinateOrbitMatrix_diagonal {n m p : ℕ} {ι : Type*}
    (v : Realization n m p) (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l))
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (i : ι) :
    coordinateOrbitMatrix v g b i i =
      (quadraticForm l ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B)
        (v.C * (g : Matrix (Fin n) (Fin n) ℂ)) (frameGram g) (coordinateBasis g b i)).re := by
  have he := congrArg Complex.re (spectral_energy_formula v l g hA (coordinateBasis g b i))
  simpa only [Complex.ofReal_re, Realization.energy, Realization.gram,
    coordinateOrbitMatrix] using he


theorem skewPairing_symm {n : ℕ} (X Y : KempfNess.SkewHermitianMatrix n) :
    skewPairing X Y = skewPairing Y X := KempfNess.frobenius_re_comm X.val Y.val

theorem skewPairing_pos {n : ℕ} (X : KempfNess.SkewHermitianMatrix n) (hX : X ≠ 0) :
    0 < skewPairing X X := by
  have hn := KempfNess.frobenius_self_re_nonneg X.val
  have hz : (KempfNess.frobenius X.val X.val).re ≠ 0 := by
    intro h
    apply hX
    exact Subtype.ext ((KempfNess.frobenius_self_re_eq_zero_iff _).mp h)
  exact lt_of_le_of_ne hn (Ne.symm hz)

theorem basisMetricMatrix_quadratic {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (x : ι → ℝ) :
    star x ⬝ᵥ (basisMetricMatrix b *ᵥ x) =
      skewPairing (∑ i, x i • b i) (∑ i, x i • b i) := by
  classical
  have he : skewPairing (∑ i, x i • b i) (∑ i, x i • b i) =
      ∑ i, x i * skewPairing (b i) (∑ j, x j • b j) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, skewPairing_symm]
  rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, basisMetricMatrix,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem basisMetricMatrix_posDef {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) : (basisMetricMatrix b).PosDef := by
  classical
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    change skewPairing (b j) (b i) = skewPairing (b i) (b j)
    exact skewPairing_symm _ _
  · intro x hx
    rw [basisMetricMatrix_quadratic]
    apply skewPairing_pos
    intro hz
    apply hx
    funext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent x hz i

theorem normalized_coordinate_det {n m p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Realization n m p) (hv : v.MomentZero)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) :
    (coordinateOrbitMatrix v g b).det / (basisMetricMatrix b).det =
      LinearMap.det (v.skewOrbitOperator hv) := by
  rw [coordinateOrbitMatrix_det v hv g b]
  have hn : (basisMetricMatrix b).det ≠ 0 := (basisMetricMatrix_posDef b).det_pos.ne'
  field_simp


theorem skewPairing_sum_left {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (b : ι → KempfNess.SkewHermitianMatrix n)
    (Y : KempfNess.SkewHermitianMatrix n) :
    skewPairing (∑ i, x i • b i) Y = ∑ i, x i * skewPairing (b i) Y := by
  classical
  rw [skewPairing_symm, map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [skewPairing_symm]

theorem basisOrbitMatrix_quadratic {n m p : ℕ} {ι : Type*} [Fintype ι]
    (v : Realization n m p) (hv : v.MomentZero)
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (x : ι → ℝ) :
    star x ⬝ᵥ (basisOrbitMatrix v b *ᵥ x) =
      skewPairing (∑ i, x i • b i) (v.skewOrbitOperator hv (∑ i, x i • b i)) := by
  classical
  rw [skewPairing_sum_left]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
    basisOrbitMatrix, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [gram_eq_adjoint_pairing]
  change x i * ((KempfNess.frobenius (b i : Matrix (Fin n) (Fin n) ℂ)
    (v.orbitOperator (b j))).re * x j) =
      x i * (x j * (KempfNess.frobenius (b i : Matrix (Fin n) (Fin n) ℂ)
        (v.orbitOperator (b j))).re)
  ring

theorem coordinateOrbitMatrix_quadratic {n m p : ℕ} {ι : Type*} [Fintype ι]
    (v : Realization n m p) (hv : v.MomentZero)
    (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l))
    (b : Basis ι ℝ (KempfNess.SkewHermitianMatrix n)) (x : ι → ℝ) :
    star x ⬝ᵥ (coordinateOrbitMatrix v g b *ᵥ x) =
      (quadraticForm l ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B)
        (v.C * (g : Matrix (Fin n) (Fin n) ℂ)) (frameGram g)
        (↑(∑ i, x i • coordinateBasis g b i) : Matrix (Fin n) (Fin n) ℂ)).re := by
  classical
  let X : gramSkew g := ∑ i, x i • coordinateBasis g b i
  have hx : skewCoordinateEquiv g X = ∑ i, x i • b i := by
    simp [X, coordinateBasis, map_sum, map_smul]
  have hxe : conjugate g (X : Matrix (Fin n) (Fin n) ℂ) =
      ((∑ i, x i • b i : KempfNess.SkewHermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ) :=
    congrArg Subtype.val hx
  rw [coordinateOrbitMatrix_eq, basisOrbitMatrix_quadratic v hv b x]
  change _ = (quadraticForm l _ _ _ (X : Matrix (Fin n) (Fin n) ℂ)).re
  rw [← coordinateMetric_operator v hv l g hA X, coordinateMetric,
    coordinateOperator_apply, conjugate_cancel_inverse, hxe]
  rfl

end KempfNess.SpectralElliptic
