import KempfNess.CayleyAlgebra

/-! The complex chart bijection and exact positive-definite domain in all finite dimensions. -/

namespace KempfNess.Cayley
open Matrix
open scoped ComplexOrder Matrix.Norms.Operator

theorem isUnit_det_of_left_inverse {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : B * A = 1) : IsUnit A.det := by
  letI : Invertible A.det := Matrix.detInvertibleOfLeftInverse A B h
  exact isUnit_of_invertible _

theorem forward_add_one_isUnit {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit (1-X).det) : IsUnit (forward X + 1).det := by
  apply isUnit_det_of_left_inverse _ ((1/2 : ℂ) • (1-X))
  rw [forward_add_one X ha, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ ha, smul_smul]
  norm_num

theorem backward_mul_denominator {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hb : IsUnit (E+1).det) : backward E * (E+1) = E-1 := by
  rw [backward, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hb, Matrix.mul_one]

theorem one_sub_backward {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hb : IsUnit (E+1).det) : 1-backward E = (2 : ℂ) • (E+1)⁻¹ := by
  have hsum : (E+1)-(E-1) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [two_smul]; abel
  calc
    1-backward E = (E+1)*(E+1)⁻¹ - (E-1)*(E+1)⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ hb]; rfl
    _ = ((E+1)-(E-1))*(E+1)⁻¹ := (Matrix.sub_mul (E+1) (E-1) _).symm
    _ = (2 : ℂ) • (E+1)⁻¹ := by rw [hsum, Matrix.smul_mul, Matrix.one_mul]

theorem one_add_backward {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hb : IsUnit (E+1).det) : 1+backward E = (2 : ℂ) • (E*(E+1)⁻¹) := by
  have hsum : (E+1)+(E-1) = (2 : ℂ) • E := by rw [two_smul]; abel
  calc
    1+backward E = (E+1)*(E+1)⁻¹ + (E-1)*(E+1)⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ hb]; rfl
    _ = ((E+1)+(E-1))*(E+1)⁻¹ := (Matrix.add_mul (E+1) (E-1) _).symm
    _ = (2 : ℂ) • (E*(E+1)⁻¹) := by rw [hsum, Matrix.smul_mul]

theorem backward_denominator_inv {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hb : IsUnit (E+1).det) : (1-backward E)⁻¹ = (1/2 : ℂ) • (E+1) := by
  apply Matrix.inv_eq_left_inv
  rw [one_sub_backward E hb, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ hb, smul_smul]
  norm_num

theorem backward_denominator_isUnit {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hb : IsUnit (E+1).det) : IsUnit (1-backward E).det := by
  apply isUnit_det_of_left_inverse _ ((1/2 : ℂ) • (E+1))
  rw [one_sub_backward E hb, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ hb, smul_smul]
  norm_num

theorem forward_backward {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hb : IsUnit (E+1).det) : forward (backward E) = E := by
  rw [forward, one_add_backward E hb, backward_denominator_inv E hb,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hb,
    Matrix.mul_one, smul_smul]
  norm_num

theorem backward_skew {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (hb : IsUnit (E+1).det) :
    (backward E)ᵀ = -backward E := by
  letI : Invertible (E+1) := Matrix.invertibleOfIsUnitDet _ hb
  letI : Invertible (E+1)ᵀ := Matrix.invertibleOfIsUnitDet _ (by simpa only [Matrix.det_transpose] using hb)
  have ho := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1
  have hT : (E+1)ᵀ * (backward E)ᵀ = (E-1)ᵀ := by
    rw [← Matrix.transpose_mul, backward_mul_denominator E hb]
  have hz : (E-1)ᵀ*(E+1) + (E+1)ᵀ*(E-1) = 0 := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
    calc
      (Eᵀ-1)*(E+1)+(Eᵀ+1)*(E-1) = Eᵀ*E + Eᵀ*E - (1+1) := by noncomm_ring
      _ = 0 := by rw [ho]; abel
  apply Matrix.mul_right_injective_of_invertible (E+1)ᵀ
  apply Matrix.mul_left_injective_of_invertible (E+1)
  change ((E+1)ᵀ * (backward E)ᵀ) * (E+1) =
    ((E+1)ᵀ * (-backward E)) * (E+1)
  rw [hT, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, backward_mul_denominator E hb]
  exact eq_neg_of_add_eq_zero_left hz

theorem backward_hermitian {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.IsHermitian) (hb : IsUnit (E+1).det) : (backward E).IsHermitian := by
  have he : backward E = 1 - (2 : ℂ) • (E+1)⁻¹ := by
    rw [← one_sub_backward E hb]
    abel
  change (backward E)ᴴ = backward E
  rw [he]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, hE.eq]
  norm_num

theorem complex_chart_bijective (n : ℕ) : Set.BijOn (@forward n)
    {X | Xᵀ = -X ∧ IsUnit (1-X).det}
    {E | E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧ IsUnit (E+1).det} := by
  refine ⟨?_,?_,?_⟩
  · intro X hX
    exact ⟨forward_mem_specialOrthogonal X hX.1 hX.2, forward_add_one_isUnit X hX.2⟩
  · intro X hX Y hY he
    have hh := congrArg backward he
    simpa only [backward_forward X hX.2, backward_forward Y hY.2] using hh
  · intro E hE
    exact ⟨backward E,⟨backward_skew E hE.1 hE.2,backward_denominator_isUnit E hE.2⟩,
      forward_backward E hE.2⟩

theorem forward_posDef_of_denominator_posDef {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = -X) (ha : (1-X).PosDef) :
    (forward X).PosDef := by
  have hu : IsUnit (1-X).det := (Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit
  have hb : (1+X).PosDef := by rw [← skew_denominator_transpose X hX]; exact ha.transpose
  let S := ha.posSemidef.sqrt
  have hS : S.PosDef := ha.posDef_sqrt
  have hS2 : S*S = 1-X := ha.posSemidef.sqrt_mul_self
  have hSu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hB : 1+X = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - S*S := by
    rw [hS2, two_smul]
    abel
  have hE : forward X = S⁻¹ * (1+X) * S⁻¹ := by
    rw [forward_eq_twice_inverse X hu, ← hS2, Matrix.mul_inv_rev, hB,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hc : S⁻¹ * (S*S) * S⁻¹ = 1 := by
      rw [← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ hSu,
        Matrix.one_mul, Matrix.mul_nonsing_inv _ hSu]
    rw [hc]
  rw [hE]
  have hp := hb.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr hS.inv.isUnit)
  simpa only [hS.inv.isHermitian.eq] using hp

theorem denominator_posDef_of_forward_posDef {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (ha : IsUnit (1-X).det)
    (hE : (forward X).PosDef) : (1-X).PosDef := by
  have hi := (hE.add Matrix.PosDef.one).inv
  have he : 1-X = (forward X + 1)⁻¹ + (forward X + 1)⁻¹ := by
    rw [forward_add_one_inv X ha, ← add_smul]
    norm_num
  rw [he]
  exact hi.add hi

theorem positive_chart_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) (ha : IsUnit (1-X).det) :
    (forward X).PosDef ↔ (1-X).PosDef :=
  ⟨denominator_posDef_of_forward_posDef X ha, forward_posDef_of_denominator_posDef X hX⟩

theorem backward_positive_denominator {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.PosDef) : (1-backward E).PosDef := by
  have hp := hE.add Matrix.PosDef.one
  have hu : IsUnit (E+1).det := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  rw [one_sub_backward E hu, two_smul]
  exact hp.inv.add hp.inv

theorem positive_chart_bijective (n : ℕ) : Set.BijOn (@forward n)
    {X | Xᵀ = -X ∧ (1-X).PosDef}
    {E | E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧ E.PosDef} := by
  refine ⟨?_,?_,?_⟩
  · intro X hX
    exact ⟨forward_mem_specialOrthogonal X hX.1
      ((Matrix.isUnit_iff_isUnit_det _).mp hX.2.isUnit),
      forward_posDef_of_denominator_posDef X hX.1 hX.2⟩
  · intro X hX Y hY he
    have hh := congrArg backward he
    simpa only [backward_forward X ((Matrix.isUnit_iff_isUnit_det _).mp hX.2.isUnit),
      backward_forward Y ((Matrix.isUnit_iff_isUnit_det _).mp hY.2.isUnit)] using hh
  · intro E hE
    have hu : IsUnit (E+1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hE.2.add Matrix.PosDef.one).isUnit
    exact ⟨backward E,⟨backward_skew E hE.1 hu,backward_positive_denominator E hE.2⟩,
      forward_backward E hu⟩

theorem positive_source_chart_surjective {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.PosDef) (ho : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ,
      Kᵀ = -K ∧ (1-SkewExponential.generator K).PosDef ∧
        forward (SkewExponential.generator K) = E := by
  have hu : IsUnit (E+1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hE.add Matrix.PosDef.one).isUnit
  have hx := backward_skew E ho hu
  have hh := backward_hermitian E hE.isHermitian hu
  have he : backward E = SkewExponential.generator ((backward E).map Complex.im) :=
    OrthogonalLog.hermitian_skew_eq_i_imaginaryPart _ hh hx
  refine ⟨(backward E).map Complex.im,OrthogonalLog.imaginaryPart_skew _ hx,?_,?_⟩
  · rw [← he]
    exact backward_positive_denominator E hE
  · rw [← he]
    exact forward_backward E hu

end KempfNess.Cayley

