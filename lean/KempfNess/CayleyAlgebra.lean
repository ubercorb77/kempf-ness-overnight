import KempfNess.BrockettCritical
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Tactic

/-! The rational Cayley map, inverse identities and native special orthogonality. -/

namespace KempfNess.Cayley
open Matrix
open scoped ComplexOrder Matrix.Norms.Operator

noncomputable def forward {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :=
  (1 + X) * (1 - X)⁻¹

noncomputable def backward {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) :=
  (E - 1) * (E + 1)⁻¹

theorem skew_denominator_transpose {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) : (1-X)ᵀ = 1+X := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, hX, sub_neg_eq_add]

theorem skew_numerator_transpose {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) : (1+X)ᵀ = 1-X := by
  rw [Matrix.transpose_add, Matrix.transpose_one, hX, sub_eq_add_neg]

theorem skew_determinants_equal {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) : (1+X).det = (1-X).det := by
  rw [← skew_denominator_transpose X hX, Matrix.det_transpose]

theorem one_sub_commute_one_add {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Commute (1-X) (1+X) := by
  change (1-X)*(1+X) = (1+X)*(1-X)
  noncomm_ring

theorem forward_mul_denominator {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit (1-X).det) : forward X * (1-X) = 1+X := by
  rw [forward, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ha, Matrix.mul_one]

theorem denominator_mul_forward {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit (1-X).det) : (1-X) * forward X = 1+X := by
  rw [forward, ← Matrix.mul_assoc, (one_sub_commute_one_add X).eq,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha, Matrix.mul_one]

theorem forward_transpose {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) : (forward X)ᵀ = (1+X)⁻¹ * (1-X) := by
  rw [forward, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    skew_denominator_transpose X hX, skew_numerator_transpose X hX]

theorem forward_orthogonal {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) (ha : IsUnit (1-X).det) : forward X * (forward X)ᵀ = 1 := by
  have hb : IsUnit (1+X).det := by rw [skew_determinants_equal X hX]; exact ha
  have hii : (1-X)⁻¹ * (1+X)⁻¹ = (1+X)⁻¹ * (1-X)⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using
      (one_sub_commute_one_add X).ringInverse_ringInverse.eq
  rw [forward_transpose X hX, forward]
  calc
    (1+X) * (1-X)⁻¹ * ((1+X)⁻¹ * (1-X)) =
        (1+X) * ((1-X)⁻¹ * (1+X)⁻¹) * (1-X) := by simp only [Matrix.mul_assoc]
    _ = (1+X) * ((1+X)⁻¹ * (1-X)⁻¹) * (1-X) := by rw [hii]
    _ = 1 := by
      rw [← Matrix.mul_assoc (1+X) (1+X)⁻¹, Matrix.mul_nonsing_inv _ hb,
        Matrix.one_mul, Matrix.nonsing_inv_mul _ ha]

theorem forward_det_one {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) (ha : IsUnit (1-X).det) : (forward X).det = 1 := by
  rw [forward, Matrix.det_mul, skew_determinants_equal X hX]
  simpa only [Matrix.det_mul, Matrix.det_one] using
    congrArg Matrix.det (Matrix.mul_nonsing_inv (1-X) ha)

theorem forward_mem_specialOrthogonal {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) (ha : IsUnit (1-X).det) :
    forward X ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mpr (forward_orthogonal X hX ha),
      forward_det_one X hX ha⟩

theorem forward_add_one {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit (1-X).det) : forward X + 1 = (2 : ℂ) • (1-X)⁻¹ := by
  have hsum : (1+X) + (1-X) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [two_smul]
    abel
  calc
    forward X + 1 = (1+X)*(1-X)⁻¹ + (1-X)*(1-X)⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ ha]; rfl
    _ = ((1+X)+(1-X))*(1-X)⁻¹ := (Matrix.add_mul (1+X) (1-X) _).symm
    _ = (2 : ℂ) • (1-X)⁻¹ := by rw [hsum, Matrix.smul_mul, Matrix.one_mul]

theorem forward_sub_one {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit (1-X).det) : forward X - 1 = (2 : ℂ) • (X * (1-X)⁻¹) := by
  have hsub : (1+X) - (1-X) = (2 : ℂ) • X := by rw [two_smul]; abel
  calc
    forward X - 1 = (1+X)*(1-X)⁻¹ - (1-X)*(1-X)⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ ha]; rfl
    _ = ((1+X)-(1-X))*(1-X)⁻¹ := (Matrix.sub_mul (1+X) (1-X) _).symm
    _ = (2 : ℂ) • (X * (1-X)⁻¹) := by rw [hsub, Matrix.smul_mul]

theorem forward_add_one_inv {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit (1-X).det) : (forward X + 1)⁻¹ = (1/2 : ℂ) • (1-X) := by
  apply Matrix.inv_eq_left_inv
  rw [forward_add_one X ha, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ ha, smul_smul]
  norm_num

theorem backward_forward {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit (1-X).det) : backward (forward X) = X := by
  rw [backward, forward_sub_one X ha, forward_add_one_inv X ha, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ha,
    Matrix.mul_one, smul_smul]
  norm_num

theorem forward_eq_twice_inverse {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (ha : IsUnit (1-X).det) : forward X = (2 : ℂ) • (1-X)⁻¹ - 1 :=
  eq_sub_iff_add_eq.mpr (forward_add_one X ha)

theorem forward_hermitian {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.IsHermitian) (ha : IsUnit (1-X).det) : (forward X).IsHermitian := by
  change (forward X)ᴴ = forward X
  rw [forward_eq_twice_inverse X ha]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_one, hX.eq]
  norm_num

end KempfNess.Cayley
