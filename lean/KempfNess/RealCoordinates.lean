import KempfNess.HermitianSpectrum

/-!
# Orthogonal action on symmetric real coordinates

The formulas below connect the actual complex gauge action to the real state
and port matrices, and diagonalize the actual Hermitian part.
-/

namespace KempfNess

open Matrix

@[simp] theorem realSymmetricSystem_A_re {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin m) ℝ) :
    (realSymmetricSystem X Y U V).A.map Complex.re = X := by
  ext i j
  simp [realSymmetricSystem, complexify]

@[simp] theorem realSymmetricSystem_A_im {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin m) ℝ) :
    (realSymmetricSystem X Y U V).A.map Complex.im = Y := by
  ext i j
  simp [realSymmetricSystem, complexify]

@[simp] theorem realSymmetricSystem_B_re {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin m) ℝ) :
    (realSymmetricSystem X Y U V).B.map Complex.re = U := by
  ext i j
  simp [realSymmetricSystem, complexify]

@[simp] theorem realSymmetricSystem_B_im {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin m) ℝ) :
    (realSymmetricSystem X Y U V).B.map Complex.im = V := by
  ext i j
  simp [realSymmetricSystem, complexify]

theorem realSymmetricSystem_injective {n m : ℕ}
    (X Y X' Y' : Matrix (Fin n) (Fin n) ℝ)
    (U V U' V' : Matrix (Fin n) (Fin m) ℝ)
    (h : realSymmetricSystem X Y U V = realSymmetricSystem X' Y' U' V') :
    X = X' ∧ Y = Y' ∧ U = U' ∧ V = V' := by
  exact ⟨by simpa using congrArg (fun w => w.A.map Complex.re) h,
    by simpa using congrArg (fun w => w.A.map Complex.im) h,
    by simpa using congrArg (fun w => w.B.map Complex.re) h,
    by simpa using congrArg (fun w => w.B.map Complex.im) h⟩

theorem realSymmetricSystem_orthogonal_gauge {n m : ℕ}
    (O : Matrix.orthogonalGroup (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin m) ℝ) :
    Realization.gauge (realOrthogonalGauge O) (realSymmetricSystem X Y U V) =
      realSymmetricSystem (O.val * X * O.valᵀ) (O.val * Y * O.valᵀ)
        (O.val * U) (O.val * V) := by
  simp [Realization.gauge, Realization.conjugate, realOrthogonalGauge,
    realSymmetricSystem, complexify_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem hermitianPart_realSymmetricSystem {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin m) ℝ)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    hermitianPart (realSymmetricSystem X Y U V).A = complexify X := by
  have hs := Realization.transpose_fixed_fields _
    (realSymmetricSystem_transpose X Y U V hX hY)
  rw [hermitianPart_symmetric _ hs.1, realSymmetricSystem_A_re]

namespace Realization

theorem symmetric_orthogonal_diagonal_chart {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.transpose = v) :
    ∃ O : Matrix.orthogonalGroup (Fin n) ℝ, ∃ x : Fin n → ℝ,
      ∃ Y : Matrix (Fin n) (Fin n) ℝ, ∃ U V : Matrix (Fin n) (Fin m) ℝ,
        Yᵀ = Y ∧ gauge (realOrthogonalGauge O) v =
          realSymmetricSystem (Matrix.diagonal x) Y U V ∧
        (Function.Injective x ↔ v.SimpleHermitianSpectrum) := by
  let X := v.A.map Complex.re
  let Y := v.A.map Complex.im
  have hparts := symmetric_real_parts_transpose v hv
  have hX : X.IsHermitian := hparts.1
  let O : Matrix.orthogonalGroup (Fin n) ℝ := hX.eigenvectorUnitary⁻¹
  let x := hX.eigenvalues
  have hd : O.val * X * O.valᵀ = Matrix.diagonal x := by
    change (hX.eigenvectorUnitary.val)ᵀ * X * (hX.eigenvectorUnitary.val)ᵀᵀ = _
    rw [Matrix.transpose_transpose]
    exact hX.star_mul_self_mul_eq_diagonal
  let Z := O.val * Y * O.valᵀ
  let U := O.val * (v.B.map Complex.re)
  let V := O.val * (v.B.map Complex.im)
  have hZ : Zᵀ = Z := by
    simp only [Z, Y, Matrix.transpose_mul, Matrix.transpose_transpose, hparts.2,
      Matrix.mul_assoc]
  have he : gauge (realOrthogonalGauge O) v = realSymmetricSystem (Matrix.diagonal x) Z U V := by
    conv_lhs => rw [symmetric_reconstruction v hv]
    rw [realSymmetricSystem_orthogonal_gauge]
    change realSymmetricSystem (O.val * X * O.valᵀ) Z U V = _
    rw [hd]
  refine ⟨O, x, Z, U, V, hZ, he, ?_⟩
  have hs := simpleHermitianSpectrum_gauge_iff v (realOrthogonalGauge O)
    (realOrthogonalGauge_unitary O)
  rw [he] at hs
  change (hermitianPart (realSymmetricSystem (Matrix.diagonal x) Z U V).A).charpoly.Separable ↔
    v.SimpleHermitianSpectrum at hs
  rw [hermitianPart_realSymmetricSystem _ _ _ _ (Matrix.diagonal_transpose x) hZ,
    diagonal_simple_spectrum_iff] at hs
  exact hs

end Realization
end KempfNess
