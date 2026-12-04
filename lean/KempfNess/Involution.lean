import KempfNess.Gram
import KempfNess.Symmetric

/-!
# The two real summands of the skew-Hermitian Lie algebra

These are the connecting statements for `RESULTS.md` Theorem 3: every
skew-Hermitian matrix splits uniquely into a real skew-symmetric matrix and
`i` times a real symmetric matrix, and the orbit Gram form has no cross term.
-/

namespace KempfNess

open Matrix

def realPart {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    Matrix (Fin n) (Fin m) ℝ := fun i j => (M i j).re

def imagPart {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    Matrix (Fin n) (Fin m) ℝ := fun i j => (M i j).im

@[simp] theorem complexify_neg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    complexify (-M) = -complexify M := by
  ext i j
  simp [complexify]

theorem real_imag_decomposition {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    M = complexify (realPart M) + Complex.I • complexify (imagPart M) := by
  funext i j
  apply Complex.ext <;> simp [complexify, realPart, imagPart, smul_eq_mul]

theorem realPart_skew {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = -X) : (realPart X)ᵀ = -realPart X := by
  ext i j
  have he := congrArg Complex.re (congrFun (congrFun hX i) j)
  simpa [realPart, Matrix.conjTranspose_apply, Complex.star_def] using he

theorem imagPart_symmetric {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = -X) : (imagPart X)ᵀ = imagPart X := by
  ext i j
  have he := congrArg Complex.im (congrFun (congrFun hX i) j)
  simpa [imagPart, Matrix.conjTranspose_apply, Complex.star_def] using he

theorem real_imag_unique {n m : ℕ} (K S K' S' : Matrix (Fin n) (Fin m) ℝ)
    (h : complexify K + Complex.I • complexify S =
      complexify K' + Complex.I • complexify S') : K = K' ∧ S = S' := by
  constructor
  · ext i j
    have he := congrArg Complex.re (congrFun (congrFun h i) j)
    simpa [complexify, smul_eq_mul] using he
  · ext i j
    have he := congrArg Complex.im (congrFun (congrFun h i) j)
    simpa [complexify, smul_eq_mul] using he

theorem skewHermitian_decomposition {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = -X) :
    ∃ K S : Matrix (Fin n) (Fin n) ℝ,
      Kᵀ = -K ∧ Sᵀ = S ∧ X = complexify K + Complex.I • complexify S :=
  ⟨realPart X, imagPart X, realPart_skew X hX, imagPart_symmetric X hX,
    real_imag_decomposition X⟩

theorem real_skew_is_skewHermitian {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = -K) : (complexify K)ᴴ = -complexify K := by
  simp [hK]

theorem imaginary_symmetric_is_skewHermitian {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : Sᵀ = S) : (Complex.I • complexify S)ᴴ = -(Complex.I • complexify S) := by
  simp [Matrix.conjTranspose_smul, Complex.star_def, hS]

theorem realForm_gram_cross_zero {n m : ℕ} (v : Realization n m m)
    (hv : v.transpose = v) (K S : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = -K) (hS : Sᵀ = S) :
    v.gram (complexify K) (Complex.I • complexify S) = 0 := by
  apply Realization.gram_skew_symmetric_zero v hv
  · simp [hK]
  · simp [Matrix.transpose_smul, hS]

theorem realForm_gram_reverse_cross_zero {n m : ℕ} (v : Realization n m m)
    (hv : v.transpose = v) (K S : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = -K) (hS : Sᵀ = S) :
    v.gram (Complex.I • complexify S) (complexify K) = 0 := by
  apply Realization.gram_symmetric_skew_zero v hv
  · simp [Matrix.transpose_smul, hS]
  · simp [hK]

/-- The real Gram matrix representing the restriction of `T* T` has zero cross
entries between the real skew and imaginary symmetric summands. -/
theorem realForm_adjoint_cross_zero {n m : ℕ} (v : Realization n m m)
    (hv : v.transpose = v) (K S : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = -K) (hS : Sᵀ = S) :
    (frobenius (complexify K)
      (v.orbitAdjoint (v.orbitTangent (Complex.I • complexify S)))).re = 0 := by
  rw [← Realization.gram_eq_adjoint_pairing, realForm_gram_cross_zero v hv K S hK hS]
  rfl

end KempfNess
