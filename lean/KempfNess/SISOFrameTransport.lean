import KempfNess.SISOFrameGauge

/-! The actual orbit and coordinate frame transports equivariantly, preserving the full determinant identity. -/

namespace KempfNess.SISOFrame

open Matrix Realization

def flatLiftMatrix {n : ℕ} {ι : Type*} (w : ι → KempfNess.Realization n 1 1) :
    Matrix (Index n) ι ℂ := fun a i => flatVector (w i) a

noncomputable def flatOrbitMatrix {n : ℕ} (v : KempfNess.Realization n 1 1) :
    Matrix (Index n) (StateIndex n) ℂ :=
  v.orbitMatrix.submatrix (rowEquiv n).symm id

theorem flatLiftMatrix_gauge {n : ℕ} {ι : Type*}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (w : ι → KempfNess.Realization n 1 1) :
    ambientMatrix g * flatLiftMatrix w = flatLiftMatrix (fun i => gauge g (w i)) := by
  ext a i
  exact congrFun (ambientMatrix_flatVector g (w i)) a

theorem flatOrbitMatrix_mulVec {n : ℕ} (v : KempfNess.Realization n 1 1)
    (x : StateIndex n → ℂ) :
    flatOrbitMatrix v *ᵥ x = flatVector (v.orbitTangent (stateMatrix x)) := by
  funext a
  exact congrFun (orbitMatrix_mulVec v x) ((rowEquiv n).symm a)

theorem flatOrbitMatrix_gauge {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (v : KempfNess.Realization n 1 1) :
    flatOrbitMatrix (gauge g v) = ambientMatrix g * flatOrbitMatrix v * adjointMatrix g⁻¹ := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change flatOrbitMatrix (gauge g v) *ᵥ x =
    (ambientMatrix g * flatOrbitMatrix v * adjointMatrix g⁻¹) *ᵥ x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hx : adjointMatrix g⁻¹ *ᵥ x = stateVector (conjugate g⁻¹ (stateMatrix x)) :=
    adjointMatrix_mulVec g⁻¹ (stateMatrix x)
  rw [hx, flatOrbitMatrix_mulVec, flatOrbitMatrix_mulVec, stateMatrix_stateVector,
    ambientMatrix_flatVector]
  apply congrArg flatVector
  simpa only [GramNormal.conjugate_cancel_inverse] using
    orbitTangent_gauge v g (conjugate g⁻¹ (stateMatrix x))

noncomputable def totalFrame {n : ℕ} {ι : Type*}
    (v : KempfNess.Realization n 1 1) (w : ι → KempfNess.Realization n 1 1) :
    Matrix (Index n) (StateIndex n ⊕ ι) ℂ :=
  Matrix.fromCols (flatOrbitMatrix v) (flatLiftMatrix w)

theorem totalFrame_native {n : ℕ} {ι : Type*}
    (v : KempfNess.Realization n 1 1) (w : ι → KempfNess.Realization n 1 1) :
    totalFrame v w = (Matrix.fromCols v.orbitMatrix (liftMatrix w)).submatrix
      (rowEquiv n).symm id := by
  ext a i
  rcases i with i | i <;> rfl

theorem totalFrame_canonical {n : ℕ} (l r : Fin n → ℂ) :
    totalFrame (SISOGram.canonical l r) lifts = frame l r := totalFrame_native _ _

theorem totalFrame_gauge {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (v : KempfNess.Realization n 1 1) (w : ι → KempfNess.Realization n 1 1) :
    totalFrame (gauge g v) (fun i => gauge g (w i)) =
      ambientMatrix g * totalFrame v w * Matrix.fromBlocks (adjointMatrix g⁻¹) 0 0 1 := by
  simp only [totalFrame, flatOrbitMatrix_gauge, ← flatLiftMatrix_gauge,
    Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]

theorem totalFrame_det_gauge {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (v : KempfNess.Realization n 1 1) (w : (Fin n ⊕ Fin n) → KempfNess.Realization n 1 1) :
    (totalFrame (gauge g v) (fun i => gauge g (w i))).det = (totalFrame v w).det := by
  rw [totalFrame_gauge, Matrix.det_mul, Matrix.det_mul, ambientMatrix_det,
    Matrix.det_fromBlocks_zero₁₂, adjointMatrix_det, Matrix.det_one]
  simp

theorem gauged_frame_gram_det {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) :
    ((Matrix.fromCols (gauge g (SISOGram.canonical l r)).orbitMatrix
      (liftMatrix (fun i => gauge g (lifts i))))ᴴ *
      Matrix.fromCols (gauge g (SISOGram.canonical l r)).orbitMatrix
        (liftMatrix (fun i => gauge g (lifts i)))).det =
      ((‖(Matrix.vandermonde l).det‖ ^ 4 : ℝ) : ℂ) := by
  have hgram : (totalFrame (gauge g (SISOGram.canonical l r)) (fun i => gauge g (lifts i)))ᴴ *
      totalFrame (gauge g (SISOGram.canonical l r)) (fun i => gauge g (lifts i)) =
      (Matrix.fromCols (gauge g (SISOGram.canonical l r)).orbitMatrix
        (liftMatrix (fun i => gauge g (lifts i))))ᴴ *
        Matrix.fromCols (gauge g (SISOGram.canonical l r)).orbitMatrix
          (liftMatrix (fun i => gauge g (lifts i))) := by
    rw [totalFrame_native, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rfl
  rw [← hgram, Matrix.det_mul, Matrix.det_conjTranspose, totalFrame_det_gauge,
    totalFrame_canonical, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, frame_det_norm]
  norm_num [← pow_mul]

theorem gauged_horizontal_determinant {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hc : (gauge g (SISOGram.canonical l r)).Controllable) :
    ((gauge g (SISOGram.canonical l r)).orbitMatrixᴴ *
      (gauge g (SISOGram.canonical l r)).orbitMatrix).det *
      ((liftMatrix (fun i => (gauge g (SISOGram.canonical l r)).horizontalProjection hc
        (gauge g (lifts i))))ᴴ *
        liftMatrix (fun i => (gauge g (SISOGram.canonical l r)).horizontalProjection hc
          (gauge g (lifts i)))).det =
      ((‖(Matrix.vandermonde l).det‖ ^ 4 : ℝ) : ℂ) := by
  rw [← FrameDeterminant.realization_frame_gram_det]
  exact gauged_frame_gram_det g l r

end KempfNess.SISOFrame
