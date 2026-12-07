import KempfNess.HoKalmanFactor

/-! Positive thin SVD factors, actual square-root inverses, and recovery of all Markov and transfer data. -/

namespace KempfNess.HoKalman

open Matrix

noncomputable def rootDiagonal {n : ℕ} (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => (Real.sqrt (s i) : ℂ)

noncomputable def inverseRootDiagonal {n : ℕ} (s : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => (Real.sqrt (s i) : ℂ)⁻¹

theorem rootDiagonal_square {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    rootDiagonal s * rootDiagonal s = Matrix.diagonal (fun i => (s i : ℂ)) := by
  simp only [rootDiagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  norm_cast
  exact Real.mul_self_sqrt (hs i)

theorem inverseRootDiagonal_mul {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    inverseRootDiagonal s * rootDiagonal s = 1 := by
  have hne : ∀ i, (Real.sqrt (s i) : ℂ) ≠ 0 := by
    intro i
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (hs i))
  simp [rootDiagonal, inverseRootDiagonal, Matrix.diagonal_mul_diagonal, hne]

theorem rootDiagonal_mul_inverse {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    rootDiagonal s * inverseRootDiagonal s = 1 :=
  Matrix.mul_eq_one_comm.mp (inverseRootDiagonal_mul s hs)

structure ThinSVD {a b : Type*} [Fintype a] [Fintype b]
    (H : Matrix a b ℂ) (n : ℕ) where
  U : Matrix a (Fin n) ℂ
  V : Matrix b (Fin n) ℂ
  s : Fin n → ℝ
  positive : ∀ i, 0 < s i
  orthogonal_U : Uᴴ * U = 1
  orthogonal_V : Vᴴ * V = 1
  reconstruction : H = U * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ

noncomputable def svdObservations {a b : Type*} [Fintype a] [Fintype b]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) : Matrix a (Fin n) ℂ :=
  d.U * rootDiagonal d.s

noncomputable def svdReachability {a b : Type*} [Fintype a] [Fintype b]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) : Matrix (Fin n) b ℂ :=
  rootDiagonal d.s * d.Vᴴ

noncomputable def svdLeftInverse {a b : Type*} [Fintype a] [Fintype b]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) : Matrix (Fin n) a ℂ :=
  inverseRootDiagonal d.s * d.Uᴴ

noncomputable def svdRightInverse {a b : Type*} [Fintype a] [Fintype b]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) : Matrix b (Fin n) ℂ :=
  d.V * inverseRootDiagonal d.s

theorem svd_factorization {a b : Type*} [Fintype a] [Fintype b]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) :
    svdObservations d * svdReachability d = H := by
  calc
    _ = d.U * (rootDiagonal d.s * rootDiagonal d.s) * d.Vᴴ := by
      simp only [svdObservations, svdReachability, Matrix.mul_assoc]
    _ = H := by
      rw [rootDiagonal_square d.s (fun i => le_of_lt (d.positive i))]
      exact d.reconstruction.symm

theorem svd_left_inverse {a b : Type*} [Fintype a] [Fintype b]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) :
    svdLeftInverse d * svdObservations d = 1 := by
  calc
    _ = inverseRootDiagonal d.s * (d.Uᴴ * d.U) * rootDiagonal d.s := by
      simp only [svdLeftInverse, svdObservations, Matrix.mul_assoc]
    _ = 1 := by
      rw [d.orthogonal_U, Matrix.mul_one, inverseRootDiagonal_mul d.s d.positive]

theorem svd_right_inverse {a b : Type*} [Fintype a] [Fintype b]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) :
    svdReachability d * svdRightInverse d = 1 := by
  calc
    _ = rootDiagonal d.s * (d.Vᴴ * d.V) * inverseRootDiagonal d.s := by
      simp only [svdReachability, svdRightInverse, Matrix.mul_assoc]
    _ = 1 := by
      rw [d.orthogonal_V, Matrix.mul_one, rootDiagonal_mul_inverse d.s d.positive]

noncomputable def svdRecover {n m p L M : ℕ}
    {H : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ}
    (d : ThinSVD H n)
    (H1 : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ) :
    Realization n m p :=
  recover (svdObservations d) (svdReachability d) H1 (svdLeftInverse d) (svdRightInverse d)

theorem svdRecover_A_entry {n m p L M : ℕ}
    {H : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ}
    (d : ThinSVD H n)
    (H1 : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ)
    (i j : Fin n) :
    (svdRecover d H1).A i j =
      (d.Uᴴ * H1 * d.V) i j / (Real.sqrt (d.s i) : ℂ) / (Real.sqrt (d.s j) : ℂ) := by
  change ((inverseRootDiagonal d.s * d.Uᴴ) * H1 * (d.V * inverseRootDiagonal d.s)) i j = _
  rw [show (inverseRootDiagonal d.s * d.Uᴴ) * H1 * (d.V * inverseRootDiagonal d.s) =
      inverseRootDiagonal d.s * (d.Uᴴ * H1 * d.V) * inverseRootDiagonal d.s by
    simp only [Matrix.mul_assoc]]
  simp only [inverseRootDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
  ring

theorem svdRecover_B_entry {n m p L M : ℕ}
    {H : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ}
    (d : ThinSVD H n)
    (H1 : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ)
    (i : Fin n) (b : Fin m) :
    (svdRecover d H1).B i b = (Real.sqrt (d.s i) : ℂ) * d.Vᴴ i (0, b) := by
  simp only [svdRecover, recover, svdReachability, rootDiagonal, Matrix.diagonal_mul]

theorem svdRecover_C_entry {n m p L M : ℕ}
    {H : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ}
    (d : ThinSVD H n)
    (H1 : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ)
    (a : Fin p) (j : Fin n) :
    (svdRecover d H1).C a j = d.U (0, a) j * (Real.sqrt (d.s j) : ℂ) := by
  simp only [svdRecover, recover, svdObservations, rootDiagonal, Matrix.mul_diagonal]

theorem svdRecover_gauge {n m p L M : ℕ} (v : Realization n m p)
    (d : ThinSVD (hankel v.markov L M 0) n) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      svdRecover d (hankel v.markov L M 1) = Realization.gauge g v := by
  exact ⟨stateGauge v _ _ _ _ (svd_factorization d) (svd_left_inverse d) (svd_right_inverse d),
    recover_eq_gauge v _ _ _ _ (svd_factorization d) (svd_left_inverse d) (svd_right_inverse d)⟩

theorem svdRecover_markov {n m p L M : ℕ} (v : Realization n m p)
    (d : ThinSVD (hankel v.markov L M 0) n) (k : ℕ) :
    (svdRecover d (hankel v.markov L M 1)).markov k = v.markov k :=
  recover_markov v _ _ _ _ (svd_factorization d) (svd_left_inverse d) (svd_right_inverse d) k

theorem svdRecover_transfer {n m p L M : ℕ} (v : Realization n m p)
    (d : ThinSVD (hankel v.markov L M 0) n) :
    (svdRecover d (hankel v.markov L M 1)).rationalTransfer = v.rationalTransfer :=
  recover_transfer v _ _ _ _ (svd_factorization d) (svd_left_inverse d) (svd_right_inverse d)

theorem svdRecover_minimal {n m p L M : ℕ} (v : Realization n m p)
    (d : ThinSVD (hankel v.markov L M 0) n) (hv : v.Minimal) :
    (svdRecover d (hankel v.markov L M 1)).Minimal := by
  obtain ⟨g, hg⟩ := svdRecover_gauge v d
  rw [hg]
  exact Realization.minimal_gauge v hv g

end KempfNess.HoKalman
