import KempfNess.HoKalmanSVDExistence

/-! Recovery from finite MIMO samples and the actual scalar SISO Hankel indexing. -/

namespace KempfNess.HoKalman

open Matrix

noncomputable def sampleHankel {m p L M : ℕ}
    (h : Fin (L + M + 2) → Matrix (Fin p) (Fin m) ℂ) (s : Fin 2) :
    Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ :=
  fun i j => h ⟨i.1.val + j.1.val + s.val, by
    have hi := i.1.isLt
    have hj := j.1.isLt
    have hs := s.isLt
    omega⟩ i.2 j.2

theorem sampleHankel_eq {n m p L M : ℕ} (v : Realization n m p)
    (h : Fin (L + M + 2) → Matrix (Fin p) (Fin m) ℂ)
    (hdata : ∀ k, h k = v.markov k.val) (s : Fin 2) :
    sampleHankel h s = hankel v.markov L M s.val := by
  ext i j
  simp only [sampleHankel, hdata, hankel]

theorem recover_samples_gauge {n m p L M : ℕ} (v : Realization n m p)
    (h : Fin (L + M + 2) → Matrix (Fin p) (Fin m) ℂ)
    (hdata : ∀ k, h k = v.markov k.val)
    (d : ThinSVD (sampleHankel h 0) n) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      svdRecover d (sampleHankel h 1) = Realization.gauge g v := by
  have hfac : svdObservations d * svdReachability d = hankel v.markov L M 0 :=
    (svd_factorization d).trans (sampleHankel_eq v h hdata 0)
  rw [sampleHankel_eq v h hdata 1]
  exact ⟨stateGauge v _ _ _ _ hfac (svd_left_inverse d) (svd_right_inverse d),
    recover_eq_gauge v _ _ _ _ hfac (svd_left_inverse d) (svd_right_inverse d)⟩

theorem recover_samples_transfer {n m p L M : ℕ} (v : Realization n m p)
    (h : Fin (L + M + 2) → Matrix (Fin p) (Fin m) ℂ)
    (hdata : ∀ k, h k = v.markov k.val)
    (d : ThinSVD (sampleHankel h 0) n) :
    (svdRecover d (sampleHankel h 1)).rationalTransfer = v.rationalTransfer := by
  obtain ⟨g, hg⟩ := recover_samples_gauge v h hdata d
  rw [hg, Realization.rationalTransfer_gauge]

theorem recover_samples_markov {n m p L M : ℕ} (v : Realization n m p)
    (h : Fin (L + M + 2) → Matrix (Fin p) (Fin m) ℂ)
    (hdata : ∀ k, h k = v.markov k.val)
    (d : ThinSVD (sampleHankel h 0) n) (k : ℕ) :
    (svdRecover d (sampleHankel h 1)).markov k = v.markov k := by
  obtain ⟨g, hg⟩ := recover_samples_gauge v h hdata d
  rw [hg, Realization.markov_gauge]

theorem exact_rank_sample_recovery {n m p L M : ℕ} (v : Realization n m p)
    (h : Fin (L + M + 2) → Matrix (Fin p) (Fin m) ℂ)
    (hdata : ∀ k, h k = v.markov k.val) (hrank : (sampleHankel h 0).rank = n) :
    ∃ d : ThinSVD (sampleHankel h 0) n,
      ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        svdRecover d (sampleHankel h 1) = Realization.gauge g v := by
  obtain ⟨d⟩ := exists_thinSVD (sampleHankel h 0) hrank
  exact ⟨d, recover_samples_gauge v h hdata d⟩

noncomputable def ThinSVD.reindex {a b c e : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) (ea : c ≃ a) (eb : e ≃ b) :
    ThinSVD (H.submatrix ea eb) n where
  U := d.U.submatrix ea id
  V := d.V.submatrix eb id
  s := d.s
  positive := d.positive
  orthogonal_U := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, d.orthogonal_U,
      Matrix.submatrix_id_id]
  orthogonal_V := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, d.orthogonal_V,
      Matrix.submatrix_id_id]
  reconstruction := by
    conv_lhs => rw [d.reconstruction]
    rw [Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul _ _ ea id eb Function.bijective_id,
      Matrix.submatrix_mul _ _ ea id id Function.bijective_id,
      Matrix.submatrix_id_id]

theorem svdObservations_reindex {a b c e : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) (ea : c ≃ a) (eb : e ≃ b) :
    svdObservations (d.reindex ea eb) = (svdObservations d).submatrix ea id := by
  simp only [svdObservations, ThinSVD.reindex]
  rw [Matrix.submatrix_mul _ _ ea id id Function.bijective_id,
    Matrix.submatrix_id_id]

theorem svdReachability_reindex {a b c e : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) (ea : c ≃ a) (eb : e ≃ b) :
    svdReachability (d.reindex ea eb) = (svdReachability d).submatrix id eb := by
  simp only [svdReachability, ThinSVD.reindex, Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul _ _ id id eb Function.bijective_id,
    Matrix.submatrix_id_id]

theorem svdLeftInverse_reindex {a b c e : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) (ea : c ≃ a) (eb : e ≃ b) :
    svdLeftInverse (d.reindex ea eb) = (svdLeftInverse d).submatrix id ea := by
  simp only [svdLeftInverse, ThinSVD.reindex, Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul _ _ id id ea Function.bijective_id,
    Matrix.submatrix_id_id]

theorem svdRightInverse_reindex {a b c e : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) (ea : c ≃ a) (eb : e ≃ b) :
    svdRightInverse (d.reindex ea eb) = (svdRightInverse d).submatrix eb id := by
  simp only [svdRightInverse, ThinSVD.reindex]
  rw [Matrix.submatrix_mul _ _ eb id id Function.bijective_id,
    Matrix.submatrix_id_id]

noncomputable def sourceHankel {N : ℕ} (h : Fin (2 * (N + 1)) → ℂ) (s : Fin 2) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j => h ⟨i.val + j.val + s.val, by
    have hi := i.isLt
    have hj := j.isLt
    have hs := s.isLt
    omega⟩

noncomputable def sourceRecover {N n : ℕ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (d : ThinSVD H n)
    (H1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : Realization n 1 1 :=
  ⟨svdLeftInverse d * H1 * svdRightInverse d,
    (fun i _ => svdReachability d i 0), (fun _ j => svdObservations d 0 j)⟩

theorem sourceRecover_block {N n : ℕ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (d : ThinSVD H n)
    (H1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    sourceRecover d H1 = svdRecover
      (d.reindex (Equiv.prodUnique (Fin (N + 1)) (Fin 1))
        (Equiv.prodUnique (Fin (N + 1)) (Fin 1)))
      (H1.submatrix (Equiv.prodUnique (Fin (N + 1)) (Fin 1))
        (Equiv.prodUnique (Fin (N + 1)) (Fin 1))) := by
  unfold sourceRecover svdRecover recover
  rw [svdLeftInverse_reindex, svdRightInverse_reindex,
    svdObservations_reindex, svdReachability_reindex]
  simp only [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.submatrix_apply, Equiv.prodUnique_apply, id_eq]

theorem sourceHankel_block {N n : ℕ} (v : Realization n 1 1)
    (h : Fin (2 * (N + 1)) → ℂ) (hdata : ∀ k, h k = v.markov k.val 0 0)
    (s : Fin 2) :
    (sourceHankel h s).submatrix (Equiv.prodUnique (Fin (N + 1)) (Fin 1))
      (Equiv.prodUnique (Fin (N + 1)) (Fin 1)) = hankel v.markov N N s.val := by
  ext i j
  have hi : i.2 = (0 : Fin 1) := Subsingleton.elim _ _
  have hj : j.2 = (0 : Fin 1) := Subsingleton.elim _ _
  simp only [Matrix.submatrix_apply, Equiv.prodUnique_apply, sourceHankel, hdata, hankel, hi, hj]

theorem source_exact_recovery {N n : ℕ} (v : Realization n 1 1)
    (h : Fin (2 * (N + 1)) → ℂ) (hdata : ∀ k, h k = v.markov k.val 0 0)
    (d : ThinSVD (sourceHankel h 0) n) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      sourceRecover d (sourceHankel h 1) = Realization.gauge g v := by
  let e := Equiv.prodUnique (Fin (N + 1)) (Fin 1)
  let b := d.reindex e e
  have hfac : svdObservations b * svdReachability b = hankel v.markov N N 0 :=
    (svd_factorization b).trans (sourceHankel_block v h hdata 0)
  rw [sourceRecover_block, sourceHankel_block v h hdata 1]
  exact ⟨stateGauge v _ _ _ _ hfac (svd_left_inverse b) (svd_right_inverse b),
    recover_eq_gauge v _ _ _ _ hfac (svd_left_inverse b) (svd_right_inverse b)⟩

theorem source_exact_rank_recovery {N n : ℕ} (v : Realization n 1 1)
    (h : Fin (2 * (N + 1)) → ℂ) (hdata : ∀ k, h k = v.markov k.val 0 0)
    (hrank : (sourceHankel h 0).rank = n) :
    ∃ d : ThinSVD (sourceHankel h 0) n,
      ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        sourceRecover d (sourceHankel h 1) = Realization.gauge g v := by
  obtain ⟨d⟩ := exists_thinSVD (sourceHankel h 0) hrank
  exact ⟨d, source_exact_recovery v h hdata d⟩

end KempfNess.HoKalman
