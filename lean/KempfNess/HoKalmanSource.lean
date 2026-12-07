import KempfNess.HoKalmanSamples

/-! The source column and row slices, entrywise A division, B and C outputs, and exact predictions. -/

namespace KempfNess.HoKalman

open Matrix

theorem sourceHankel_first_column {N : ℕ} (h : Fin (2 * (N + 1)) → ℂ)
    (s : Fin 2) (i : Fin (N + 1)) :
    sourceHankel h s i 0 = h ⟨i.val + s.val, by
      have hi := i.isLt
      have hs := s.isLt
      omega⟩ := rfl

theorem sourceHankel_last_row {N : ℕ} (h : Fin (2 * (N + 1)) → ℂ)
    (s : Fin 2) (j : Fin (N + 1)) :
    sourceHankel h s (Fin.last N) j = h ⟨N + j.val + s.val, by
      have hj := j.isLt
      have hs := s.isLt
      omega⟩ := rfl

theorem sourceRecover_A_entry {N n : ℕ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (d : ThinSVD H n)
    (H1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (i j : Fin n) :
    (sourceRecover d H1).A i j =
      (d.Uᴴ * H1 * d.V) i j / (Real.sqrt (d.s i) : ℂ) / (Real.sqrt (d.s j) : ℂ) := by
  change ((inverseRootDiagonal d.s * d.Uᴴ) * H1 * (d.V * inverseRootDiagonal d.s)) i j = _
  rw [show (inverseRootDiagonal d.s * d.Uᴴ) * H1 * (d.V * inverseRootDiagonal d.s) =
      inverseRootDiagonal d.s * (d.Uᴴ * H1 * d.V) * inverseRootDiagonal d.s by
    simp only [Matrix.mul_assoc]]
  simp only [inverseRootDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
  ring

theorem sourceRecover_B_entry {N n : ℕ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (d : ThinSVD H n)
    (H1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (i : Fin n) :
    (sourceRecover d H1).B i 0 = (Real.sqrt (d.s i) : ℂ) * d.Vᴴ i 0 := by
  simp only [sourceRecover, svdReachability, rootDiagonal, Matrix.diagonal_mul]

theorem sourceRecover_C_entry {N n : ℕ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (d : ThinSVD H n)
    (H1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (j : Fin n) :
    (sourceRecover d H1).C 0 j = d.U 0 j * (Real.sqrt (d.s j) : ℂ) := by
  simp only [sourceRecover, svdObservations, rootDiagonal, Matrix.mul_diagonal]

theorem source_future_markov {N n : ℕ} (v : Realization n 1 1)
    (h : Fin (2 * (N + 1)) → ℂ) (hdata : ∀ k, h k = v.markov k.val 0 0)
    (d : ThinSVD (sourceHankel h 0) n) (k : ℕ) :
    (sourceRecover d (sourceHankel h 1)).markov k = v.markov k := by
  obtain ⟨g, hg⟩ := source_exact_recovery v h hdata d
  rw [hg, Realization.markov_gauge]

theorem source_rational_transfer {N n : ℕ} (v : Realization n 1 1)
    (h : Fin (2 * (N + 1)) → ℂ) (hdata : ∀ k, h k = v.markov k.val 0 0)
    (d : ThinSVD (sourceHankel h 0) n) :
    (sourceRecover d (sourceHankel h 1)).rationalTransfer = v.rationalTransfer := by
  obtain ⟨g, hg⟩ := source_exact_recovery v h hdata d
  rw [hg, Realization.rationalTransfer_gauge]

theorem source_minimal_unique {N n : ℕ} (v : Realization n 1 1) (hv : v.Minimal)
    (h : Fin (2 * (N + 1)) → ℂ) (hdata : ∀ k, h k = v.markov k.val 0 0)
    (d : ThinSVD (sourceHankel h 0) n) :
    (sourceRecover d (sourceHankel h 1)).Minimal ∧
      ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        Realization.gauge g v = sourceRecover d (sourceHankel h 1) := by
  have ht := source_rational_transfer v h hdata d
  exact ⟨Realization.minimal_of_rationalTransfer_eq v _ hv ht.symm,
    Realization.existsUnique_gauge_of_rationalTransfer_eq v _ hv ht.symm⟩

theorem ThinSVD.rank_eq {a b : Type*} [Fintype a] [Fintype b]
    {H : Matrix a b ℂ} {n : ℕ} (d : ThinSVD H n) : H.rank = n := by
  have hinv : svdLeftInverse d * H * svdRightInverse d = 1 := by
    calc
      _ = svdLeftInverse d * (svdObservations d * svdReachability d) * svdRightInverse d := by
        rw [svd_factorization d]
      _ = 1 := by
        rw [← Matrix.mul_assoc (svdLeftInverse d), svd_left_inverse, Matrix.one_mul,
          svd_right_inverse]
  apply le_antisymm
  · calc
      H.rank = (svdObservations d * svdReachability d).rank :=
        congrArg Matrix.rank (svd_factorization d).symm
      _ ≤ (svdObservations d).rank := Matrix.rank_mul_le_left _ _
      _ ≤ n := by simpa using Matrix.rank_le_card_width (svdObservations d)
  · have hh := (Matrix.rank_mul_le_left (svdLeftInverse d * H) (svdRightInverse d)).trans
      (Matrix.rank_mul_le_right (svdLeftInverse d) H)
    simpa only [hinv, Matrix.rank_one, Fintype.card_fin] using hh

end KempfNess.HoKalman
