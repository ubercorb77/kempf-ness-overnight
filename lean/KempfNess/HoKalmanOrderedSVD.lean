import KempfNess.HoKalmanTruncation
import Mathlib.Data.Fin.Tuple.Sort

/-! Unitary extensions and sorting establish full ordered SVD existence and source recovery. -/

namespace KempfNess.HoKalman

open Matrix

theorem unitary_column_extension {N n : ℕ} (hn : n ≤ N)
    (U : Matrix (Fin N) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    ∃ W : Matrix (Fin N) (Fin N) ℂ,
      Wᴴ * W = 1 ∧ ∀ i j, W i (Fin.castLE hn j) = U i j := by
  classical
  let v : Fin N → EuclideanSpace ℂ (Fin N) := fun i =>
    if hi : i.val < n then WithLp.toLp 2 (U.col ⟨i.val, hi⟩) else 0
  let s : Set (Fin N) := {i | i.val < n}
  have hv : Orthonormal ℂ (s.restrict v) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change inner ℂ (v i.val) (v j.val) = _
    dsimp only [v]
    rw [dif_pos (show i.val.val < n from i.property),
      dif_pos (show j.val.val < n from j.property)]
    dsimp only [Matrix.col]
    rw [inner_matrix_col_col U U ⟨i.val.val, i.property⟩ ⟨j.val.val, j.property⟩,
      hU, Matrix.one_apply]
    simp only [Fin.ext_iff, Subtype.ext_iff]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  let W : Matrix (Fin N) (Fin N) ℂ := fun i j => b j i
  refine ⟨W, ?_, ?_⟩
  · ext i j
    rw [← inner_matrix_col_col W W]
    change inner ℂ (b i) (b j) = _
    rw [orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  · intro i j
    have hj : Fin.castLE hn j ∈ s := j.isLt
    change b (Fin.castLE hn j) i = U i j
    rw [hb _ hj]
    simp only [v, Fin.coe_castLE, dif_pos j.isLt, PiLp.toLp_apply, Matrix.col_apply]

theorem orderedSVD_of_factors {N : ℕ} (H U V : Matrix (Fin N) (Fin N) ℂ)
    (s : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hrec : H = U * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ) :
    Nonempty (OrderedSVD H) := by
  classical
  let e := Tuple.sort (fun i => -s i)
  have hanti : Antitone (fun i => s (e i)) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun i => -s i) hij
    change -s (e i) ≤ -s (e j) at h
    linarith
  refine ⟨⟨U.submatrix id e, V.submatrix id e, (fun i => s (e i)),
    (fun i => hs (e i)), hanti, ?_, ?_, ?_⟩⟩
  · rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul Uᴴ U e id e Function.bijective_id, hU,
      Matrix.submatrix_one _ e.injective]
  · rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul Vᴴ V e id e Function.bijective_id, hV,
      Matrix.submatrix_one _ e.injective]
  · rw [Matrix.conjTranspose_submatrix]
    have hd : Matrix.diagonal (fun i => (s (e i) : ℂ)) =
        (Matrix.diagonal (fun i => (s i : ℂ))).submatrix e e :=
      (Matrix.submatrix_diagonal (fun i => (s i : ℂ)) e e.injective).symm
    rw [hd, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
    exact hrec

theorem exists_orderedSVD {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Nonempty (OrderedSVD H) := by
  classical
  obtain ⟨d⟩ := exists_thinSVD H rfl
  have hn : H.rank ≤ N := by simpa using Matrix.rank_le_card_width H
  obtain ⟨U, hU, hUcol⟩ := unitary_column_extension hn d.U d.orthogonal_U
  obtain ⟨V, hV, hVcol⟩ := unitary_column_extension hn d.V d.orthogonal_V
  let s : Fin N → ℝ := fun i => if hi : i.val < H.rank then d.s ⟨i.val, hi⟩ else 0
  have hs : ∀ i, 0 ≤ s i := by
    intro i
    dsimp only [s]
    split_ifs with hi
    · exact le_of_lt (d.positive _)
    · exact le_rfl
  have hrec : H = U * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ := by
    ext i j
    conv_lhs => rw [d.reconstruction]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    calc
      _ = ∑ k : Fin H.rank,
          U i (Fin.castLE hn k) * (s (Fin.castLE hn k) : ℂ) * star (V j (Fin.castLE hn k)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hUcol, hVcol]
        simp only [s, Fin.coe_castLE, dif_pos k.isLt]
      _ = _ := sum_initial_segment hn
        (fun k => U i k * (s k : ℂ) * star (V j k)) (by
          intro k hk
          simp [s, not_lt_of_ge hk])
  exact orderedSVD_of_factors H U V s hs hU hV hrec

theorem source_ordered_exact_rank_recovery {N n : ℕ} (v : Realization n 1 1)
    (h : Fin (2 * (N + 1)) → ℂ) (hdata : ∀ k, h k = v.markov k.val 0 0)
    (hrank : (sourceHankel h 0).rank = n) :
    ∃ d : OrderedSVD (sourceHankel h 0),
      ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        sourceRecover (d.truncate hrank) (sourceHankel h 1) = Realization.gauge g v := by
  obtain ⟨d⟩ := exists_orderedSVD (sourceHankel h 0)
  exact ⟨d, source_ordered_svd_recovery v h hdata d hrank⟩

end KempfNess.HoKalman
