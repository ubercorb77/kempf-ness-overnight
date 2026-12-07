import KempfNess.HoKalmanSamples

/-! Ordered SVD rank counts justify positive retained values and deletion of the zero tail. -/

namespace KempfNess.HoKalman

open Matrix

structure OrderedSVD {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) where
  U : Matrix (Fin N) (Fin N) ℂ
  V : Matrix (Fin N) (Fin N) ℂ
  s : Fin N → ℝ
  nonnegative : ∀ i, 0 ≤ s i
  antitone : Antitone s
  orthogonal_U : Uᴴ * U = 1
  orthogonal_V : Vᴴ * V = 1
  reconstruction : H = U * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ

theorem OrderedSVD.rank_eq_count {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (d : OrderedSVD H) : H.rank = Fintype.card {i // d.s i ≠ 0} := by
  conv_lhs => rw [d.reconstruction]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det d.Vᴴ _
      (Matrix.isUnit_det_of_right_inverse d.orthogonal_V),
    Matrix.rank_mul_eq_right_of_isUnit_det d.U _
      (Matrix.isUnit_det_of_left_inverse d.orthogonal_U),
    Matrix.rank_diagonal]
  simp only [ne_eq, Complex.ofReal_eq_zero]

theorem OrderedSVD.positive_before_rank {N n : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (d : OrderedSVD H) (hrank : H.rank = n)
    (i : Fin N) (hi : i.val < n) : 0 < d.s i := by
  classical
  have hcount : (Finset.univ.filter (fun j => d.s j ≠ 0)).card = n := by
    rw [← Fintype.card_subtype, ← d.rank_eq_count, hrank]
  by_contra h
  have hz : d.s i = 0 := le_antisymm (le_of_not_gt h) (d.nonnegative i)
  have hsubset : Finset.univ.filter (fun j => d.s j ≠ 0) ⊆ Finset.Iio i := by
    intro j hj
    have hjne := (Finset.mem_filter.mp hj).2
    apply Finset.mem_Iio.mpr
    by_contra hji
    have hs := d.antitone (le_of_not_gt hji)
    rw [hz] at hs
    exact hjne (le_antisymm hs (d.nonnegative j))
  have hc := Finset.card_le_card hsubset
  rw [hcount, Fin.card_Iio] at hc
  omega

theorem OrderedSVD.zero_after_rank {N n : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (d : OrderedSVD H) (hrank : H.rank = n)
    (i : Fin N) (hi : n ≤ i.val) : d.s i = 0 := by
  classical
  have hcount : (Finset.univ.filter (fun j => d.s j ≠ 0)).card = n := by
    rw [← Fintype.card_subtype, ← d.rank_eq_count, hrank]
  by_contra hne
  have hpos : 0 < d.s i := lt_of_le_of_ne (d.nonnegative i) (Ne.symm hne)
  have hsubset : Finset.Iic i ⊆ Finset.univ.filter (fun j => d.s j ≠ 0) := by
    intro j hj
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ne_of_gt (hpos.trans_le (d.antitone (Finset.mem_Iic.mp hj)))⟩
  have hc := Finset.card_le_card hsubset
  rw [hcount, Fin.card_Iic] at hc
  omega

theorem sum_initial_segment {N n : ℕ} (hn : n ≤ N) (f : Fin N → ℂ)
    (hz : ∀ i, n ≤ i.val → f i = 0) :
    ∑ i : Fin n, f (Fin.castLE hn i) = ∑ i : Fin N, f i := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.image (Fin.castLE hn), f i := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => Fin.castLE_injective hn h
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      apply hz
      by_contra h
      have hil : i.val < n := lt_of_not_ge h
      apply hi
      exact Finset.mem_image.mpr ⟨⟨i.val, hil⟩, Finset.mem_univ _, by ext; rfl⟩)

theorem OrderedSVD.truncated_reconstruction {N n : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (d : OrderedSVD H) (hrank : H.rank = n)
    (hn : n ≤ N) : H =
      d.U.submatrix id (Fin.castLE hn) *
        Matrix.diagonal (fun i => (d.s (Fin.castLE hn i) : ℂ)) *
        (d.V.submatrix id (Fin.castLE hn))ᴴ := by
  ext i j
  conv_lhs => rw [d.reconstruction]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  symm
  apply sum_initial_segment hn (fun k => d.U i k * (d.s k : ℂ) * star (d.V j k))
  intro k hk
  rw [d.zero_after_rank hrank k hk]
  simp

noncomputable def OrderedSVD.truncate {N n : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (d : OrderedSVD H) (hrank : H.rank = n) :
    ThinSVD H n := by
  have hn : n ≤ N := by simpa [hrank] using Matrix.rank_le_card_width H
  exact {
    U := d.U.submatrix id (Fin.castLE hn)
    V := d.V.submatrix id (Fin.castLE hn)
    s := fun i => d.s (Fin.castLE hn i)
    positive := fun i => d.positive_before_rank hrank _ i.isLt
    orthogonal_U := by
      rw [Matrix.conjTranspose_submatrix,
        ← Matrix.submatrix_mul d.Uᴴ d.U (Fin.castLE hn) id (Fin.castLE hn)
          Function.bijective_id, d.orthogonal_U,
        Matrix.submatrix_one _ (Fin.castLE_injective hn)]
    orthogonal_V := by
      rw [Matrix.conjTranspose_submatrix,
        ← Matrix.submatrix_mul d.Vᴴ d.V (Fin.castLE hn) id (Fin.castLE hn)
          Function.bijective_id, d.orthogonal_V,
        Matrix.submatrix_one _ (Fin.castLE_injective hn)]
    reconstruction := d.truncated_reconstruction hrank hn }

theorem source_ordered_svd_recovery {N n : ℕ} (v : Realization n 1 1)
    (h : Fin (2 * (N + 1)) → ℂ) (hdata : ∀ k, h k = v.markov k.val 0 0)
    (d : OrderedSVD (sourceHankel h 0)) (hrank : (sourceHankel h 0).rank = n) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      sourceRecover (d.truncate hrank) (sourceHankel h 1) = Realization.gauge g v :=
  source_exact_recovery v h hdata (d.truncate hrank)

end KempfNess.HoKalman
