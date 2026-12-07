import KempfNess.EntropySplit

/-! Positivity and the arbitrary-dimensional half-log determinant factorization. The orbit-volume bridge remains separate. -/

namespace KempfNess.EntropySplit

open Matrix Realization SymmetricFrame EntropyTwo

theorem source_hankel_ne_zero {n : ℕ} (v : KempfNess.Realization n 1 1)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i))) :
    (SpectralHankel.square v).det ≠ 0 := by
  rw [SpectralHankel.square_eq_of_rationalTransfer_eq v _
    (SpectralHankel.transfer_eq_canonical v l r hT)]
  exact SpectralHankel.canonical_square_det_ne_zero l r hl hr

theorem source_symmetric_det_pos {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i))) :
    0 < LinearMap.det (compactOperator v hs hmu) := by
  rw [source_symmetric_hankel_determinant v hs hmu l r hl hr hT]
  exact mul_pos (pow_pos (by norm_num) _) (norm_pos_iff.mpr (source_hankel_ne_zero v l r hl hr hT))

theorem source_realSkew_det_pos {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hc : v.Controllable) (hs : v.transpose = v) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i))) :
    0 < LinearMap.det (realSkewOperator v hs hmu) := by
  have hu := skewOrbitOperator_det_pos v hmu hc
  rw [unitary_determinant_split v hs hmu] at hu
  exact (mul_pos_iff_of_pos_right (source_symmetric_det_pos v hs hmu l r hl hr hT)).mp hu

theorem source_log_determinant_split {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hc : v.Controllable) (hs : v.transpose = v) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i))) :
    (1/2:ℝ) * Real.log (LinearMap.det (skewOrbitOperator v hmu)) =
      ((n:ℝ)/2) * Real.log 2 + (1/2:ℝ) * Real.log ‖(SpectralHankel.square v).det‖ +
        (1/2:ℝ) * Real.log (LinearMap.det (realSkewOperator v hs hmu)) := by
  have hH : ‖(SpectralHankel.square v).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (source_hankel_ne_zero v l r hl hr hT)
  have hO : LinearMap.det (realSkewOperator v hs hmu) ≠ 0 :=
    ne_of_gt (source_realSkew_det_pos v hc hs hmu l r hl hr hT)
  have htwo : (2:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [source_determinant_factor v hs hmu l r hl hr hT,
    Real.log_mul (mul_ne_zero htwo hH) hO, Real.log_mul htwo hH, Real.log_pow]
  ring

end KempfNess.EntropySplit
