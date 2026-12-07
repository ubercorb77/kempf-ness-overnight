import KempfNess.SymmetricFrameCompact
import KempfNess.MetricSpectralCalculus
import KempfNess.HankelDeterminant
import KempfNess.SymmetricExistence

/-! The source Vandermonde and Markov Hankel formulas with actual spectral and unitary gauge coverage. -/

namespace KempfNess.SymmetricFrame

open Matrix Realization

theorem diagonalSystem_minimal {n : ℕ} (l psi : Fin n → ℂ)
    (hl : Function.Injective l) (hp : ∀ i, psi i ≠ 0) : (diagonalSystem l psi).Minimal := by
  apply diagonal_minimal_of_nonzero_ports _ l rfl hl
  · intro i
    exact ⟨0, hp i⟩
  · intro i
    exact ⟨0, hp i⟩

theorem diagonalSystem_transfer {n : ℕ} (l psi : Fin n → ℂ) :
    (diagonalSystem l psi).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (psi i ^ 2) / (RatFunc.X - RatFunc.C (l i)) := by
  simpa only [symmetricSpectralFamily, gauge_one] using symmetricSpectralFamily_transfer 1 l psi

theorem symmetric_spectral_coverage {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (l psi : Fin n → ℂ)
    (hl : Function.Injective l) (hp : ∀ i, psi i ≠ 0)
    (hT : (diagonalSystem l psi).rationalTransfer = v.rationalTransfer) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) ∧
      symmetricSpectralFamily g l psi = v := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_gauge_of_rationalTransfer_eq
    (diagonalSystem l psi) v (diagonalSystem_minimal l psi hl hp) hT
  have hc : transposeContragredient g = g := by
    apply huniq
    rw [← diagonalSystem_transpose l psi, ← transpose_gauge, hg, hs]
  have ht : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = ↑g⁻¹ := by
    exact congrArg (fun q : (Matrix (Fin n) (Fin n) ℂ)ˣ =>
      (↑q⁻¹ : Matrix (Fin n) (Fin n) ℂ)) hc
  exact ⟨g, ht, hg⟩

theorem source_symmetric_determinant {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i))) :
    LinearMap.det (compactOperator v hs hmu) =
      (2 : ℝ)^n * (∏ i, ‖r i‖) * ‖(Matrix.vandermonde l).det‖^2 := by
  classical
  choose psi hpsi using (fun i : Fin n => IsAlgClosed.exists_pow_nat_eq (r i) (n := 2) (by decide))
  have hp (i : Fin n) : psi i ≠ 0 := by
    intro hi
    apply hr i
    rw [← hpsi i, hi, zero_pow (by decide)]
  have hdiag : (diagonalSystem l psi).rationalTransfer = v.rationalTransfer := by
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst a
    subst b
    rw [diagonalSystem_transfer, hT]
    simp only [hpsi]
  obtain ⟨g, hg, hgv⟩ := symmetric_spectral_coverage v hs l psi hl hp hdiag
  subst v
  apply Complex.ofReal_injective
  rw [real_complex_restriction_det]
  simpa only [hpsi] using spectral_restricted_determinant g hg l psi

theorem source_symmetric_hankel_determinant {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i))) :
    LinearMap.det (compactOperator v hs hmu) = (2 : ℝ)^n * ‖(SpectralHankel.square v).det‖ := by
  have hdet := congrArg norm (SpectralHankel.source_hankel_determinant v l r hT)
  rw [← Matrix.det_vandermonde] at hdet
  simp only [norm_mul, norm_prod, norm_pow] at hdet
  rw [source_symmetric_determinant v hs hmu l r hl hr hT, hdet]
  ring

theorem balanced_unitary_symmetric_determinant {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.Minimal) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i))) :
    ∃ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (q : Matrix (Fin n) (Fin n) ℂ)ᴴ = (↑q⁻¹ : Matrix (Fin n) (Fin n) ℂ) ∧
      ∃ hs : (gauge q v).transpose = gauge q v,
      ∃ hb : (gauge q v).MomentZero,
        LinearMap.det (compactOperator (gauge q v) hs hb) =
          (2 : ℝ)^n * (∏ i, ‖r i‖) * ‖(Matrix.vandermonde l).det‖^2 ∧
        LinearMap.det (compactOperator (gauge q v) hs hb) =
          (2 : ℝ)^n * ‖(SpectralHankel.square v).det‖ := by
  obtain ⟨q, hq, hs, hb⟩ := reciprocal_balanced_exists_symmetric_unitary_gauge
    v hv hmu (siso_rationalReciprocal v)
  have hqT : (gauge q v).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i)) := by
    rw [rationalTransfer_gauge]
    exact hT
  refine ⟨q, hq, hs, hb, source_symmetric_determinant (gauge q v) hs hb l r hl hr hqT, ?_⟩
  rw [source_symmetric_hankel_determinant (gauge q v) hs hb l r hl hr hqT,
    SpectralHankel.square_gauge]

theorem exists_source_symmetric_determinant {n : ℕ} (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ∃ v : KempfNess.Realization n 1 1, v.Minimal ∧
      v.rationalTransfer 0 0 = (∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i))) ∧
      ∃ hs : v.transpose = v, ∃ hmu : v.MomentZero,
        LinearMap.det (compactOperator v hs hmu) =
          (2 : ℝ)^n * (∏ i, ‖r i‖) * ‖(Matrix.vandermonde l).det‖^2 ∧
        LinearMap.det (compactOperator v hs hmu) =
          (2 : ℝ)^n * ‖(SpectralHankel.square v).det‖ := by
  obtain ⟨v, hv, hT, hmu, hs, _⟩ := siso_exists_symmetric_balanced_minimum
    (SISOGram.canonical l r) (SISOGram.canonical_minimal l r hl hr)
  have he : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i)) := by
    rw [← hT, SISOGram.canonical_transfer]
  exact ⟨v, hv, he, hs, hmu, source_symmetric_determinant v hs hmu l r hl hr he,
    source_symmetric_hankel_determinant v hs hmu l r hl hr he⟩

end KempfNess.SymmetricFrame
