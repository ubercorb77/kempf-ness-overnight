import KempfNess.SISOFrameCharts
import KempfNess.QuotientHermitian

/-! The full Hermitian coordinate Gram is the intrinsic quotient metric; the normalized gauge covers every realization with the stated transfer. -/

namespace KempfNess.SISOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise ComplexOrder

noncomputable def balancedPoint {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hb : (gauge g (SISOGram.canonical l r)).MomentZero) : BalancedLocus n 1 1 :=
  ⟨(sourcePoint g l r hl hr).val, (sourcePoint g l r hl hr).property, hb⟩

noncomputable def metricGram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  let H := liftMatrix (fun i => (gauge g (SISOGram.canonical l r)).horizontalProjection
    (sourcePoint g l r hl hr).property.1 (gauge g (lifts i)))
  Hᴴ * H

theorem parameterMap_basis {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (i : Fin n ⊕ Fin n) :
    parameterMap g l r hl hr (Pi.single i 1) =
      quotientDerivative (sourcePoint g l r hl hr) (gauge g (lifts i)).coordinates := by
  change quotientDerivative (sourcePoint g l r hl hr) (parameterLift g (Pi.single i 1)) = _
  rw [← family_fderiv g l r, family_fderiv_basis]

theorem native_quotient_metric {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hb : (gauge g (SISOGram.canonical l r)).MomentZero) (i j : Fin n ⊕ Fin n) :
    FrameDeterminant.quotientHermitianPairing (balancedProjection (balancedPoint g l r hl hr hb))
      (parameterMap g l r hl hr (Pi.single i 1))
      (parameterMap g l r hl hr (Pi.single j 1)) = metricGram g l r hl hr i j := by
  rw [parameterMap_basis, parameterMap_basis]
  exact FrameDeterminant.quotient_hermitian_entry (balancedPoint g l r hl hr hb)
    (fun k => gauge g (lifts k)) i j

theorem native_real_quotient_metric {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hb : (gauge g (SISOGram.canonical l r)).MomentZero) (i j : Fin n ⊕ Fin n) :
    quotientMetricForm (balancedProjection (balancedPoint g l r hl hr hb))
      (parameterMap g l r hl hr (Pi.single i 1))
      (parameterMap g l r hl hr (Pi.single j 1)) = (metricGram g l r hl hr i j).re := by
  rw [parameterMap_basis, parameterMap_basis]
  exact FrameDeterminant.quotient_metric_entry (balancedPoint g l r hl hr hb)
    (fun k => gauge g (lifts k)) i j

theorem metricGram_posDef {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    (metricGram g l r hl hr).PosDef := by
  apply Matrix.PosDef.conjTranspose_mul_self
  intro x y hxy
  have he : metricGram g l r hl hr *ᵥ (x - y) = 0 := by
    rw [metricGram, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self,
      Matrix.mulVec_zero]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero
    (horizontal_gram_det_ne_zero g l r hl hr) he)

theorem determinant_product {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ((gauge g (SISOGram.canonical l r)).orbitMatrixᴴ *
      (gauge g (SISOGram.canonical l r)).orbitMatrix).det *
      (metricGram g l r hl hr).det = ((‖(Matrix.vandermonde l).det‖ ^ 4 : ℝ) : ℂ) :=
  gauged_horizontal_determinant g l r (sourcePoint g l r hl hr).property.1

theorem normalized_gauge_coverage {n : ℕ} (v : KempfNess.Realization n 1 1)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (ht : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i))) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ, gauge g (SISOGram.canonical l r) = v := by
  apply existsUnique_gauge_of_rationalTransfer_eq _ v (SISOGram.canonical_minimal l r hl hr)
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  exact (SISOGram.canonical_transfer l r).trans ht.symm

end KempfNess.SISOFrame
