import KempfNess.RationalVariation
import KempfNess.TransferEvaluation

/-!
# The rational variation is the actual off-spectrum transfer derivative

A common denominator, the square of the characteristic polynomial, connects
the rational expression to the analytic resolvent variation. Vanishing at
every off-spectrum parameter is equivalent to vanishing of that rational
matrix, hence to being a gauge tangent at a minimal realization.
-/

namespace KempfNess

open Matrix
open scoped Polynomial

theorem matrix_second_order_denominator {K : Type*} [Field K] {r s : ℕ}
    (d : K) (hd : d ≠ 0) (U V W : Matrix (Fin r) (Fin s) K) :
    d⁻¹ • U + (d⁻¹ * d⁻¹) • V + d⁻¹ • W =
      (d ^ 2)⁻¹ • (d • U + V + d • W) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

namespace Realization

noncomputable def transferVariationNumerator {n m p : ℕ}
    (v w : KempfNess.Realization n m p) : Matrix (Fin p) (Fin m) ℂ[X] :=
  v.A.charpoly • (w.C.map Polynomial.C * v.A.charmatrix.adjugate * v.B.map Polynomial.C) +
    v.C.map Polynomial.C * v.A.charmatrix.adjugate * w.A.map Polynomial.C *
      v.A.charmatrix.adjugate * v.B.map Polynomial.C +
    v.A.charpoly • (v.C.map Polynomial.C * v.A.charmatrix.adjugate * w.B.map Polynomial.C)

theorem transferVariationNumerator_rational_map {n m p : ℕ}
    (v w : KempfNess.Realization n m p) :
    (v.transferVariationNumerator w).map (algebraMap ℂ[X] (RatFunc ℂ)) =
      (@SMul.smul (RatFunc ℂ) (Matrix (Fin p) (Fin m) (RatFunc ℂ))
        (@Matrix.smul (Fin p) (Fin m) (RatFunc ℂ) (RatFunc ℂ) (Mul.toSMul _))
        (algebraMap ℂ[X] (RatFunc ℂ) v.A.charpoly)
        (w.C.map RatFunc.C * (rationalPencil v.A).adjugate * v.B.map RatFunc.C)) +
      v.C.map RatFunc.C * (rationalPencil v.A).adjugate * w.A.map RatFunc.C *
        (rationalPencil v.A).adjugate * v.B.map RatFunc.C +
      (@SMul.smul (RatFunc ℂ) (Matrix (Fin p) (Fin m) (RatFunc ℂ))
        (@Matrix.smul (Fin p) (Fin m) (RatFunc ℂ) (RatFunc ℂ) (Mul.toSMul _))
        (algebraMap ℂ[X] (RatFunc ℂ) v.A.charpoly)
        (v.C.map RatFunc.C * (rationalPencil v.A).adjugate * w.B.map RatFunc.C)) := by
  have ha : v.A.charmatrix.adjugate.map (algebraMap ℂ[X] (RatFunc ℂ)) =
      (rationalPencil v.A).adjugate := by
    rw [rationalPencil_eq_charmatrix_map]
    exact (algebraMap ℂ[X] (RatFunc ℂ)).map_adjugate v.A.charmatrix
  simp only [transferVariationNumerator,
    Matrix.map_add (algebraMap ℂ[X] (RatFunc ℂ)) (map_add _), matrix_map_smul,
    Matrix.map_mul, ha]
  rfl

theorem transferVariationNumerator_eval {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (z : ℂ) :
    (v.transferVariationNumerator w).map (Polynomial.evalRingHom z) =
      v.A.charpoly.eval z •
        (w.C * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).adjugate * v.B) +
      v.C * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).adjugate * w.A *
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).adjugate * v.B +
      v.A.charpoly.eval z •
        (v.C * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).adjugate * w.B) := by
  have ha : v.A.charmatrix.adjugate.map (Polynomial.evalRingHom z) =
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).adjugate := by
    rw [← charmatrix_eval]
    exact (Polynomial.evalRingHom z).map_adjugate v.A.charmatrix
  have hc : ∀ {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℂ),
      (M.map Polynomial.C).map (Polynomial.evalRingHom z) = M := by
    intro r s M
    ext i j
    simp
  simp only [transferVariationNumerator,
    Matrix.map_add (Polynomial.evalRingHom z) (map_add _), matrix_map_smul,
    Matrix.map_mul, ha, hc]
  rfl

theorem rationalTransferVariation_entry_fraction {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (i : Fin p) (j : Fin m) :
    v.rationalTransferVariation w i j =
      algebraMap ℂ[X] (RatFunc ℂ) (v.transferVariationNumerator w i j) /
        algebraMap ℂ[X] (RatFunc ℂ) (v.A.charpoly ^ 2) := by
  have hd : algebraMap ℂ[X] (RatFunc ℂ) v.A.charpoly ≠ 0 := by
    rw [← rationalPencil_det_charpoly]
    exact (rationalPencil_det_isUnit v.A).ne_zero
  simp only [rationalTransferVariation, Matrix.inv_def, Ring.inverse_eq_inv,
    rationalPencil_det_charpoly, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [matrix_second_order_denominator _ hd]
  have hn := congrArg (fun M : Matrix (Fin p) (Fin m) (RatFunc ℂ) => M i j)
    (transferVariationNumerator_rational_map v w)
  change algebraMap ℂ[X] (RatFunc ℂ) (v.transferVariationNumerator w i j) =
    algebraMap ℂ[X] (RatFunc ℂ) v.A.charpoly *
        (w.C.map RatFunc.C * (rationalPencil v.A).adjugate * v.B.map RatFunc.C) i j +
      (v.C.map RatFunc.C * (rationalPencil v.A).adjugate * w.A.map RatFunc.C *
        (rationalPencil v.A).adjugate * v.B.map RatFunc.C) i j +
      algebraMap ℂ[X] (RatFunc ℂ) v.A.charpoly *
        (v.C.map RatFunc.C * (rationalPencil v.A).adjugate * w.B.map RatFunc.C) i j at hn
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [← hn, map_pow, div_eq_mul_inv, mul_comm]

theorem transferVariation_entry_fraction {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (z : ℂ) (hz : v.OffSpectrum z)
    (i : Fin p) (j : Fin m) :
    v.transferVariation w (v.resolvent z) i j =
      (v.transferVariationNumerator w i j).eval z / (v.A.charpoly.eval z) ^ 2 := by
  have hd : v.A.charpoly.eval z ≠ 0 := by rw [charpoly_eval_pencil]; exact hz
  simp only [transferVariation, resolvent, Matrix.inv_def, Ring.inverse_eq_inv,
    ← charpoly_eval_pencil, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [matrix_second_order_denominator _ hd, ← transferVariationNumerator_eval]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Polynomial.coe_evalRingHom,
    div_eq_mul_inv, mul_comm]

theorem rationalTransferVariation_eval {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (z : ℂ) (hz : v.OffSpectrum z) :
    (v.rationalTransferVariation w).map (RatFunc.eval (RingHom.id ℂ) z) =
      v.transferVariation w (v.resolvent z) := by
  have hd : v.A.charpoly.eval z ≠ 0 := by rw [charpoly_eval_pencil]; exact hz
  have hd2 : (v.A.charpoly ^ 2).eval z ≠ 0 := by
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ hd
  ext i j : 2
  change RatFunc.eval (RingHom.id ℂ) z (v.rationalTransferVariation w i j) = _
  rw [rationalTransferVariation_entry_fraction, rational_fraction_eval _ _ z hd2,
    transferVariation_entry_fraction v w z hz, Polynomial.eval_pow]

theorem rationalTransferVariation_hasDerivAt_entry {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (w : KempfNess.Realization n m p)
    (t : ℝ) (z : ℂ) (hz : (v t).OffSpectrum z)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (w.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (w.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (w.C i j) t)
    (i : Fin p) (j : Fin m) :
    HasDerivAt (fun s => (v s).transfer z i j)
      (RatFunc.eval (RingHom.id ℂ) z ((v t).rationalTransferVariation w i j)) t := by
  have he := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M i j)
    (rationalTransferVariation_eval (v t) w z hz)
  change RatFunc.eval (RingHom.id ℂ) z ((v t).rationalTransferVariation w i j) =
    (v t).transferVariation w ((v t).resolvent z) i j at he
  rw [he]
  exact transfer_hasDerivAt_entry v w t z hz hA hB hC i j

theorem rationalTransferVariation_zero_iff_pointwise {n m p : ℕ}
    (v w : KempfNess.Realization n m p) :
    v.rationalTransferVariation w = 0 ↔
      ∀ z : ℂ, v.OffSpectrum z → v.transferVariation w (v.resolvent z) = 0 := by
  constructor
  · intro h z hz
    rw [← rationalTransferVariation_eval v w z hz, h]
    exact Matrix.map_zero _ (by simp)
  · intro h
    ext i j : 2
    have hp : v.transferVariationNumerator w i j * v.A.charpoly = 0 := by
      apply Polynomial.funext
      intro z
      by_cases hz : v.A.charpoly.eval z = 0
      · simp [Polynomial.eval_mul, hz]
      · have hs : v.OffSpectrum z := by
          change (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).det ≠ 0
          rwa [← charpoly_eval_pencil]
        have he := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M i j) (h z hs)
        change v.transferVariation w (v.resolvent z) i j = 0 at he
        rw [transferVariation_entry_fraction v w z hs] at he
        have hn := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero 2 hz)
        simp [Polynomial.eval_mul, hn]
    have hn := (mul_eq_zero.mp hp).resolve_right v.A.charpoly_monic.ne_zero
    rw [rationalTransferVariation_entry_fraction, hn, map_zero, zero_div, Matrix.zero_apply]

theorem transferVariation_zero_iff_existsUnique_tangent {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal) :
    (∀ z : ℂ, v.OffSpectrum z → v.transferVariation w (v.resolvent z) = 0) ↔
      ∃! X, v.orbitTangent X = w := by
  rw [← rationalTransferVariation_zero_iff_pointwise,
    rationalTransferVariation_zero_iff_existsUnique_tangent v w hv]

end Realization
end KempfNess
