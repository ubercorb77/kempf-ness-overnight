import KempfNess.RationalTransfer
import KempfNess.TransferCalculus

/-!
# Evaluation of the rational transfer matrix off the spectrum

The common denominator is the characteristic polynomial. Evaluation is proved
only where that denominator is nonzero, so cancellation at a removable pole
cannot silently change the meaning of a matrix resolvent.
-/

namespace KempfNess

open Matrix
open scoped Polynomial

theorem rational_fraction_eval (p q : ℂ[X]) (z : ℂ) (hq : q.eval z ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) z
      (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
        p.eval z / q.eval z := by
  let r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hd : r.denom.eval z ≠ 0 := by
    intro h
    obtain ⟨s, hs⟩ := RatFunc.denom_div_dvd p q
    apply hq
    rw [hs, Polynomial.eval_mul]
    change r.denom.eval z * s.eval z = 0
    rw [h, zero_mul]
  have he : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have hev := congrArg (Polynomial.eval z) he
  simp only [Polynomial.eval_mul] at hev
  change r.num.eval z / r.denom.eval z = p.eval z / q.eval z
  exact (div_eq_div_iff hd hq).mpr hev

theorem rationalPencil_det_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (rationalPencil A).det = algebraMap ℂ[X] (RatFunc ℂ) A.charpoly := by
  rw [rationalPencil_eq_charmatrix_map]
  exact ((algebraMap ℂ[X] (RatFunc ℂ)).map_det A.charmatrix).symm

theorem charmatrix_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    A.charmatrix.map (Polynomial.evalRingHom z) = z • (1 : Matrix (Fin n) (Fin n) ℂ) - A := by
  ext i j : 2
  by_cases hij : i = j <;>
    simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.smul_apply,
      smul_eq_mul, hij]

theorem charpoly_eval_pencil {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    A.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]

namespace Realization

noncomputable def transferNumerator {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Matrix (Fin p) (Fin m) ℂ[X] :=
  v.C.map Polynomial.C * v.A.charmatrix.adjugate * v.B.map Polynomial.C

theorem transferNumerator_rational_map {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.transferNumerator.map (algebraMap ℂ[X] (RatFunc ℂ)) =
      v.C.map RatFunc.C * (rationalPencil v.A).adjugate * v.B.map RatFunc.C := by
  have ha : v.A.charmatrix.adjugate.map (algebraMap ℂ[X] (RatFunc ℂ)) =
      (rationalPencil v.A).adjugate := by
    rw [rationalPencil_eq_charmatrix_map]
    exact (algebraMap ℂ[X] (RatFunc ℂ)).map_adjugate v.A.charmatrix
  have hb : (v.B.map Polynomial.C).map (algebraMap ℂ[X] (RatFunc ℂ)) = v.B.map RatFunc.C := rfl
  have hc : (v.C.map Polynomial.C).map (algebraMap ℂ[X] (RatFunc ℂ)) = v.C.map RatFunc.C := rfl
  rw [transferNumerator, Matrix.map_mul, Matrix.map_mul, ha, hb, hc]

theorem rationalTransfer_entry_fraction {n m p : ℕ} (v : KempfNess.Realization n m p)
    (i : Fin p) (j : Fin m) : v.rationalTransfer i j =
      algebraMap ℂ[X] (RatFunc ℂ) (v.transferNumerator i j) /
        algebraMap ℂ[X] (RatFunc ℂ) v.A.charpoly := by
  rw [rationalTransfer, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul,
    ← transferNumerator_rational_map, rationalPencil_det_charpoly]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, div_eq_mul_inv, mul_comm]

theorem transferNumerator_eval {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ) :
    v.transferNumerator.map (Polynomial.evalRingHom z) =
      v.C * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).adjugate * v.B := by
  have ha : v.A.charmatrix.adjugate.map (Polynomial.evalRingHom z) =
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).adjugate := by
    rw [← charmatrix_eval]
    exact (Polynomial.evalRingHom z).map_adjugate v.A.charmatrix
  have hb : (v.B.map Polynomial.C).map (Polynomial.evalRingHom z) = v.B := by
    ext i j
    simp
  have hc : (v.C.map Polynomial.C).map (Polynomial.evalRingHom z) = v.C := by
    ext i j
    simp
  rw [transferNumerator, Matrix.map_mul, Matrix.map_mul, ha, hb, hc]

theorem transfer_entry_fraction {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ)
    (i : Fin p) (j : Fin m) :
    v.transfer z i j = (v.transferNumerator i j).eval z / v.A.charpoly.eval z := by
  rw [transfer, transferAt, resolvent, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.mul_smul, Matrix.smul_mul, ← transferNumerator_eval, ← charpoly_eval_pencil]
  change (v.A.charpoly.eval z)⁻¹ * (v.transferNumerator i j).eval z = _
  rw [div_eq_mul_inv, mul_comm]

theorem rationalTransfer_eval {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ)
    (hz : v.OffSpectrum z) :
    v.rationalTransfer.map (RatFunc.eval (RingHom.id ℂ) z) = v.transfer z := by
  have hq : v.A.charpoly.eval z ≠ 0 := by
    rw [charpoly_eval_pencil]
    exact hz
  apply Matrix.ext
  intro i j
  change RatFunc.eval (RingHom.id ℂ) z (v.rationalTransfer i j) = v.transfer z i j
  rw [rationalTransfer_entry_fraction, rational_fraction_eval _ _ z hq, transfer_entry_fraction]

end Realization
end KempfNess
