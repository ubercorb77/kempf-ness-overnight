import KempfNess.Unitary
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive polar gauge

The positive factor is constructed from the positive square root of the gauge
Gram matrix. The unitary factor and its energy identity are proved explicitly.
-/

namespace KempfNess

open Matrix
open scoped ComplexOrder

theorem gauge_gram_posDef {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  apply Matrix.PosDef.conjTranspose_mul_self
  intro x y h
  have hi := congrArg (fun z => (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using hi

noncomputable def positiveGauge {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (gauge_gram_posDef g).posDef_sqrt.isUnit.unit

theorem positiveGauge_val {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (positiveGauge g : Matrix (Fin n) (Fin n) ℂ) =
      (gauge_gram_posDef g).posSemidef.sqrt :=
  (gauge_gram_posDef g).posDef_sqrt.isUnit.unit_spec

theorem positiveGauge_posDef {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (positiveGauge g : Matrix (Fin n) (Fin n) ℂ).PosDef := by
  rw [positiveGauge_val]
  exact (gauge_gram_posDef g).posDef_sqrt

theorem positiveGauge_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (positiveGauge g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (positiveGauge g : Matrix (Fin n) (Fin n) ℂ) =
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) := by
  rw [(positiveGauge_posDef g).isHermitian.eq, positiveGauge_val]
  exact (gauge_gram_posDef g).posSemidef.sqrt_mul_self

theorem unitary_of_same_gram {n : ℕ} (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hgram : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) =
      (h : Matrix (Fin n) (Fin n) ℂ)ᴴ * (h : Matrix (Fin n) (Fin n) ℂ)) :
    (↑(g * h⁻¹) : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(g * h⁻¹)⁻¹ := by
  have hH : (↑h⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (h : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  have hU : (↑(g * h⁻¹) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (↑(g * h⁻¹) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simp only [Units.val_mul, Matrix.conjTranspose_mul]
    calc
      _ = (↑h⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) *
            (↑h⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hgram, ← Matrix.mul_assoc, hH, Matrix.one_mul, Units.mul_inv]
  have he := congrArg (fun M => M *
    (↑(g * h⁻¹)⁻¹ : Matrix (Fin n) (Fin n) ℂ)) hU
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.one_mul] using he

theorem gram_eq_of_unitary_quotient {n : ℕ} (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑(g * h⁻¹) : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(g * h⁻¹)⁻¹) :
    (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) =
      (h : Matrix (Fin n) (Fin n) ℂ)ᴴ * (h : Matrix (Fin n) (Fin n) ℂ) := by
  calc
    _ = (((↑(g * h⁻¹) : Matrix (Fin n) (Fin n) ℂ) *
          (h : Matrix (Fin n) (Fin n) ℂ))ᴴ) *
        ((↑(g * h⁻¹) : Matrix (Fin n) (Fin n) ℂ) *
          (h : Matrix (Fin n) (Fin n) ℂ)) := by
      simp only [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
    _ = _ := by
      rw [Matrix.conjTranspose_mul, hu]
      simp only [Matrix.mul_assoc,
        ← Matrix.mul_assoc (↑(g * h⁻¹)⁻¹ : Matrix (Fin n) (Fin n) ℂ)
          (↑(g * h⁻¹) : Matrix (Fin n) (Fin n) ℂ), Units.inv_mul, Matrix.one_mul]

theorem positive_gauges_eq_of_same_gram {n : ℕ}
    (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ).PosDef)
    (hh : (h : Matrix (Fin n) (Fin n) ℂ).PosDef)
    (hgram : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) =
      (h : Matrix (Fin n) (Fin n) ℂ)ᴴ * (h : Matrix (Fin n) (Fin n) ℂ)) : g = h := by
  apply Units.ext
  apply hg.posSemidef.eq_of_sq_eq_sq hh.posSemidef
  simpa only [pow_two, hg.isHermitian.eq, hh.isHermitian.eq] using hgram

theorem positiveGauge_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Realization.gauge (positiveGauge g) v).energy = (Realization.gauge g v).energy := by
  have hu := unitary_of_same_gram g (positiveGauge g) (positiveGauge_gram g).symm
  have he := Realization.energy_gauge_unitary (Realization.gauge (positiveGauge g) v)
    (g * (positiveGauge g)⁻¹) hu
  rw [← Realization.gauge_mul] at he
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using he.symm

end KempfNess
