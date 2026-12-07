import KempfNess.Gauge
import KempfNess.Energy
import KempfNess.PolarGauge

/-!
Exact Gram-coordinate identities for the original gauge moment and energy.
A positive definite matrix is realized as the Gram matrix of its positive square-root gauge.
-/

namespace KempfNess.Realization

open Matrix
open scoped ComplexOrder

theorem inverse_gauge_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  apply Matrix.inv_eq_right_inv
  calc
    _ = (g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (((g : Matrix (Fin n) (Fin n) ℂ) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) *
          (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [Units.mul_inv, Matrix.one_mul]
    _ = 1 := by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]

theorem gauge_moment_congruence {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (gauge g v).moment * (g : Matrix (Fin n) (Fin n) ℂ) =
      ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.A *
        ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ))⁻¹ * v.Aᴴ *
        ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) -
      v.Aᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.A +
      ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.B * v.Bᴴ *
        ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) - v.Cᴴ * v.C := by
  have hh : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  rw [inverse_gauge_gram]
  simp only [moment, Realization.gauge, conjugate, Matrix.conjTranspose_mul,
    Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (g : Matrix (Fin n) (Fin n) ℂ)ᴴ
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ, hh,
    Units.inv_mul, Matrix.one_mul, Matrix.mul_one]

theorem gauge_moment_zero_iff_gram_equation {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).MomentZero ↔
      ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.A *
        ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ))⁻¹ * v.Aᴴ *
        ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) -
      v.Aᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.A +
      ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.B * v.Bᴴ *
        ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) - v.Cᴴ * v.C = 0 := by
  rw [← gauge_moment_congruence]
  change (gauge g v).moment = 0 ↔ _
  constructor
  · intro h
    simp [h]
  · intro h
    have hh : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    have he := congrArg (fun M => (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * M *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) h
    simpa only [Matrix.mul_assoc,
      ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ
        (g : Matrix (Fin n) (Fin n) ℂ)ᴴ, hh, Units.mul_inv,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul] using he

theorem gauge_energy_gram {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).energy =
      (Matrix.trace (v.Aᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.A *
          ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ))⁻¹) +
       Matrix.trace (v.Bᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.B) +
       Matrix.trace (v.C * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ))⁻¹ * v.Cᴴ)).re := by
  rw [energy_eq_trace, inverse_gauge_gram]
  have hA : Matrix.trace ((gauge g v).Aᴴ * (gauge g v).A) =
      Matrix.trace (v.Aᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.A *
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ)) := by
    calc
      _ = Matrix.trace ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          (v.Aᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.A) *
          (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := by
        simp only [Realization.gauge, conjugate, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
  have hB : Matrix.trace ((gauge g v).Bᴴ * (gauge g v).B) =
      Matrix.trace (v.Bᴴ * ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) * v.B) := by
    simp only [Realization.gauge, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hC : Matrix.trace ((gauge g v).Cᴴ * (gauge g v).C) =
      Matrix.trace (v.C * ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) * v.Cᴴ) := by
    rw [Matrix.trace_mul_comm]
    simp only [Realization.gauge, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hA, hB, hC]

theorem exists_gauge_with_gram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) = G := by
  refine ⟨hG.posDef_sqrt.isUnit.unit, ?_, ?_⟩
  · rw [hG.posDef_sqrt.isUnit.unit_spec]
    exact hG.posDef_sqrt
  · rw [hG.posDef_sqrt.isUnit.unit_spec, hG.posDef_sqrt.isHermitian.eq]
    exact hG.posSemidef.sqrt_mul_self

end KempfNess.Realization
