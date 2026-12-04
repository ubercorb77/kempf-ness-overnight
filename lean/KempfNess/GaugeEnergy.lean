import KempfNess.Unitary
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Norm energy as a function of a gauge matrix

`matrixEnergy` is the literal source formula using the nonsingular matrix
inverse. The unit bridge below identifies it with the existing gauge action
whenever that matrix is invertible. No assertion at a singular gauge is used.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def matrixEnergy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (⟨M * v.A * M⁻¹, M * v.B, v.C * M⁻¹⟩ : KempfNess.Realization n m p).energy

theorem matrixEnergy_unit {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : v.matrixEnergy g = (gauge g v).energy := by
  simp only [matrixEnergy, ← Matrix.coe_units_inv, gauge, conjugate]

noncomputable def exponentialGauge {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (Matrix.isUnit_exp ℂ ((t : ℂ) • H)).unit

theorem exponentialGauge_val {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (exponentialGauge H t : Matrix (Fin n) (Fin n) ℂ) =
      NormedSpace.exp ℂ ((t : ℂ) • H) := (Matrix.isUnit_exp ℂ _).unit_spec

theorem exponential_left_rebase {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (H : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    v.matrixEnergy (NormedSpace.exp ℂ ((t : ℂ) • H) *
      (g : Matrix (Fin n) (Fin n) ℂ)) =
    (gauge g v).matrixEnergy (NormedSpace.exp ℂ ((t : ℂ) • H)) := by
  rw [← exponentialGauge_val, ← Units.val_mul, matrixEnergy_unit,
    matrixEnergy_unit, gauge_mul]

end KempfNess.Realization
