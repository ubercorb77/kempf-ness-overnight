import KempfNess.Energy
import KempfNess.Gauge

/-!
# Unitary invariance of Frobenius energy

A unitary gauge is represented by a matrix unit whose adjoint is its inverse.
The full pairing identity is proved before specializing to the energy.
-/

namespace KempfNess

open Matrix

theorem frobenius_unitary_left {n m : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = (↑g⁻¹))
    (M N : Matrix (Fin n) (Fin m) ℂ) :
    frobenius ((↑g : Matrix (Fin n) (Fin n) ℂ) * M)
      ((↑g : Matrix (Fin n) (Fin n) ℂ) * N) = frobenius M N := by
  rw [frobenius_mul_left, hu, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem frobenius_unitary_right_inverse {n p : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = (↑g⁻¹))
    (M N : Matrix (Fin p) (Fin n) ℂ) :
    frobenius (M * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
      (N * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) = frobenius M N := by
  have hi : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (congrArg Matrix.conjTranspose hu).symm
  rw [frobenius_mul_right, hi, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

namespace Realization

theorem frobenius_gauge_unitary {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = (↑g⁻¹)) :
    (gauge g v).frobenius (gauge g w) = v.frobenius w := by
  simp only [frobenius, gauge, conjugate,
    frobenius_unitary_right_inverse g hu, frobenius_unitary_left g hu]

theorem energy_gauge_unitary {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ = (↑g⁻¹)) :
    (gauge g v).energy = v.energy := by
  simp only [energy, frobenius_gauge_unitary v v g hu]

end Realization
end KempfNess
