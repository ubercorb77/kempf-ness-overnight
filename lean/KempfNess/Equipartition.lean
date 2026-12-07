import KempfNess.SpectralElliptic
import Mathlib.Tactic

/-!
Theorem 3.8: corrected per-mode inverse-Gram index and its aggregate trace identity in all finite state and port dimensions.
-/

namespace KempfNess.Equipartition
open Matrix Realization GramNormal
open scoped ComplexOrder

noncomputable def inputContraction {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℂ :=
  ∑ j, G i j * (v.B * v.Bᴴ) j i

noncomputable def printedOutputContraction {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℂ :=
  ∑ j, G⁻¹ i j * (v.Cᴴ * v.C) i j

noncomputable def correctedOutputContraction {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℂ :=
  ∑ j, G⁻¹ j i * (v.Cᴴ * v.C) i j

theorem corrected_mode_of_master {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G.det)
    (hm : Master.master v G = 0) (i : Fin n) :
    correctedOutputContraction v G i = inputContraction v G i := by
  have h := Master.master_implies_port_diagonal v l hA G hG hm i
  simpa only [correctedOutputContraction, inputContraction, Matrix.mul_apply,
    mul_comm] using h.symm

theorem corrected_mode_gauge {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hv : (gauge g v).MomentZero) (i : Fin n) :
    correctedOutputContraction v (frameGram g) i = inputContraction v (frameGram g) i := by
  exact corrected_mode_of_master v l hA _
    ((Matrix.isUnit_iff_isUnit_det _).mp (gauge_gram_posDef g).isUnit)
    ((Master.master_zero_iff_gauge_balanced v g).mpr hv) i

theorem corrected_mode_eigenframe {n m p : ℕ} (v : Realization n m p)
    (hv : v.MomentZero) (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l)) (i : Fin n) :
    correctedOutputContraction (gauge g⁻¹ v) (frameGram g) i =
      inputContraction (gauge g⁻¹ v) (frameGram g) i := by
  apply corrected_mode_gauge (gauge g⁻¹ v) l
    (SpectralElliptic.inverse_gauge_diagonal v l g hA) g
  simpa only [← gauge_mul, mul_inv_cancel, gauge_one] using hv

theorem sum_inputContraction {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, inputContraction v G i) = Matrix.trace (G * (v.B * v.Bᴴ)) := rfl

theorem sum_correctedOutputContraction {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, correctedOutputContraction v G i) = Matrix.trace (G⁻¹ * (v.Cᴴ * v.C)) := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, correctedOutputContraction,
    mul_comm]

theorem corrected_aggregate {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hv : (gauge g v).MomentZero) :
    Matrix.trace (frameGram g * (v.B * v.Bᴴ)) =
      Matrix.trace ((frameGram g)⁻¹ * (v.Cᴴ * v.C)) := by
  rw [← sum_inputContraction, ← sum_correctedOutputContraction]
  apply Finset.sum_congr rfl
  intro i _
  exact (corrected_mode_gauge v l hA g hv i).symm

end KempfNess.Equipartition
