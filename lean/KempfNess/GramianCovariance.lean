import KempfNess.DenseMarkov
import KempfNess.GaugeCalculus
import KempfNess.MinimalOrbit
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-! Convergent infinite forward and dual Gramians and their actual gauge congruences. -/

namespace KempfNess.GramianFlow
open Matrix Realization
open scoped Topology Matrix.Norms.Elementwise

noncomputable def inputTerm {n m p : ℕ} (v : Realization n m p) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ := v.forwardState k * (v.forwardState k)ᴴ

noncomputable def outputTerm {n m p : ℕ} (v : Realization n m p) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ := (DenseMarkov.backwardState v k)ᴴ * DenseMarkov.backwardState v k

noncomputable def inputGramian {n m p : ℕ} (v : Realization n m p) :
    Matrix (Fin n) (Fin n) ℂ := ∑' k, inputTerm v k

noncomputable def outputGramian {n m p : ℕ} (v : Realization n m p) :
    Matrix (Fin n) (Fin n) ℂ := ∑' k, outputTerm v k

theorem forward_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (k : ℕ) :
    (gauge g v).forwardState k = (g : Matrix (Fin n) (Fin n) ℂ) * v.forwardState k := by
  rw [forwardState_eq, forwardState_eq]
  change (conjugate g v.A) ^ k * ((g : Matrix (Fin n) (Fin n) ℂ) * v.B) = _
  rw [← conjugate_pow]
  simp only [conjugate, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) (↑g : Matrix (Fin n) (Fin n) ℂ),
    Units.inv_mul, Matrix.one_mul]

theorem backward_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (k : ℕ) :
    DenseMarkov.backwardState (gauge g v) k =
      DenseMarkov.backwardState v k * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  rw [DenseMarkov.backwardState_eq, DenseMarkov.backwardState_eq]
  change (v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) * (conjugate g v.A) ^ k = _
  rw [← conjugate_pow]
  simp only [conjugate, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) (↑g : Matrix (Fin n) (Fin n) ℂ),
    Units.inv_mul, Matrix.one_mul]

theorem inputTerm_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (k : ℕ) :
    inputTerm (gauge g v) k =
      (g : Matrix (Fin n) (Fin n) ℂ) * inputTerm v k * (g : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  simp only [inputTerm, forward_gauge, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem outputTerm_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (k : ℕ) :
    outputTerm (gauge g v) k =
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * outputTerm v k * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [outputTerm, backward_gauge, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem input_hasSum_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (W : Matrix (Fin n) (Fin n) ℂ)
    (h : HasSum (inputTerm v) W) :
    HasSum (inputTerm (gauge g v))
      ((g : Matrix (Fin n) (Fin n) ℂ) * W * (g : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
  have he : inputTerm (gauge g v) = fun k =>
      (g : Matrix (Fin n) (Fin n) ℂ) * inputTerm v k * (g : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
    funext (inputTerm_gauge v g)
  rw [he]
  exact (h.mul_left (g : Matrix (Fin n) (Fin n) ℂ)).mul_right (g : Matrix (Fin n) (Fin n) ℂ)ᴴ

theorem output_hasSum_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (W : Matrix (Fin n) (Fin n) ℂ)
    (h : HasSum (outputTerm v) W) :
    HasSum (outputTerm (gauge g v))
      ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * W * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := by
  have he : outputTerm (gauge g v) = fun k =>
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * outputTerm v k * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) :=
    funext (outputTerm_gauge v g)
  rw [he]
  exact (h.mul_left (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ).mul_right (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)

theorem inputGramian_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (h : Summable (inputTerm v)) :
    inputGramian (gauge g v) =
      (g : Matrix (Fin n) (Fin n) ℂ) * inputGramian v * (g : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
  (input_hasSum_gauge v g _ h.hasSum).tsum_eq

theorem outputGramian_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (h : Summable (outputTerm v)) :
    outputGramian (gauge g v) =
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * outputGramian v * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) :=
  (output_hasSum_gauge v g _ h.hasSum).tsum_eq

end KempfNess.GramianFlow
