import KempfNess.SymmetricExistence
import KempfNess.GramNormal
import KempfNess.ModalMinimality
import Mathlib.Tactic

/-!
The actual symmetric modal factor and its determinant, with the canonical input normalization.
-/

namespace KempfNess.SISOGram
open Matrix Realization GramNormal
open scoped ComplexOrder

theorem transposeGram_commutes {n : ℕ} (s : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l : Fin n → ℂ)
    (hs : (conjugate s (Matrix.diagonal l))ᵀ = conjugate s (Matrix.diagonal l)) :
    Matrix.diagonal l * ((s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ)) =
      ((s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ)) * Matrix.diagonal l := by
  have hi : conjugate s (Matrix.diagonal l) * (s : Matrix (Fin n) (Fin n) ℂ) =
      (s : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal l := by
    simp only [conjugate, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have ht := congrArg Matrix.transpose hi
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, hs] at ht
  rw [← Matrix.mul_assoc, ← ht, Matrix.mul_assoc, hi, ← Matrix.mul_assoc]

theorem symmetric_modal_transposeGram {n : ℕ} (v : Realization n 1 1)
    (l r : Fin n → ℂ) (hl : Function.Injective l)
    (hA : v.A = Matrix.diagonal l) (hB : v.B = fun _ _ => 1)
    (hC : v.C = fun _ i => r i)
    (s : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hs : (gauge s v).transpose = gauge s v) :
    (s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal r := by
  have ha := congrArg (fun w : Realization n 1 1 => w.A) hs
  change (conjugate s v.A)ᵀ = conjugate s v.A at ha
  rw [hA] at ha
  have hd := simple_diagonal_commutant l hl _ (transposeGram_commutes s l ha)
  have hc := congrArg (fun w : Realization n 1 1 => w.C) hs
  change ((s : Matrix (Fin n) (Fin n) ℂ) * v.B)ᵀ =
    v.C * (↑s⁻¹ : Matrix (Fin n) (Fin n) ℂ) at hc
  have he := congrArg (fun M : Matrix (Fin 1) (Fin n) ℂ => M * (s : Matrix (Fin n) (Fin n) ℂ)) hc
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at he
  rw [hd] at he
  have hv (i : Fin n) : ((s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ)) i i = r i := by
    have hi := congrArg (fun M : Matrix (Fin 1) (Fin n) ℂ => M 0 i) he
    simpa only [Matrix.mul_diagonal, Matrix.transpose_apply, hB, hC, one_mul] using hi
  simpa only [hv] using hd

theorem frameGram_left_unitary {n : ℕ} (q g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hq : (q : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑q⁻¹) :
    frameGram (q * g) = frameGram g := by
  simp only [frameGram, Units.val_mul, Matrix.conjTranspose_mul, hq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑q⁻¹ : Matrix (Fin n) (Fin n) ℂ) (↑q : Matrix (Fin n) (Fin n) ℂ),
    Units.inv_mul, Matrix.one_mul]

theorem balanced_modal_exists_factor {n : ℕ} (v : Realization n 1 1)
    (hv : v.Minimal) (l r : Fin n → ℂ) (hl : Function.Injective l)
    (hA : v.A = Matrix.diagonal l) (hB : v.B = fun _ _ => 1)
    (hC : v.C = fun _ i => r i)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero) :
    ∃ s : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      frameGram s = frameGram g ∧
      (s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal r := by
  obtain ⟨q, hqu, hqs, _⟩ := reciprocal_balanced_exists_symmetric_unitary_gauge
    (gauge g v) (minimal_gauge v hv g) hmu (siso_rationalReciprocal (gauge g v))
  refine ⟨q * g, frameGram_left_unitary q g hqu, ?_⟩
  apply symmetric_modal_transposeGram v l r hl hA hB hC (q * g)
  simpa only [gauge_mul] using hqs

theorem gram_det_eq_transposeGram_norm {n : ℕ}
    (s : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (frameGram s).det =
      ((‖(((s : Matrix (Fin n) (Fin n) ℂ)ᵀ * (s : Matrix (Fin n) (Fin n) ℂ)).det)‖ : ℝ) : ℂ) := by
  simp only [frameGram, Matrix.det_mul, Matrix.det_conjTranspose,
    Matrix.det_transpose, norm_mul, Complex.norm_mul_self_eq_normSq]
  exact Complex.normSq_eq_conj_mul_self.symm

theorem balanced_modal_determinant {n : ℕ} (v : Realization n 1 1)
    (hv : v.Minimal) (l r : Fin n → ℂ) (hl : Function.Injective l)
    (hA : v.A = Matrix.diagonal l) (hB : v.B = fun _ _ => 1)
    (hC : v.C = fun _ i => r i)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero) :
    (frameGram g).det = ((∏ i, ‖r i‖ : ℝ) : ℂ) := by
  obtain ⟨s, hsg, hs⟩ := balanced_modal_exists_factor v hv l r hl hA hB hC g hmu
  rw [← hsg, gram_det_eq_transposeGram_norm, hs, Matrix.det_diagonal, norm_prod]

end KempfNess.SISOGram
