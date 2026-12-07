import KempfNess.RealizationHankel
import KempfNess.ConformalEnergy
import KempfNess.TransferFibers
import Mathlib.Tactic

/-!
Actual infinite Markov Hankel entries and their spectral factorization in every state and port dimension.
-/

namespace KempfNess.SpectralHankel
open Matrix Realization

noncomputable def block {n m p : ℕ} (v : Realization n m p) (a b : ℕ) :
    Matrix (Fin p) (Fin m) ℂ := v.markov (a + b)

theorem block_native {n m p : ℕ} (v : Realization n m p)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    v.hankelMap (Finsupp.single (b,j) 1) a i = block v a b i j := by
  simp only [hankelMap, LinearMap.comp_apply, reachMap_single, one_smul,
    observe_reachable, Matrix.col_apply, block]

theorem block_gauge {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (a b : ℕ) :
    block (gauge g v) a b = block v a b := markov_gauge v g (a+b)

theorem diagonal_markov {n m p : ℕ} (v : Realization n m p) (l : Fin n → ℂ)
    (hA : v.A = Matrix.diagonal l) (k : ℕ) (i : Fin p) (j : Fin m) :
    v.markov k i j = ∑ s, l s ^ k * Conformal.modalResidue v s i j := by
  rw [markov, hA, Matrix.diagonal_pow, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Pi.pow_apply, Conformal.modalResidue]
  apply Finset.sum_congr rfl
  intro s _
  ring

noncomputable def spectral {n m p : ℕ} (l : Fin n → ℂ)
    (R : Fin n → Matrix (Fin p) (Fin m) ℂ) (a b : ℕ) :
    Matrix (Fin p) (Fin m) ℂ := fun i j =>
      ∑ s, l s ^ a * R s i j * l s ^ b

theorem diagonal_block {n m p : ℕ} (v : Realization n m p) (l : Fin n → ℂ)
    (hA : v.A = Matrix.diagonal l) (a b : ℕ) :
    block v a b = spectral l (Conformal.modalResidue v) a b := by
  ext i j
  rw [block, diagonal_markov v l hA]
  simp only [spectral, pow_add]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem eigenframe_block {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : Fin n → ℂ)
    (hA : (gauge g⁻¹ v).A = Matrix.diagonal l) (a b : ℕ) :
    block v a b = spectral l (Conformal.modalResidue (gauge g⁻¹ v)) a b := by
  rw [← block_gauge v g⁻¹]
  exact diagonal_block _ l hA a b

end KempfNess.SpectralHankel
