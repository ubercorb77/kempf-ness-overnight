import KempfNess.ProfileStationarity
import KempfNess.BalanceUniqueness

/-!
Residual diagonal rescaling preserves the realization fiber and exact profile energy.
-/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder

noncomputable def scalingUnit {n : ℕ} (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := Matrix.diagonal t
  inv := Matrix.diagonal (fun i => (t i)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.diagonal, ht i]
    · simp [Matrix.diagonal, hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.diagonal, ht i]
    · simp [Matrix.diagonal, hij]

theorem rescalePorts_eq_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    rescalePorts v t = gauge (scalingUnit t ht)⁻¹ v := by
  apply (coordinateEquiv n m p).injective
  apply Prod.ext
  · change v.A = Matrix.diagonal (fun i => (t i)⁻¹) * v.A * Matrix.diagonal t
    rw [hA, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    calc
      l i = ((t i)⁻¹ * t i) * l i := by rw [inv_mul_cancel₀ (ht i), one_mul]
      _ = _ := by ring
  · apply Prod.ext <;> rfl

theorem rescalePorts_minimal {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hv : v.Minimal)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) : (rescalePorts v t).Minimal := by
  rw [rescalePorts_eq_gauge v l hA t ht]
  exact minimal_gauge v hv _

theorem rescalePorts_comp {n m p : ℕ} (v : KempfNess.Realization n m p)
    (t d : Fin n → ℂ) :
    rescalePorts (rescalePorts v t) d = rescalePorts v (fun i => t i * d i) := by
  apply (coordinateEquiv n m p).injective
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change Matrix.diagonal (fun i => (d i)⁻¹) *
      (Matrix.diagonal (fun i => (t i)⁻¹) * v.B) =
        Matrix.diagonal (fun i => (t i * d i)⁻¹) * v.B
      rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      simp only [_root_.mul_inv_rev]
    · change (v.C * Matrix.diagonal t) * Matrix.diagonal d =
        v.C * Matrix.diagonal (fun i => t i * d i)
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

theorem profileEnergy_residual_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.PosDef)
    (t d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    profileEnergy v ((Matrix.diagonal d)ᴴ * G * Matrix.diagonal d)
      (fun i => t i * d i) = profileEnergy v G t := by
  obtain ⟨g, _, he⟩ := exists_gauge_with_gram G hG
  have hgram : (↑(g * scalingUnit d hd) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (↑(g * scalingUnit d hd) : Matrix (Fin n) (Fin n) ℂ) =
      (Matrix.diagonal d)ᴴ * G * Matrix.diagonal d := by
    simp only [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (g : Matrix (Fin n) (Fin n) ℂ)ᴴ,
      he, scalingUnit]
  rw [← hgram, ← profileEnergy_gauge, ← rescalePorts_comp,
    rescalePorts_eq_gauge (rescalePorts v t) l hA d hd,
    ← gauge_mul, mul_assoc, mul_inv_cancel, mul_one,
    profileEnergy_gauge, he]

end KempfNess.Master
