import KempfNess.MetricParity
import KempfNess.ModalMinimality

/-! The source complex-orthogonal spectral family is minimal on the stated domain and its pole/residue lifts are even. -/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable def symmetricSpectralFamily {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l psi : Fin n → ℂ) :
    KempfNess.Realization n 1 1 :=
  gauge g ⟨Matrix.diagonal l, (fun i _ => psi i), (fun _ i => psi i)⟩

theorem symmetricSpectralFamily_transpose {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (l psi : Fin n → ℂ) :
    (symmetricSpectralFamily g l psi).transpose = symmetricSpectralFamily g l psi := by
  simp [symmetricSpectralFamily, gauge, conjugate, Realization.transpose, ← hg,
    Matrix.transpose_mul, Matrix.mul_assoc]
  exact ⟨rfl, rfl⟩

theorem symmetricSpectralFamily_minimal {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l psi : Fin n → ℂ)
    (hl : Function.Injective l) (hpsi : ∀ i, psi i ≠ 0) :
    (symmetricSpectralFamily g l psi).Minimal := by
  apply minimal_gauge
  apply diagonal_minimal_of_nonzero_ports _ l rfl hl
  · intro i
    exact ⟨0, hpsi i⟩
  · intro i
    exact ⟨0, hpsi i⟩

theorem symmetricSpectral_residue_lift_even {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (psi dl dR : Fin n → ℂ) :
    (symmetricSpectralFamily g dl (fun i => dR i / (2 * psi i))).transpose =
      symmetricSpectralFamily g dl (fun i => dR i / (2 * psi i)) :=
  symmetricSpectralFamily_transpose g hg _ _

theorem symmetricSpectral_residue_projection_only_skew {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (l psi dl dR : Fin n → ℂ) (hl : Function.Injective l)
    (hpsi : ∀ i, psi i ≠ 0) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, Xᵀ = -X ∧
      (symmetricSpectralFamily g l psi).horizontalProjection
        (symmetricSpectralFamily_minimal g l psi hl hpsi).1
        (symmetricSpectralFamily g dl (fun i => dR i / (2 * psi i))) =
      (symmetricSpectralFamily g dl (fun i => dR i / (2 * psi i))).add
        (((symmetricSpectralFamily g l psi).orbitTangent X).smul (-1)) := by
  obtain ⟨X, hX, he, _⟩ := horizontalProjection_only_skew
    (symmetricSpectralFamily g l psi)
    (symmetricSpectralFamily g dl (fun i => dR i / (2 * psi i)))
    (symmetricSpectralFamily_minimal g l psi hl hpsi).1
    (symmetricSpectralFamily_transpose g hg _ _)
    (symmetricSpectral_residue_lift_even g hg psi dl dR)
  exact ⟨X, hX, he⟩

end KempfNess.Realization
