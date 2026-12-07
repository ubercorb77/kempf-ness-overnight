import KempfNess.RankOneFactors
import KempfNess.ModalMinimality

/-! The source normalized modal data produce a minimal realization with the exact partial-fraction transfer. -/

namespace KempfNess.Modal

open Matrix Realization

noncomputable def normalizedModal {n m p : ℕ} (l : Fin n → ℂ) (σ : Fin n → ℝ)
    (c : Fin n → Fin p → ℂ) (b : Fin n → Fin m → ℂ) : KempfNess.Realization n m p where
  A := Matrix.diagonal l
  B := fun i a => (Real.sqrt (σ i) : ℂ) * b i a
  C := fun a i => (Real.sqrt (σ i) : ℂ) * c i a

theorem normalizedModal_residue {n m p : ℕ} (l : Fin n → ℂ) (σ : Fin n → ℝ)
    (c : Fin n → Fin p → ℂ) (b : Fin n → Fin m → ℂ) (hσ : ∀ i, 0 ≤ σ i)
    (i : Fin n) (a : Fin p) (j : Fin m) :
    Conformal.modalResidue (normalizedModal l σ c b) i a j = (σ i : ℂ) * c i a * b i j := by
  have hs : (Real.sqrt (σ i) : ℂ) ^ 2 = (σ i : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hσ i)
  change ((Real.sqrt (σ i) : ℂ) * c i a) * ((Real.sqrt (σ i) : ℂ) * b i j) = _
  calc
    _ = (Real.sqrt (σ i) : ℂ) ^ 2 * c i a * b i j := by ring
    _ = _ := by rw [hs]

theorem normalizedModal_rowSize {n m p : ℕ} (l : Fin n → ℂ) (σ : Fin n → ℝ)
    (c : Fin n → Fin p → ℂ) (b : Fin n → Fin m → ℂ) (hσ : ∀ i, 0 ≤ σ i)
    (hb : ∀ i, vectorSqSize (b i) = 1) (i : Fin n) :
    Conformal.rowSize (normalizedModal l σ c b) i = σ i := by
  change vectorSqSize ((Real.sqrt (σ i) : ℂ) • b i) = σ i
  rw [vectorSqSize_smul, Complex.normSq_ofReal, hb i, mul_one]
  simpa only [pow_two] using Real.sq_sqrt (hσ i)

theorem normalizedModal_columnSize {n m p : ℕ} (l : Fin n → ℂ) (σ : Fin n → ℝ)
    (c : Fin n → Fin p → ℂ) (b : Fin n → Fin m → ℂ) (hσ : ∀ i, 0 ≤ σ i)
    (hc : ∀ i, vectorSqSize (c i) = 1) (i : Fin n) :
    Conformal.columnSize (normalizedModal l σ c b) i = σ i := by
  change vectorSqSize ((Real.sqrt (σ i) : ℂ) • c i) = σ i
  rw [vectorSqSize_smul, Complex.normSq_ofReal, hc i, mul_one]
  simpa only [pow_two] using Real.sq_sqrt (hσ i)

theorem exists_normalized_modal_realization {n m p : ℕ}
    (l : Fin n → ℂ) (hl : Function.Injective l)
    (R : Fin n → Matrix (Fin p) (Fin m) ℂ) (hRank : ∀ i, (R i).rank = 1) :
    ∃ σ : Fin n → ℝ, ∃ c : Fin n → Fin p → ℂ, ∃ b : Fin n → Fin m → ℂ,
      (∀ i, 0 < σ i ∧ vectorSqSize (c i) = 1 ∧ vectorSqSize (b i) = 1) ∧
      let v := normalizedModal l σ c b
      v.Minimal ∧ (∀ i, Conformal.modalResidue v i = R i) ∧
      (∀ i, Conformal.rowSize v i = Real.sqrt (KempfNess.frobenius (R i) (R i)).re ∧
        Conformal.columnSize v i = Real.sqrt (KempfNess.frobenius (R i) (R i)).re) ∧
      (∀ a j, v.rationalTransfer a j =
        ∑ i, RatFunc.C (R i a j) / (RatFunc.X - RatFunc.C (l i))) := by
  classical
  choose σ c b hσ hc hb he hn using fun i => rank_one_exists_normalized_factors (R i) (hRank i)
  let v := normalizedModal l σ c b
  have hres : ∀ i, Conformal.modalResidue v i = R i := by
    intro i
    ext a j
    exact (normalizedModal_residue l σ c b (fun k => (hσ k).le) i a j).trans (he i a j).symm
  have hmin : v.Minimal := by
    apply diagonal_minimal_of_nonzero_residues v l rfl hl
    intro i hz
    have hi := hRank i
    rw [← hres i, hz, Matrix.rank_zero] at hi
    exact Nat.zero_ne_one hi
  refine ⟨σ, c, b, fun i => ⟨hσ i, hc i, hb i⟩, hmin, hres, ?_, ?_⟩
  · intro i
    exact ⟨(normalizedModal_rowSize l σ c b (fun k => (hσ k).le) hb i).trans (hn i),
      (normalizedModal_columnSize l σ c b (fun k => (hσ k).le) hc i).trans (hn i)⟩
  · intro a j
    simpa only [hres] using Conformal.diagonal_transfer_residues v l rfl a j

end KempfNess.Modal
