import KempfNess.SISOGramConinvolution

/-!
Canonical residues, exact rational transfer, minimality and the unique actual balanced Gram in all dimensions.
-/

namespace KempfNess.SISOGram
open Matrix Realization GramNormal
open scoped ComplexOrder

noncomputable def canonical {n : ℕ} (l r : Fin n → ℂ) : Realization n 1 1 :=
  ⟨Matrix.diagonal l, fun _ _ => 1, fun _ i => r i⟩

theorem canonical_minimal {n : ℕ} (l r : Fin n → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, r i ≠ 0) : (canonical l r).Minimal := by
  apply diagonal_minimal_of_nonzero_ports (canonical l r) l rfl hl
  · intro i
    exact ⟨0, one_ne_zero⟩
  · intro i
    exact ⟨0, hr i⟩

theorem canonical_residue {n : ℕ} (l r : Fin n → ℂ) (i : Fin n) :
    Conformal.modalResidue (canonical l r) i 0 0 = r i := by
  simp [canonical, Conformal.modalResidue]

theorem canonical_transfer {n : ℕ} (l r : Fin n → ℂ) :
    (canonical l r).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i)) := by
  simpa only [canonical_residue] using
    Conformal.diagonal_transfer_residues (canonical l r) l rfl 0 0

def IsBalancedGram {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, frameGram g = G ∧ (gauge g v).MomentZero

theorem balancedGram_posDef {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsBalancedGram v G) : G.PosDef := by
  obtain ⟨g, rfl, _⟩ := hG
  exact gauge_gram_posDef g

theorem balanced_gauges_same_gram {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (gauge g v).MomentZero) (hh : (gauge h v).MomentZero) :
    frameGram g = frameGram h := by
  have hgh : gauge (g * h⁻¹) (gauge h v) = gauge g v := by
    rw [← gauge_mul]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hu := balanced_gauge_unitary (gauge h v) (minimal_gauge v hv h).1 hh
    (g * h⁻¹) (by simpa only [hgh] using hg)
  exact gram_eq_of_unitary_quotient g h hu

theorem existsUnique_balancedGram {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) : ∃! G, IsBalancedGram v G := by
  obtain ⟨g, _, hg, _⟩ := minimal_exists_balanced_minimum v hv
  refine ⟨frameGram g, ⟨g, rfl, hg⟩, ?_⟩
  rintro G ⟨h, rfl, hh⟩
  exact balanced_gauges_same_gram v hv h g hh hg

theorem canonical_existsUnique_balancedGram {n : ℕ} (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ∃! G, IsBalancedGram (canonical l r) G :=
  existsUnique_balancedGram (canonical l r) (canonical_minimal l r hl hr)

theorem canonical_balancedGram_coninvolution {n : ℕ} (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsBalancedGram (canonical l r) G) :
    let J := G * (Matrix.diagonal r)⁻¹
    J * J.map star = 1 := by
  obtain ⟨g, rfl, hg⟩ := hG
  exact balanced_modal_coninvolution (canonical l r) (canonical_minimal l r hl hr)
    l r hl rfl rfl rfl g hg

theorem canonical_balancedGram_determinant {n : ℕ} (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsBalancedGram (canonical l r) G) :
    G.det = ((∏ i, ‖r i‖ : ℝ) : ℂ) := by
  obtain ⟨g, rfl, hg⟩ := hG
  exact balanced_modal_determinant (canonical l r) (canonical_minimal l r hl hr)
    l r hl rfl rfl rfl g hg

theorem determinant_independent_poles {n : ℕ} (l k r : Fin n → ℂ)
    (hl : Function.Injective l) (hk : Function.Injective k) (hr : ∀ i, r i ≠ 0)
    (G H : Matrix (Fin n) (Fin n) ℂ)
    (hG : IsBalancedGram (canonical l r) G) (hH : IsBalancedGram (canonical k r) H) :
    G.det = H.det :=
  (canonical_balancedGram_determinant l r hl hr G hG).trans
    (canonical_balancedGram_determinant k r hk hr H hH).symm

theorem canonical_balanced_realization {n : ℕ} (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (gauge g (canonical l r)).Minimal ∧
      (gauge g (canonical l r)).MomentZero ∧
      (gauge g (canonical l r)).rationalTransfer 0 0 =
        (∑ i, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (l i))) ∧
      ∀ w : Realization n 1 1,
        (canonical l r).rationalTransfer = w.rationalTransfer →
        (gauge g (canonical l r)).energy ≤ w.energy := by
  obtain ⟨g, hg, hmu, _⟩ := minimal_exists_balanced_minimum
    (canonical l r) (canonical_minimal l r hl hr)
  refine ⟨g, hg, hmu, ?_, ?_⟩
  · rw [rationalTransfer_gauge, canonical_transfer]
  · intro w hw
    apply minimal_balanced_fiber_minimum (gauge g (canonical l r)) hg hmu w
    simpa only [rationalTransfer_gauge] using hw

end KempfNess.SISOGram
