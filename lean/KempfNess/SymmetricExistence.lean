import KempfNess.Takagi

/-!
# Symmetric balanced realizations of reciprocal transfers

Source: `RESULTS.md` Theorem 2. All state dimensions and equal input/output
dimensions are included. The unitary factor is constructed; it is not an
additional hypothesis. The existence statement retains minimality, the actual
rational transfer, and global energy minimality on that transfer fiber.
-/

namespace KempfNess.Realization

open Matrix

theorem moment_gauge_unitary {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    (gauge g v).moment = conjugate g v.moment := by
  have hui : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g := by
    rw [← hu, Matrix.conjTranspose_conjTranspose]
  simp only [moment, gauge, conjugate, Matrix.conjTranspose_mul, hu, hui,
    Matrix.mul_assoc, ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      (↑g : Matrix (Fin n) (Fin n) ℂ), Units.inv_mul, Matrix.one_mul]
  noncomm_ring
  simp only [Matrix.mul_assoc]

theorem momentZero_gauge_unitary {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    (gauge g v).MomentZero := by
  change (gauge g v).moment = 0
  rw [moment_gauge_unitary v g hu, hv]
  simp [conjugate]

theorem symmetric_gauge_of_factor {n m : ℕ} (v : KempfNess.Realization n m m)
    (g q : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : gauge g v = v.transpose)
    (hq : (q : Matrix (Fin n) (Fin n) ℂ)ᵀ * (q : Matrix (Fin n) (Fin n) ℂ) = ↑g) :
    (gauge q v).transpose = gauge q v := by
  have he : transposeContragredient q * g = q := by
    apply Units.ext
    change (↑q⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ *
      (g : Matrix (Fin n) (Fin n) ℂ) = ↑q
    rw [← hq, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      Units.mul_inv, Matrix.transpose_one, Matrix.one_mul]
  rw [transpose_gauge, ← hg, ← gauge_mul, he]

theorem reciprocal_balanced_exists_symmetric_unitary_gauge {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.Minimal)
    (hmu : v.MomentZero) (hH : v.RationalReciprocal) :
    ∃ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (q : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑q⁻¹ ∧
        (gauge q v).transpose = gauge q v ∧ (gauge q v).MomentZero := by
  obtain ⟨g, ⟨hg, hu, hs⟩, _⟩ :=
    reciprocal_balanced_unique_symmetric_unitary v hv hmu hH
  have hgg : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [hu, Units.inv_mul]
  obtain ⟨q, hqu, hq⟩ := KempfNess.symmetric_unitary_factorization
    (g : Matrix (Fin n) (Fin n) ℂ) hs hgg
  exact ⟨q, hqu, symmetric_gauge_of_factor v g q hg hq,
    momentZero_gauge_unitary v hmu q hqu⟩

theorem reciprocal_transfer_exists_symmetric_balanced_minimum {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.Minimal) (hH : v.RationalReciprocal) :
    ∃ w : KempfNess.Realization n m m,
      w.Minimal ∧ v.rationalTransfer = w.rationalTransfer ∧ w.MomentZero ∧
        w.transpose = w ∧ ∀ u : KempfNess.Realization n m m,
          v.rationalTransfer = u.rationalTransfer → w.energy ≤ u.energy := by
  obtain ⟨w, hw, he, hmu, hmin⟩ := rational_transfer_fiber_exists_balanced_minimum v hv
  have hwH : w.RationalReciprocal := by
    change w.rationalTransferᵀ = w.rationalTransfer
    rw [← he]
    exact hH
  obtain ⟨q, hqu, hsym, hqm⟩ :=
    reciprocal_balanced_exists_symmetric_unitary_gauge w hw hmu hwH
  refine ⟨gauge q w, minimal_gauge w hw q, ?_, hqm, hsym, ?_⟩
  · rw [rationalTransfer_gauge]
    exact he
  · intro u hu
    rw [energy_gauge_unitary w q hqu]
    exact hmin u hu

theorem siso_exists_symmetric_balanced_minimum {n : ℕ}
    (v : KempfNess.Realization n 1 1) (hv : v.Minimal) :
    ∃ w : KempfNess.Realization n 1 1,
      w.Minimal ∧ v.rationalTransfer = w.rationalTransfer ∧ w.MomentZero ∧
        w.transpose = w ∧ ∀ u : KempfNess.Realization n 1 1,
          v.rationalTransfer = u.rationalTransfer → w.energy ≤ u.energy :=
  reciprocal_transfer_exists_symmetric_balanced_minimum v hv (siso_rationalReciprocal v)

end KempfNess.Realization
