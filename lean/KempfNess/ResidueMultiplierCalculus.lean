import KempfNess.ResidueMultiplier

/-!
Actual residue and energy derivatives identify the multiplier normalization. The aggregate formula is transported to the original balanced realization.
-/

namespace KempfNess.Equipartition.Multiplier
open Matrix Realization GramNormal
open scoped ComplexOrder

noncomputable def portDirection {n m p : ℕ} (dB : Matrix (Fin n) (Fin m) ℂ)
    (dC : Matrix (Fin p) (Fin n) ℂ) : Realization n m p := ⟨0,dB,dC⟩

noncomputable def residueVariation {n m p : ℕ} (v : Realization n m p)
    (dB : Matrix (Fin n) (Fin m) ℂ) (dC : Matrix (Fin p) (Fin n) ℂ) (i : Fin n) :
    Matrix (Fin p) (Fin m) ℂ := fun a j => dC a i * v.B i j + v.C a i * dB i j

theorem residueVariation_hasDerivAt {n m p : ℕ} (v : Realization n m p)
    (dB : Matrix (Fin n) (Fin m) ℂ) (dC : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin n) (a : Fin p) (j : Fin m) :
    HasDerivAt (fun t : ℝ => Conformal.modalResidue
      (v.add ((portDirection dB dC).smul (t : ℂ))) i a j)
      (residueVariation v dB dC i a j) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have hB := (hc.mul_const (dB i j)).const_add (v.B i j)
  have hC := (hc.mul_const (dC a i)).const_add (v.C a i)
  simpa [Conformal.modalResidue, Realization.add, Realization.smul, portDirection,
    residueVariation, smul_eq_mul] using hC.mul hB

theorem energy_line_hasDerivAt {n m p : ℕ} (v w : Realization n m p) :
    HasDerivAt (fun t : ℝ => (v.add (w.smul (t : ℂ))).energy)
      (2 * (w.frobenius v).re) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have h := energy_hasDerivAt (fun t : ℝ => v.add (w.smul (t : ℂ))) w 0
    (fun i j => by simpa [Realization.add, Realization.smul, smul_eq_mul] using
      (hc.mul_const (w.A i j)).const_add (v.A i j))
    (fun i j => by simpa [Realization.add, Realization.smul, smul_eq_mul] using
      (hc.mul_const (w.B i j)).const_add (v.B i j))
    (fun i j => by simpa [Realization.add, Realization.smul, smul_eq_mul] using
      (hc.mul_const (w.C i j)).const_add (v.C i j))
  simpa [Realization.add, Realization.smul] using h

theorem gauge_energy_line_hasDerivAt {n m p : ℕ} (v w : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    HasDerivAt (fun t : ℝ => (gauge g (v.add (w.smul (t : ℂ)))).energy)
      (2 * ((gauge g w).frobenius (gauge g v)).re) 0 := by
  simpa only [gauge_add, gauge_smul] using energy_line_hasDerivAt (gauge g v) (gauge g w)

theorem gauge_port_pairing {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (dB : Matrix (Fin n) (Fin m) ℂ) (dC : Matrix (Fin p) (Fin n) ℂ) :
    (gauge g (portDirection dB dC)).frobenius (gauge g v) =
      KempfNess.frobenius dB (frameGram g * v.B) +
        KempfNess.frobenius dC (v.C * (frameGram g)⁻¹) := by
  simp only [Realization.frobenius, Realization.gauge, portDirection, conjugate,
    Matrix.mul_zero, Matrix.zero_mul]
  have hz (M : Matrix (Fin n) (Fin n) ℂ) : KempfNess.frobenius 0 M = 0 := by
    simp [KempfNess.frobenius]
  rw [hz, zero_add, KempfNess.frobenius_mul_left, KempfNess.frobenius_mul_right]
  simp only [frameGram, inverse_gauge_gram, Matrix.mul_assoc]

theorem sourceMultiplier_variation {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero)
    (dB : Matrix (Fin n) (Fin m) ℂ) (dC : Matrix (Fin p) (Fin n) ℂ) (i : Fin n) :
    KempfNess.frobenius (residueVariation v dB dC i) (sourceMultiplier v (frameGram g) i) =
      (∑ j, star (dB i j) * inputCovector v (frameGram g) i j) +
        ∑ a, star (dC a i) * outputCovector v (frameGram g) i a := by
  let Theta := sourceMultiplier v (frameGram g) i
  have hC : (∑ a, ∑ j, star (dC a i * v.B i j) * Theta a j) =
      ∑ a, star (dC a i) * (∑ j, Theta a j * star (v.B i j)) := by
    simp only [StarMul.star_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hB : (∑ a, ∑ j, star (v.C a i * dB i j) * Theta a j) =
      ∑ j, star (dB i j) * (∑ a, star (v.C a i) * Theta a j) := by
    rw [Finset.sum_comm]
    simp only [StarMul.star_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    ring
  change KempfNess.frobenius (residueVariation v dB dC i) Theta = _
  simp only [KempfNess.frobenius, residueVariation, star_add, add_mul, Finset.sum_add_distrib]
  rw [hC, hB]
  simp only [Theta, (sourceMultiplier_stationarity v hv l hA g hmu i).1,
    (sourceMultiplier_stationarity v hv l hA g hmu i).2]
  ring

theorem sourceMultiplier_total_variation {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero)
    (dB : Matrix (Fin n) (Fin m) ℂ) (dC : Matrix (Fin p) (Fin n) ℂ) :
    (∑ i, Matrix.trace (sourceMultiplier v (frameGram g) i * (residueVariation v dB dC i)ᴴ)) =
      (gauge g (portDirection dB dC)).frobenius (gauge g v) := by
  have he (i : Fin n) :
      Matrix.trace (sourceMultiplier v (frameGram g) i * (residueVariation v dB dC i)ᴴ) =
        KempfNess.frobenius (residueVariation v dB dC i) (sourceMultiplier v (frameGram g) i) := by
    rw [KempfNess.frobenius_eq_trace, Matrix.trace_mul_comm]
  simp only [he]
  simp only [sourceMultiplier_variation v hv l hA g hmu dB dC, Finset.sum_add_distrib]
  rw [gauge_port_pairing]
  simp only [KempfNess.frobenius, inputCovector, outputCovector]
  congr 1
  exact Finset.sum_comm

theorem sourceMultiplier_energy_derivative {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero)
    (dB : Matrix (Fin n) (Fin m) ℂ) (dC : Matrix (Fin p) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (gauge g (v.add ((portDirection dB dC).smul (t : ℂ)))).energy)
      (2 * (∑ i, Matrix.trace (sourceMultiplier v (frameGram g) i *
        (residueVariation v dB dC i)ᴴ)).re) 0 := by
  rw [sourceMultiplier_total_variation v hv l hA g hmu dB dC]
  exact gauge_energy_line_hasDerivAt v (portDirection dB dC) g


theorem input_trace_eq_native {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix.trace (frameGram g * (v.B * v.Bᴴ)) =
      KempfNess.frobenius (gauge g v).B (gauge g v).B := by
  change _ = KempfNess.frobenius ((g : Matrix (Fin n) (Fin n) ℂ) * v.B)
    ((g : Matrix (Fin n) (Fin n) ℂ) * v.B)
  rw [KempfNess.frobenius_mul_left, KempfNess.frobenius_eq_trace]
  simpa only [frameGram, Matrix.mul_assoc] using
    Matrix.trace_mul_comm (frameGram g * v.B) v.Bᴴ

theorem output_trace_eq_native {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix.trace ((frameGram g)⁻¹ * (v.Cᴴ * v.C)) =
      KempfNess.frobenius (gauge g v).C (gauge g v).C := by
  change _ = KempfNess.frobenius (v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
  rw [KempfNess.frobenius_mul_right, KempfNess.frobenius_eq_trace,
    frameGram, inverse_gauge_gram]
  simpa only [Matrix.mul_assoc] using
    Matrix.trace_mul_comm ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) (v.Cᴴ * v.C)

theorem anyMultiplier_aggregate {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero)
    (Theta : Fin n → Matrix (Fin p) (Fin m) ℂ)
    (hTheta : ∀ i a, (∑ j, Theta i a j * star (v.B i j)) = outputCovector v (frameGram g) i a) :
    KempfNess.frobenius (gauge g v).B (gauge g v).B =
      KempfNess.frobenius (gauge g v).C (gauge g v).C ∧
    KempfNess.frobenius (gauge g v).C (gauge g v).C =
      ∑ i, Matrix.trace (Theta i * (Conformal.modalResidue v i)ᴴ) := by
  rw [← input_trace_eq_native, ← output_trace_eq_native]
  refine ⟨corrected_aggregate v l hA g hmu, ?_⟩
  rw [← sum_correctedOutputContraction]
  apply Finset.sum_congr rfl
  intro i _
  rw [← outputCovector_contract]
  exact (residue_contraction _ _ _ _ (hTheta i)).symm

theorem sourceMultiplier_actual_aggregate {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero) :
    KempfNess.frobenius (gauge g v).B (gauge g v).B =
      KempfNess.frobenius (gauge g v).C (gauge g v).C ∧
    KempfNess.frobenius (gauge g v).C (gauge g v).C =
      ∑ i, Matrix.trace (sourceMultiplier v (frameGram g) i * (Conformal.modalResidue v i)ᴴ) :=
  anyMultiplier_aggregate v l hA g hmu (sourceMultiplier v (frameGram g))
    (fun i => (sourceMultiplier_stationarity v hv l hA g hmu i).1)

theorem eigenframe_multiplier_aggregate {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (hmu : v.MomentZero) (l : Fin n → ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hA : v.A = conjugate g (Matrix.diagonal l)) :
    KempfNess.frobenius v.B v.B = KempfNess.frobenius v.C v.C ∧
    KempfNess.frobenius v.C v.C = ∑ i, Matrix.trace
      (sourceMultiplier (gauge g⁻¹ v) (frameGram g) i *
        (Conformal.modalResidue (gauge g⁻¹ v) i)ᴴ) := by
  have hm : (gauge g (gauge g⁻¹ v)).MomentZero := by
    simpa only [← gauge_mul, mul_inv_cancel, gauge_one] using hmu
  have h := sourceMultiplier_actual_aggregate (gauge g⁻¹ v) (minimal_gauge v hv g⁻¹) l
    (SpectralElliptic.inverse_gauge_diagonal v l g hA) g hm
  simpa only [← gauge_mul, mul_inv_cancel, gauge_one] using h

end KempfNess.Equipartition.Multiplier
