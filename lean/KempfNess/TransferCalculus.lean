import KempfNess.MatrixInverse
import KempfNess.Duality
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Transfer-function derivatives and conservation along gauge directions

The resolvent uses the matrix inverse. All analytic statements explicitly
require the spectral parameter to be off the spectrum. Conservation is proved
on any convex time set where the fixed parameter remains off the spectrum.
-/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

def OffSpectrum {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ) : Prop :=
  (z • (1 : Matrix (Fin n) (Fin n) ℂ) - v.A).det ≠ 0

noncomputable def resolvent {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ := (z • 1 - v.A)⁻¹

noncomputable def transfer {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ) :
    Matrix (Fin p) (Fin m) ℂ := v.transferAt (v.resolvent z)

theorem resolvent_spec {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ)
    (hz : v.OffSpectrum z) : v.IsResolvent z (v.resolvent z) :=
  ⟨Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz)⟩

theorem transfer_eq_of_resolvent {n m p : ℕ} (v : KempfNess.Realization n m p) (z : ℂ)
    (hz : v.OffSpectrum z) (R : Matrix (Fin n) (Fin n) ℂ) (hR : v.IsResolvent z R) :
    v.transfer z = v.transferAt R := by
  rw [transfer, resolvent_unique v z _ R (resolvent_spec v z hz) hR]

theorem resolvent_hasDerivAt_entry {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (A' : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (z : ℂ) (hz : (v t).OffSpectrum z)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (A' i j) t) (i j : Fin n) :
    HasDerivAt (fun s => (v s).resolvent z i j)
      (((v t).resolvent z * A' * (v t).resolvent z) i j) t := by
  have hM : ∀ i j, HasDerivAt
      (fun s => (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (v s).A) i j) ((-A') i j) t := by
    intro i j
    simpa only [Matrix.sub_apply, Matrix.neg_apply] using
      (hA i j).const_sub ((z • (1 : Matrix (Fin n) (Fin n) ℂ)) i j)
  simpa only [resolvent, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
    KempfNess.hasDerivAt_matrix_inv_entry _ (-A') t hM hz i j

theorem transfer_hasDerivAt_entry {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (w : KempfNess.Realization n m p) (t : ℝ) (z : ℂ) (hz : (v t).OffSpectrum z)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (w.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (w.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (w.C i j) t)
    (i : Fin p) (j : Fin m) :
    HasDerivAt (fun s => (v s).transfer z i j)
      ((v t).transferVariation w ((v t).resolvent z) i j) t := by
  have hR := resolvent_hasDerivAt_entry v w.A t z hz hA
  have hCR := KempfNess.hasDerivAt_matrix_mul (fun s => (v s).C)
    (fun s => (v s).resolvent z) w.C _ t hC hR
  simpa only [transfer, transferAt, transferVariation, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc] using
    KempfNess.hasDerivAt_matrix_mul (fun s => (v s).C * (v s).resolvent z)
      (fun s => (v s).B) _ w.B t hCR hB i j

theorem transfer_gauge_direction_hasDerivAt_zero {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (X : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (z : ℂ) (hz : (v t).OffSpectrum z)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (((v t).orbitTangent X).B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (((v t).orbitTangent X).C i j) t)
    (i : Fin p) (j : Fin m) : HasDerivAt (fun s => (v s).transfer z i j) 0 t := by
  simpa only [transferVariation_orbitTangent (v t) z _ X (resolvent_spec (v t) z hz),
    Matrix.zero_apply] using transfer_hasDerivAt_entry v ((v t).orbitTangent X) t z hz hA hB hC i j

theorem kirwan_transfer_hasDerivAt_zero {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (t : ℝ) (z : ℂ) (hz : (v t).OffSpectrum z)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) ((v t).kirwanField.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) ((v t).kirwanField.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) ((v t).kirwanField.C i j) t)
    (i : Fin p) (j : Fin m) : HasDerivAt (fun s => (v s).transfer z i j) 0 t := by
  rw [kirwanField_eq_orbitTangent] at hA hB hC
  exact transfer_gauge_direction_hasDerivAt_zero v (-(v t).moment) t z hz hA hB hC i j

theorem gauge_flow_transfer_constant {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (I : Set ℝ) (hI : Convex ℝ I) (z : ℂ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hz : ∀ t ∈ I, (v t).OffSpectrum z)
    (hA : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).A i j)
      (((v t).orbitTangent (X t)).A i j) t)
    (hB : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).B i j)
      (((v t).orbitTangent (X t)).B i j) t)
    (hC : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).C i j)
      (((v t).orbitTangent (X t)).C i j) t)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) : (v a).transfer z = (v b).transfer z := by
  ext i j
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun s => (v s).transfer z i j) 0 I t :=
    fun t ht => (transfer_gauge_direction_hasDerivAt_zero v (X t) t z (hz t ht)
      (hA t ht) (hB t ht) (hC t ht) i j).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => (show ‖(0 : ℂ)‖ ≤ (0 : ℝ) by simp)) hI ha hb
  have he : (v b).transfer z i j - (v a).transfer z i j = 0 :=
    norm_le_zero_iff.mp (by simpa using h)
  exact (sub_eq_zero.mp he).symm

theorem kirwan_transfer_constant {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (I : Set ℝ) (hI : Convex ℝ I) (z : ℂ)
    (hz : ∀ t ∈ I, (v t).OffSpectrum z)
    (hA : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).A i j) ((v t).kirwanField.A i j) t)
    (hB : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).B i j) ((v t).kirwanField.B i j) t)
    (hC : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).C i j) ((v t).kirwanField.C i j) t)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) : (v a).transfer z = (v b).transfer z := by
  simp only [kirwanField_eq_orbitTangent] at hA hB hC
  exact gauge_flow_transfer_constant v I hI z (fun t => -(v t).moment) hz hA hB hC a b ha hb

theorem kirwan_transfer_no_nonzero_derivative {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (t : ℝ) (z : ℂ) (hz : (v t).OffSpectrum z)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) ((v t).kirwanField.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) ((v t).kirwanField.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) ((v t).kirwanField.C i j) t)
    (i : Fin p) (j : Fin m) :
    ¬ ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun s => (v s).transfer z i j) d t := by
  rintro ⟨d, hd, hderiv⟩
  exact hd (hderiv.unique (kirwan_transfer_hasDerivAt_zero v t z hz hA hB hC i j))

end KempfNess.Realization
