import KempfNess.ReachFrameGauge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth normalization by a reachable frame

On the open set where a fixed reachable frame is invertible, its inverse gives
an actual gauge transformation to the identity-frame slice. Normalization is
complex smooth, preserves minimality and rational transfer, and separates
minimal transfer fibers. No claim is made at singular frames.
-/

namespace KempfNess

open Matrix
open scoped Matrix.Norms.Elementwise

theorem complex_contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (M : E → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, ContDiff ℂ ⊤ (fun x => M x i j)) :
    ContDiff ℂ ⊤ (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  fun_prop

theorem complex_contDiff_matrix_adjugate_entry {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (M : E → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, ContDiff ℂ ⊤ (fun x => M x i j)) (i j : Fin n) :
    ContDiff ℂ ⊤ (fun x => (M x).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply complex_contDiff_matrix_det
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_apply]
    exact contDiff_const
  · simpa [Matrix.updateRow_apply, ha] using hM a b

theorem complex_contDiffAt_matrix_inv_entry {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (M : E → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, ContDiff ℂ ⊤ (fun x => M x i j)) (x : E)
    (hdet : (M x).det ≠ 0) (i j : Fin n) :
    ContDiffAt ℂ ⊤ (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((complex_contDiff_matrix_det M hM).contDiffAt.inv hdet).mul
    (complex_contDiff_matrix_adjugate_entry M hM i j).contDiffAt

namespace Realization

noncomputable def reachFrameUnit {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : (v.reachFrame c).det ≠ 0) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hc)).unit

theorem reachFrameUnit_val {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : (v.reachFrame c).det ≠ 0) :
    (v.reachFrameUnit c hc : Matrix (Fin n) (Fin n) ℂ) = v.reachFrame c :=
  IsUnit.unit_spec _

noncomputable def frameNormalize {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) : KempfNess.Realization n m p :=
  ⟨(v.reachFrame c)⁻¹ * v.A * v.reachFrame c, (v.reachFrame c)⁻¹ * v.B,
    v.C * v.reachFrame c⟩

theorem frameNormalize_eq_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : (v.reachFrame c).det ≠ 0) :
    v.frameNormalize c = gauge (v.reachFrameUnit c hc)⁻¹ v := by
  simp only [frameNormalize, gauge, conjugate, inv_inv,
    Matrix.coe_units_inv, reachFrameUnit_val]

theorem frameNormalize_reachFrame {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : (v.reachFrame c).det ≠ 0) :
    (v.frameNormalize c).reachFrame c = 1 := by
  rw [frameNormalize_eq_gauge v c hc, reachFrame_gauge,
    ← reachFrameUnit_val v c hc, Units.inv_mul]

theorem frameNormalize_minimal {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (hc : (v.reachFrame c).det ≠ 0) : (v.frameNormalize c).Minimal := by
  rw [frameNormalize_eq_gauge v c hc]
  exact minimal_gauge v hv _

theorem frameNormalize_rationalTransfer {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : (v.reachFrame c).det ≠ 0) :
    (v.frameNormalize c).rationalTransfer = v.rationalTransfer := by
  rw [frameNormalize_eq_gauge v c hc, rationalTransfer_gauge]

theorem frameNormalize_reconstruction {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : (v.reachFrame c).det ≠ 0) :
    gauge (v.reachFrameUnit c hc) (v.frameNormalize c) = v := by
  rw [frameNormalize_eq_gauge v c hc, ← gauge_mul, mul_inv_cancel, gauge_one]

theorem frameNormalize_fixes {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    v.frameNormalize c = v := by
  unfold frameNormalize
  rw [hc, inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

theorem reachFrame_det_ne_zero_gauge_iff {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((gauge g v).reachFrame c).det ≠ 0 ↔ (v.reachFrame c).det ≠ 0 := by
  have hg : (g : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  rw [reachFrame_gauge, Matrix.det_mul, mul_ne_zero_iff]
  exact and_iff_right hg

theorem frameNormalize_eq_iff_transfer_eq {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : (v.reachFrame c).det ≠ 0)
    (hcw : (w.reachFrame c).det ≠ 0) :
    v.frameNormalize c = w.frameNormalize c ↔ v.rationalTransfer = w.rationalTransfer := by
  constructor
  · intro h
    rw [← frameNormalize_rationalTransfer v c hc,
      ← frameNormalize_rationalTransfer w c hcw, h]
  · intro h
    apply eq_of_identity_reachFrame_transfer_eq _ _ (frameNormalize_minimal v hv c hc) c
      (frameNormalize_reachFrame v c hc) (frameNormalize_reachFrame w c hcw)
    simpa only [frameNormalize_rationalTransfer v c hc,
      frameNormalize_rationalTransfer w c hcw] using h

theorem frameNormalize_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Minimal) (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (hc : (v.reachFrame c).det ≠ 0) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).frameNormalize c = v.frameNormalize c := by
  apply (frameNormalize_eq_iff_transfer_eq _ _ (minimal_gauge v hv g) c
    ((reachFrame_det_ne_zero_gauge_iff v c g).mpr hc) hc).mpr
  exact rationalTransfer_gauge v g

noncomputable def frameNormalizeCoordinates {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (x : Ambient n m p) : Ambient n m p :=
  (((coordinateEquiv n m p).symm x).frameNormalize c).coordinates

theorem frameNormalizeCoordinates_contDiffAt {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (x : Ambient n m p)
    (hc : (((coordinateEquiv n m p).symm x).reachFrame c).det ≠ 0) :
    ContDiffAt ℂ ⊤ (frameNormalizeCoordinates c) x := by
  let F : Ambient n m p → Matrix (Fin n) (Fin n) ℂ :=
    fun y => ((coordinateEquiv n m p).symm y).reachFrame c
  have hF : ∀ i j, ContDiff ℂ ⊤ (fun y => F y i j) := fun i j =>
    (contDiff_apply_apply ℂ ℂ i j).comp (complex_contDiff_reachFrame_coordinates n m p c)
  have hi : ∀ i j, ContDiffAt ℂ ⊤ (fun y => (F y)⁻¹ i j) x :=
    complex_contDiffAt_matrix_inv_entry F hF x hc
  have hA : ∀ i j, ContDiffAt ℂ ⊤ (fun y : Ambient n m p => y.1 i j) x :=
    fun i j => ((contDiff_apply_apply ℂ ℂ i j).comp contDiff_fst).contDiffAt
  have hB : ∀ i j, ContDiffAt ℂ ⊤ (fun y : Ambient n m p => y.2.1 i j) x :=
    fun i j => ((contDiff_apply_apply ℂ ℂ i j).comp contDiff_snd.fst).contDiffAt
  have hC : ∀ i j, ContDiffAt ℂ ⊤ (fun y : Ambient n m p => y.2.2 i j) x :=
    fun i j => ((contDiff_apply_apply ℂ ℂ i j).comp contDiff_snd.snd).contDiffAt
  change ContDiffAt ℂ ⊤ (fun y : Ambient n m p =>
    ((F y)⁻¹ * y.1 * F y, (F y)⁻¹ * y.2.1, y.2.2 * F y)) x
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum (fun q _ =>
      (ContDiffAt.sum (fun r _ => (hi i r).mul (hA r q))).mul (hF q j).contDiffAt)
  · apply ContDiffAt.prodMk
    · apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro j
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum (fun q _ => (hi i q).mul (hB q j))
    · apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro j
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum (fun q _ => (hC i q).mul (hF q j).contDiffAt)

end Realization
end KempfNess
