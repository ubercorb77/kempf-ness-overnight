import KempfNess.MinimalOpen
import KempfNess.TransferFibers
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-!
# Gauge-covariant reachable frames

Fixed finite combinations of reachable columns transform by left multiplication
under gauge changes. The frame map is complex smooth. Its identity fiber meets
each minimal transfer fiber at most once, so it provides a faithful gauge-fixing
condition for the quotient construction in all state and port dimensions.
-/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

theorem reachableColumn_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (index : ℕ × Fin m) :
    (gauge g v).reachableColumn index = (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ
      v.reachableColumn index := by
  change (((conjugate g v.A) ^ index.1) *
    ((g : Matrix (Fin n) (Fin n) ℂ) * v.B)).col index.2 =
      ((g : Matrix (Fin n) (Fin n) ℂ) * (v.A ^ index.1 * v.B)).col index.2
  rw [← conjugate_pow]
  simp only [conjugate, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      (↑g : Matrix (Fin n) (Fin n) ℂ), Units.inv_mul, Matrix.one_mul]

theorem reachMap_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (c : (ℕ × Fin m) →₀ ℂ) :
    (gauge g v).reachMap c = (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v.reachMap c := by
  have he : (gauge g v).reachMap =
      (g : Matrix (Fin n) (Fin n) ℂ).mulVecLin.comp v.reachMap := by
    apply Finsupp.lhom_ext
    intro index a
    simp only [reachMap_single, LinearMap.comp_apply, map_smul,
      Matrix.mulVecLin_apply, reachableColumn_gauge]
  exact LinearMap.congr_fun he c

theorem reachFrame_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    (gauge g v).reachFrame c = (g : Matrix (Fin n) (Fin n) ℂ) * v.reachFrame c := by
  ext i j
  change (gauge g v).reachMap (c j) i = _
  rw [reachMap_gauge]
  rfl

theorem complex_contDiff_state_power (n m p : ℕ) (k : ℕ) (i j : Fin n) :
    ContDiff ℂ ⊤ (fun x : Ambient n m p => (x.1 ^ k) i j) := by
  induction k generalizing i j with
  | zero => simpa only [pow_zero] using (contDiff_const :
      ContDiff ℂ ⊤ (fun _ : Ambient n m p => (1 : Matrix (Fin n) (Fin n) ℂ) i j))
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact ContDiff.sum (fun q _ => (ih i q).mul (by fun_prop))

theorem complex_contDiff_reachable_coordinates (n m p : ℕ) (index : ℕ × Fin m) :
    ContDiff ℂ ⊤ (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).reachableColumn index) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℂ ⊤ (fun x : Ambient n m p => (x.1 ^ index.1 * x.2.1) i index.2)
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun q _ =>
    (complex_contDiff_state_power n m p index.1 i q).mul (by fun_prop))

theorem complex_contDiff_reachMap_coordinates (n m p : ℕ) (c : (ℕ × Fin m) →₀ ℂ) :
    ContDiff ℂ ⊤ (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).reachMap c) := by
  simp only [reachMap, Finsupp.linearCombination_apply, Finsupp.sum]
  exact ContDiff.sum (fun index _ =>
    contDiff_const.smul (complex_contDiff_reachable_coordinates n m p index))

theorem complex_contDiff_reachFrame_coordinates (n m p : ℕ)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContDiff ℂ ⊤ (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).reachFrame c) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact (contDiff_apply ℂ ℂ i).comp (complex_contDiff_reachMap_coordinates n m p (c j))

theorem eq_of_identity_reachFrame_transfer_eq {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (hv : v.Minimal)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hvc : v.reachFrame c = 1)
    (hwc : w.reachFrame c = 1) (hH : v.rationalTransfer = w.rationalTransfer) : v = w := by
  obtain ⟨g, hg, _⟩ := existsUnique_gauge_of_rationalTransfer_eq v w hv hH
  have hframe := reachFrame_gauge v g c
  rw [hg, hvc, hwc, Matrix.mul_one] at hframe
  have he : g = 1 := Units.ext hframe.symm
  simpa only [he, gauge_one] using hg

end KempfNess.Realization
