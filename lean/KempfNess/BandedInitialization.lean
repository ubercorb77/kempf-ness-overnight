import KempfNess.PackedCalculus
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix
import Mathlib.Tactic

/-! The actual maximum-row-radius initialization contracts all natural powers in every positive finite dimension. -/

namespace KempfNess.BandedTransient

open Matrix
open scoped Matrix.Norms.Operator

noncomputable def gershgorinRow {n : ℕ} (d : PackedTridiagonal n)
    (i : Fin (n+1)) : ℝ :=
  ‖d.main i‖ + Fin.cases (motive := fun _ => ℝ) 0 (fun j => ‖d.sub j‖) i +
    Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => ‖d.sup j‖) i

theorem gershgorinRow_nonneg {n : ℕ} (d : PackedTridiagonal n) (i : Fin (n+1)) :
    0 ≤ gershgorinRow d i := by
  have hs : (0 : ℝ) ≤ Fin.cases (motive := fun _ => ℝ) 0 (fun j => ‖d.sub j‖) i := by
    cases i using Fin.cases <;> simp
  have hu : (0 : ℝ) ≤ Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => ‖d.sup j‖) i := by
    cases i using Fin.lastCases <;> simp
  exact add_nonneg (add_nonneg (norm_nonneg _) hs) hu

noncomputable def maximumRadius {n : ℕ} (d : PackedTridiagonal n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (gershgorinRow d)

theorem gershgorinRow_le_maximum {n : ℕ} (d : PackedTridiagonal n) (i : Fin (n+1)) :
    gershgorinRow d i ≤ maximumRadius d :=
  Finset.le_sup' (gershgorinRow d) (Finset.mem_univ i)

theorem maximumRadius_nonneg {n : ℕ} (d : PackedTridiagonal n) : 0 ≤ maximumRadius d :=
  (gershgorinRow_nonneg d 0).trans (gershgorinRow_le_maximum d 0)

theorem packed_matvec_row_bound {n : ℕ} (d : PackedTridiagonal n)
    (x : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    ‖d.matvec x i‖ ≤ gershgorinRow d i * ‖x‖ := by
  have hm : ‖d.main i * x i‖ ≤ ‖d.main i‖ * ‖x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)
  have hs : ‖Fin.cases (motive := fun _ => ℂ) 0 (fun j => d.sub j * x j.castSucc) i‖ ≤
      Fin.cases (motive := fun _ => ℝ) 0 (fun j => ‖d.sub j‖) i * ‖x‖ := by
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cases_succ, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) (norm_nonneg _)
  have hu : ‖Fin.lastCases (motive := fun _ => ℂ) 0 (fun j => d.sup j * x j.succ) i‖ ≤
      Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => ‖d.sup j‖) i * ‖x‖ := by
    cases i using Fin.lastCases with
    | last => simp
    | cast j =>
      simp only [Fin.lastCases_castSucc, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) (norm_nonneg _)
  unfold PackedTridiagonal.matvec gershgorinRow
  calc
    _ ≤ ‖d.main i * x i + Fin.cases (motive := fun _ => ℂ) 0 (fun j => d.sub j * x j.castSucc) i‖ +
        ‖Fin.lastCases (motive := fun _ => ℂ) 0 (fun j => d.sup j * x j.succ) i‖ := norm_add_le _ _
    _ ≤ (‖d.main i * x i‖ + ‖Fin.cases (motive := fun _ => ℂ) 0 (fun j => d.sub j * x j.castSucc) i‖) +
        ‖Fin.lastCases (motive := fun _ => ℂ) 0 (fun j => d.sup j * x j.succ) i‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ ≤ (‖d.main i‖ + Fin.cases (motive := fun _ => ℝ) 0 (fun j => ‖d.sub j‖) i +
        Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => ‖d.sup j‖) i) * ‖x‖ := by nlinarith

theorem packed_matvec_bound {n : ℕ} (d : PackedTridiagonal n)
    (x : Fin (n+1) → ℂ) : ‖d.decode *ᵥ x‖ ≤ maximumRadius d * ‖x‖ := by
  rw [PackedTridiagonal.decode_mulVec]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (maximumRadius_nonneg d) (norm_nonneg x))).mpr
  intro i
  exact (packed_matvec_row_bound d x i).trans
    (mul_le_mul_of_nonneg_right (gershgorinRow_le_maximum d i) (norm_nonneg x))

noncomputable def initialized {n : ℕ} (d : PackedTridiagonal n) : PackedTridiagonal n :=
  let s : ℂ := (((7/10 : ℝ) / maximumRadius d : ℝ) : ℂ)
  ⟨s • d.sub, s • d.main, s • d.sup⟩

theorem initialized_decode {n : ℕ} (d : PackedTridiagonal n) :
    (initialized d).decode = (((7/10 : ℝ) / maximumRadius d : ℝ) : ℂ) • d.decode :=
  PackedTridiagonal.decode_smul d _

theorem initialized_matvec_bound {n : ℕ} (d : PackedTridiagonal n)
    (hR : 0 < maximumRadius d) (x : Fin (n+1) → ℂ) :
    ‖(initialized d).decode *ᵥ x‖ ≤ (7/10 : ℝ) * ‖x‖ := by
  have hs : (0 : ℝ) ≤ (7/10 : ℝ) / maximumRadius d := div_nonneg (by norm_num) hR.le
  rw [initialized_decode, Matrix.smul_mulVec_assoc, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs]
  calc
    _ ≤ ((7/10 : ℝ) / maximumRadius d) * (maximumRadius d * ‖x‖) :=
      mul_le_mul_of_nonneg_left (packed_matvec_bound d x) hs
    _ = (7/10 : ℝ) * ‖x‖ := by field_simp [ne_of_gt hR]; ring

theorem initialized_eigenvalue_bound {n : ℕ} (d : PackedTridiagonal n)
    (hR : 0 < maximumRadius d) (z : ℂ)
    (hz : Module.End.HasEigenvalue (Matrix.toLin' (initialized d).decode) z) :
    ‖z‖ ≤ (7/10 : ℝ) := by
  obtain ⟨x, hx, hx0⟩ := hz.exists_hasEigenvector
  have he : (initialized d).decode *ᵥ x = z • x := Module.End.mem_eigenspace_iff.mp hx
  have hb := initialized_matvec_bound d hR x
  rw [he, norm_smul] at hb
  exact (mul_le_mul_right (norm_pos_iff.mpr hx0)).mp hb

theorem initialized_power_bound {n : ℕ} (d : PackedTridiagonal n)
    (hR : 0 < maximumRadius d) (k : ℕ) (x : Fin (n+1) → ℂ) :
    ‖((initialized d).decode)^k *ᵥ x‖ ≤ (7/10 : ℝ)^k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      _ ≤ (7/10 : ℝ) * ‖(initialized d).decode^k *ᵥ x‖ := initialized_matvec_bound d hR _
      _ ≤ (7/10 : ℝ) * ((7/10 : ℝ)^k * ‖x‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (7/10 : ℝ)^(k+1) * ‖x‖ := by rw [pow_succ]; ring

end KempfNess.BandedTransient
