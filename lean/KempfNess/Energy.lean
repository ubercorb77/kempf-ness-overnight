import KempfNess.Gram
import KempfNess.Minimality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Frobenius energy, definiteness and duality

The energy is the real part of the complex Frobenius self-pairing. Its entrywise
sum-of-squares formula is proved, fixing the normalization in the reference notes.
-/

namespace KempfNess

open Matrix

theorem frobenius_self_re {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    (frobenius M M).re = ∑ i, ∑ j, Complex.normSq (M i j) := by
  simp only [frobenius, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem frobenius_self_re_norm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    (frobenius M M).re = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp only [frobenius_self_re, Complex.normSq_eq_norm_sq]

theorem frobenius_self_re_nonneg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    0 ≤ (frobenius M M).re := by
  rw [frobenius_self_re]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))

theorem frobenius_self_re_eq_zero_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    (frobenius M M).re = 0 ↔ M = 0 := by
  rw [frobenius_self_re]
  constructor
  · intro h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (M i j)))).mp h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (M i j))).mp (hi i (Finset.mem_univ i))
    exact Complex.normSq_eq_zero.mp (hj j (Finset.mem_univ j))
  · rintro rfl
    simp

theorem frobenius_star_comm {n m : ℕ} (M N : Matrix (Fin n) (Fin m) ℂ) :
    star (frobenius M N) = frobenius N M := by
  simp only [frobenius, star_sum, StarMul.star_mul, star_star]

theorem frobenius_conjTranspose {n m : ℕ} (M N : Matrix (Fin n) (Fin m) ℂ) :
    frobenius Mᴴ Nᴴ = star (frobenius M N) := by
  simp only [frobenius, Matrix.conjTranspose_apply, star_star, star_sum, StarMul.star_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

namespace Realization

noncomputable def energy {n m p : ℕ} (v : KempfNess.Realization n m p) : ℝ :=
  (v.frobenius v).re

theorem energy_eq_sum_norm_sq {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.energy = (∑ i, ∑ j, ‖v.A i j‖ ^ 2) + (∑ i, ∑ j, ‖v.B i j‖ ^ 2) +
      (∑ i, ∑ j, ‖v.C i j‖ ^ 2) := by
  simp only [energy, frobenius, Complex.add_re, frobenius_self_re_norm]

theorem energy_eq_trace {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.energy = (Matrix.trace (v.Aᴴ * v.A) + Matrix.trace (v.Bᴴ * v.B) +
      Matrix.trace (v.Cᴴ * v.C)).re := by
  simp only [energy, frobenius, frobenius_eq_trace]

theorem energy_nonneg {n m p : ℕ} (v : KempfNess.Realization n m p) : 0 ≤ v.energy := by
  simp only [energy, frobenius, Complex.add_re]
  exact add_nonneg (add_nonneg (frobenius_self_re_nonneg _) (frobenius_self_re_nonneg _))
    (frobenius_self_re_nonneg _)

@[simp] theorem zeroSystem_energy (n m p : ℕ) : (zeroSystem n m p).energy = 0 := by
  simp [energy, frobenius, KempfNess.frobenius, zeroSystem]

theorem energy_eq_zero_iff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.energy = 0 ↔ v = zeroSystem n m p := by
  constructor
  · intro h
    have ha := frobenius_self_re_nonneg v.A
    have hb := frobenius_self_re_nonneg v.B
    have hc := frobenius_self_re_nonneg v.C
    simp only [energy, frobenius, Complex.add_re] at h
    have hA : v.A = 0 := (frobenius_self_re_eq_zero_iff v.A).mp (by linarith)
    have hB : v.B = 0 := (frobenius_self_re_eq_zero_iff v.B).mp (by linarith)
    have hC : v.C = 0 := (frobenius_self_re_eq_zero_iff v.C).mp (by linarith)
    cases v
    simp_all [zeroSystem]
  · rintro rfl
    exact zeroSystem_energy n m p

theorem energy_pos_iff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    0 < v.energy ↔ v ≠ zeroSystem n m p := by
  rw [lt_iff_le_and_ne]
  simp only [energy_nonneg, true_and, ne_eq, eq_comm (a := (0 : ℝ)), energy_eq_zero_iff]

theorem energy_transpose {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.transpose.energy = v.energy := by
  simp only [energy, frobenius_transpose]

theorem frobenius_dual {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.dual.frobenius w.dual = star (v.frobenius w) := by
  simp only [frobenius, dual, KempfNess.frobenius_conjTranspose, star_add]
  ring

theorem energy_dual {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.dual.energy = v.energy := by
  simp [energy, frobenius_dual]

noncomputable def add {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    KempfNess.Realization n m p := ⟨v.A + w.A, v.B + w.B, v.C + w.C⟩

noncomputable def smul {n m p : ℕ} (a : ℂ) (v : KempfNess.Realization n m p) :
    KempfNess.Realization n m p := ⟨a • v.A, a • v.B, a • v.C⟩

theorem dual_add {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    (v.add w).dual = v.dual.add w.dual := by
  simp [add, dual, Matrix.conjTranspose_add]

theorem dual_smul {n m p : ℕ} (a : ℂ) (v : KempfNess.Realization n m p) :
    (v.smul a).dual = v.dual.smul (star a) := by
  simp [smul, dual, Matrix.conjTranspose_smul]

theorem gram_self_re_pos {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X ≠ 0) :
    0 < (v.gram X X).re := by
  apply (energy_pos_iff (v.orbitTangent X)).mpr
  intro h
  apply hX
  exact orbitTangent_kernel_trivial v hv X
    (congrArg KempfNess.Realization.A h) (congrArg KempfNess.Realization.B h)

end Realization
end KempfNess
