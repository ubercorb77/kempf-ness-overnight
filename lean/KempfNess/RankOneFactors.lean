import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
import KempfNess.ConformalEnergy

/-! Rank-one complex residues have normalized factors with positive Frobenius scale. -/

namespace KempfNess.Modal

open Matrix

theorem rank_one_exists_factors {m p : ℕ} (R : Matrix (Fin p) (Fin m) ℂ)
    (hR : R.rank = 1) :
    ∃ c : Fin p → ℂ, ∃ b : Fin m → ℂ,
      c ≠ 0 ∧ b ≠ 0 ∧ ∀ i j, R i j = c i * b j := by
  classical
  have hR0 : R ≠ 0 := by
    intro h
    have h01 : (0 : ℕ) = 1 := by simpa only [h, Matrix.rank_zero] using hR
    exact Nat.zero_ne_one h01
  obtain ⟨i, j, hij⟩ : ∃ i j, R i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hR0 (by ext i j; exact h i j)
  let L := R.mulVecLin
  let w (k : Fin m) : LinearMap.range L :=
    ⟨R.col k, ⟨Pi.single k 1, by simpa only [L, Matrix.mulVecLin_apply] using Matrix.mulVec_single_one R k⟩⟩
  have hw : w j ≠ 0 := by
    intro h
    exact hij (congrArg (fun x : LinearMap.range L => x.val i) h)
  have hs : ∀ k : Fin m, ∃ a : ℂ, a • w j = w k :=
    fun k => exists_smul_eq_of_finrank_eq_one hR hw (w k)
  choose b hb using hs
  have he : ∀ a k, R a k = R a j * b k := by
    intro a k
    have h := congrArg (fun x : LinearMap.range L => x.val a) (hb k)
    change b k * R a j = R a k at h
    exact h.symm.trans (mul_comm _ _)
  refine ⟨R.col j, b, ?_, ?_, he⟩
  · intro h
    exact hij (congrFun h i)
  · intro h
    apply hR0
    ext a k
    simpa only [h, Pi.zero_apply, mul_zero, Matrix.zero_apply] using he a k

noncomputable def vectorSqSize {d : ℕ} (c : Fin d → ℂ) : ℝ :=
  ∑ i, Complex.normSq (c i)

theorem vectorSqSize_nonneg {d : ℕ} (c : Fin d → ℂ) : 0 ≤ vectorSqSize c :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem vectorSqSize_pos_iff {d : ℕ} (c : Fin d → ℂ) : 0 < vectorSqSize c ↔ c ≠ 0 := by
  constructor
  · intro h hc
    rw [hc] at h
    simp [vectorSqSize] at h
  · intro hc
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hc (funext h)
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

theorem vectorSqSize_smul {d : ℕ} (a : ℂ) (c : Fin d → ℂ) :
    vectorSqSize (a • c) = Complex.normSq a * vectorSqSize c := by
  simp only [vectorSqSize, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem rank_one_exists_normalized_factors {m p : ℕ} (R : Matrix (Fin p) (Fin m) ℂ)
    (hR : R.rank = 1) :
    ∃ σ : ℝ, ∃ c : Fin p → ℂ, ∃ b : Fin m → ℂ,
      0 < σ ∧ vectorSqSize c = 1 ∧ vectorSqSize b = 1 ∧
      (∀ i j, R i j = (σ : ℂ) * c i * b j) ∧
      σ = Real.sqrt (KempfNess.frobenius R R).re := by
  obtain ⟨c, b, hc, hb, he⟩ := rank_one_exists_factors R hR
  have hcpos := (vectorSqSize_pos_iff c).mpr hc
  have hbpos := (vectorSqSize_pos_iff b).mpr hb
  let r := Real.sqrt (vectorSqSize c)
  let s := Real.sqrt (vectorSqSize b)
  have hr : 0 < r := Real.sqrt_pos.mpr hcpos
  have hs : 0 < s := Real.sqrt_pos.mpr hbpos
  have hr2 : r * r = vectorSqSize c := by
    simpa only [r, pow_two] using Real.sq_sqrt hcpos.le
  have hs2 : s * s = vectorSqSize b := by
    simpa only [s, pow_two] using Real.sq_sqrt hbpos.le
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hf : (KempfNess.frobenius R R).re = vectorSqSize c * vectorSqSize b := by
    simp only [KempfNess.frobenius_self_re, he, Complex.normSq_mul,
      vectorSqSize, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  refine ⟨r * s, (r : ℂ)⁻¹ • c, (s : ℂ)⁻¹ • b, mul_pos hr hs, ?_, ?_, ?_, ?_⟩
  · rw [vectorSqSize_smul, Complex.normSq_inv, Complex.normSq_ofReal, hr2,
      inv_mul_cancel₀ hcpos.ne']
  · rw [vectorSqSize_smul, Complex.normSq_inv, Complex.normSq_ofReal, hs2,
      inv_mul_cancel₀ hbpos.ne']
  · intro i j
    rw [he i j]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    field_simp [hrC, hsC]
    ring
  · have hsq : (r * s) ^ 2 = (KempfNess.frobenius R R).re := by
      rw [hf, mul_pow]
      simp only [pow_two, hr2, hs2]
    rw [← hsq, Real.sqrt_sq (mul_pos hr hs).le]

end KempfNess.Modal
