import KempfNess.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Markov parameters and forward derivatives

`markov v k = C A^k B` uses the scripts' zero-based index; it is `h_(k+1)`
in reference notes Theorem 5.1. Matrix products retain arbitrary port dimensions.
The forward recurrences use exact arithmetic. Floating-point roundoff and the
scripts' packed band representation are separate obligations.
-/

namespace KempfNess

open Matrix

noncomputable def powerVariation {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ := ∑ j ∈ Finset.range k, A ^ j * E * A ^ (k - 1 - j)

@[simp] theorem powerVariation_zero {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) :
    powerVariation A E 0 = 0 := by simp [powerVariation]

theorem powerVariation_succ {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    powerVariation A E (k + 1) = powerVariation A E k * A + A ^ k * E := by
  simp only [powerVariation, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
    pow_zero, Matrix.mul_one, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have he : k - 1 - j + 1 = k - j := by have := Finset.mem_range.mp hj; omega
  rw [Matrix.mul_assoc (A ^ j * E), ← pow_succ, he]

theorem powerVariation_commutator {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    powerVariation A (X * A - A * X) k = X * A ^ k - A ^ k * X := by
  induction k with
  | zero => simp
  | succ k hk =>
      rw [powerVariation_succ, hk, pow_succ]
      noncomm_ring

theorem power_hasDerivAt_entry {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (E i j) t)
    (k : ℕ) (i j : Fin n) :
    HasDerivAt (fun s => (A s ^ k) i j) (powerVariation (A t) E k i j) t := by
  induction k generalizing i j with
  | zero => simpa using hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
  | succ k hk =>
      simpa only [pow_succ, powerVariation_succ] using
        hasDerivAt_matrix_mul (fun s => A s ^ k) A (powerVariation (A t) E k) E t
          hk hA i j

namespace Realization

noncomputable def markov {n m p : ℕ} (v : KempfNess.Realization n m p) (k : ℕ) :
    Matrix (Fin p) (Fin m) ℂ := v.C * v.A ^ k * v.B

noncomputable def markovVariation {n m p : ℕ} (v w : KempfNess.Realization n m p) (k : ℕ) :
    Matrix (Fin p) (Fin m) ℂ :=
  w.C * v.A ^ k * v.B + v.C * powerVariation v.A w.A k * v.B + v.C * v.A ^ k * w.B

theorem markovVariation_formula {n m p : ℕ} (v w : KempfNess.Realization n m p) (k : ℕ) :
    v.markovVariation w k = w.C * v.A ^ k * v.B +
      (∑ j ∈ Finset.range k, v.C * v.A ^ j * w.A * v.A ^ (k - 1 - j) * v.B) +
      v.C * v.A ^ k * w.B := by
  simp only [markovVariation, powerVariation, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

theorem markov_hasDerivAt_entry {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (w : KempfNess.Realization n m p) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (w.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (w.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (w.C i j) t)
    (k : ℕ) (i : Fin p) (j : Fin m) :
    HasDerivAt (fun s => (v s).markov k i j) ((v t).markovVariation w k i j) t := by
  have hpow := power_hasDerivAt_entry (fun s => (v s).A) w.A t hA k
  have hCP := hasDerivAt_matrix_mul (fun s => (v s).C) (fun s => (v s).A ^ k)
    w.C _ t hC hpow
  simpa only [markov, markovVariation, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc] using
    hasDerivAt_matrix_mul (fun s => (v s).C * (v s).A ^ k) (fun s => (v s).B)
      _ w.B t hCP hB i j

theorem markovVariation_orbitTangent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    v.markovVariation (v.orbitTangent X) k = 0 := by
  simp only [markovVariation, orbitTangent, powerVariation_commutator, Matrix.neg_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem gauge_markov_hasDerivAt_zero {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (((v t).orbitTangent X).B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (((v t).orbitTangent X).C i j) t)
    (k : ℕ) (i : Fin p) (j : Fin m) : HasDerivAt (fun s => (v s).markov k i j) 0 t := by
  simpa only [markovVariation_orbitTangent, Matrix.zero_apply] using
    markov_hasDerivAt_entry v ((v t).orbitTangent X) t hA hB hC k i j

theorem gauge_markov_constant {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (X : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (I : Set ℝ) (hI : Convex ℝ I)
    (hA : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).A i j)
      (((v t).orbitTangent (X t)).A i j) t)
    (hB : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).B i j)
      (((v t).orbitTangent (X t)).B i j) t)
    (hC : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).C i j)
      (((v t).orbitTangent (X t)).C i j) t)
    (k : ℕ) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) : (v a).markov k = (v b).markov k := by
  ext i j
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun s => (v s).markov k i j) 0 I t :=
    fun t ht => (gauge_markov_hasDerivAt_zero v (X t) t
      (hA t ht) (hB t ht) (hC t ht) k i j).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => (show ‖(0 : ℂ)‖ ≤ (0 : ℝ) by simp)) hI ha hb
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))).symm

noncomputable def forwardState {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ℕ → Matrix (Fin n) (Fin m) ℂ
  | 0 => v.B
  | k + 1 => v.A * v.forwardState k

theorem forwardState_eq {n m p : ℕ} (v : KempfNess.Realization n m p) (k : ℕ) :
    v.forwardState k = v.A ^ k * v.B := by
  induction k with
  | zero => simp [forwardState]
  | succ k hk => rw [forwardState, hk, pow_succ', Matrix.mul_assoc]

theorem forward_output_eq_markov {n m p : ℕ} (v : KempfNess.Realization n m p) (k : ℕ) :
    v.C * v.forwardState k = v.markov k := by rw [forwardState_eq, markov, Matrix.mul_assoc]

noncomputable def forwardVariation {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    ℕ → Matrix (Fin n) (Fin m) ℂ
  | 0 => w.B
  | k + 1 => v.A * v.forwardVariation w k + w.A * v.forwardState k

theorem forwardState_hasDerivAt_entry {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (w : KempfNess.Realization n m p) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (w.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (w.B i j) t)
    (k : ℕ) : ∀ i j,
    HasDerivAt (fun s => (v s).forwardState k i j) ((v t).forwardVariation w k i j) t := by
  induction k with
  | zero => exact hB
  | succ k hk =>
      intro i j
      simpa only [forwardState, forwardVariation, add_comm] using
        hasDerivAt_matrix_mul (fun s => (v s).A) (fun s => (v s).forwardState k)
          w.A ((v t).forwardVariation w k) t hA hk i j

noncomputable def forwardOutputVariation {n m p : ℕ}
    (v w : KempfNess.Realization n m p) (k : ℕ) : Matrix (Fin p) (Fin m) ℂ :=
  v.C * v.forwardVariation w k + w.C * v.forwardState k

theorem forward_jvp_hasDerivAt_entry {n m p : ℕ} (v : ℝ → KempfNess.Realization n m p)
    (w : KempfNess.Realization n m p) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (w.A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (w.B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (w.C i j) t)
    (k : ℕ) (i : Fin p) (j : Fin m) :
    HasDerivAt (fun s => (v s).markov k i j) ((v t).forwardOutputVariation w k i j) t := by
  have hP := forwardState_hasDerivAt_entry v w t hA hB k
  simpa only [forward_output_eq_markov, forwardOutputVariation, add_comm] using
    hasDerivAt_matrix_mul (fun s => (v s).C) (fun s => (v s).forwardState k)
      w.C ((v t).forwardVariation w k) t hC hP i j

end Realization
end KempfNess
