import KempfNess.TransferFibers
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Finite block Hankel factorization and explicit invertible state transport for exact recovery. -/

namespace KempfNess.HoKalman

open Matrix

noncomputable def observations {n m p : ℕ} (v : Realization n m p) (L : ℕ) :
    Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ :=
  fun i j => (v.C * v.A ^ i.1.val) i.2 j

noncomputable def reachability {n m p : ℕ} (v : Realization n m p) (M : ℕ) :
    Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ :=
  fun i j => (v.A ^ j.1.val * v.B) i j.2

noncomputable def hankel {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (L M s : ℕ) : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ :=
  fun i j => h (i.1.val + j.1.val + s) i.2 j.2

theorem observations_first {n m p L : ℕ} (v : Realization n m p)
    (a : Fin p) (j : Fin n) : observations v L (0, a) j = v.C a j := by
  simp [observations]

theorem reachability_first {n m p M : ℕ} (v : Realization n m p)
    (i : Fin n) (b : Fin m) : reachability v M i (0, b) = v.B i b := by
  simp [reachability]

theorem observations_mul_power {n m p L : ℕ} (v : Realization n m p)
    (s : ℕ) (i : Fin (L + 1) × Fin p) (j : Fin n) :
    (observations v L * v.A ^ s) i j = (v.C * v.A ^ (i.1.val + s)) i.2 j := by
  change ((v.C * v.A ^ i.1.val) * v.A ^ s) i.2 j = _
  rw [Matrix.mul_assoc, ← pow_add]

theorem shifted_factorization {n m p : ℕ} (v : Realization n m p) (L M s : ℕ) :
    observations v L * v.A ^ s * reachability v M = hankel v.markov L M s := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [observations_mul_power, reachability]
  change ((v.C * v.A ^ (i.1.val + s)) * (v.A ^ j.1.val * v.B)) i.2 j.2 = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc v.C, ← pow_add]
  simp only [hankel, Realization.markov]
  rw [show i.1.val + s + j.1.val = i.1.val + j.1.val + s by omega]

theorem factorization {n m p : ℕ} (v : Realization n m p) (L M : ℕ) :
    observations v L * reachability v M = hankel v.markov L M 0 := by
  simpa using shifted_factorization v L M 0

theorem shifted_once_factorization {n m p : ℕ} (v : Realization n m p) (L M : ℕ) :
    observations v L * v.A * reachability v M = hankel v.markov L M 1 := by
  simpa using shifted_factorization v L M 1

theorem state_inverse {n m p L M : ℕ} (v : Realization n m p)
    (O : Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ)
    (left : Matrix (Fin n) (Fin (L + 1) × Fin p) ℂ)
    (right : Matrix (Fin (M + 1) × Fin m) (Fin n) ℂ)
    (hfac : O * R = hankel v.markov L M 0)
    (hleft : left * O = 1) (hright : R * right = 1) :
    (left * observations v L) * (reachability v M * right) = 1 := by
  calc
    _ = left * (observations v L * reachability v M) * right := by
      simp only [Matrix.mul_assoc]
    _ = left * (O * R) * right := by rw [factorization, hfac]
    _ = 1 := by rw [← Matrix.mul_assoc left O, hleft, Matrix.one_mul, hright]

noncomputable def stateGauge {n m p L M : ℕ} (v : Realization n m p)
    (O : Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ)
    (left : Matrix (Fin n) (Fin (L + 1) × Fin p) ℂ)
    (right : Matrix (Fin (M + 1) × Fin m) (Fin n) ℂ)
    (hfac : O * R = hankel v.markov L M 0)
    (hleft : left * O = 1) (hright : R * right = 1) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := left * observations v L
  inv := reachability v M * right
  val_inv := state_inverse v O R left right hfac hleft hright
  inv_val := Matrix.mul_eq_one_comm.mp (state_inverse v O R left right hfac hleft hright)

noncomputable def recover {n m p L M : ℕ}
    (O : Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ)
    (H1 : Matrix (Fin (L + 1) × Fin p) (Fin (M + 1) × Fin m) ℂ)
    (left : Matrix (Fin n) (Fin (L + 1) × Fin p) ℂ)
    (right : Matrix (Fin (M + 1) × Fin m) (Fin n) ℂ) : Realization n m p :=
  ⟨left * H1 * right, fun i b => R i (0, b), fun a j => O (0, a) j⟩

theorem factor_reachability {n m p L M : ℕ} (v : Realization n m p)
    (O : Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ)
    (left : Matrix (Fin n) (Fin (L + 1) × Fin p) ℂ)
    (hfac : O * R = hankel v.markov L M 0) (hleft : left * O = 1) :
    R = (left * observations v L) * reachability v M := by
  calc
    R = left * (O * R) := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
    _ = _ := by rw [hfac, ← factorization, Matrix.mul_assoc]

theorem factor_observations {n m p L M : ℕ} (v : Realization n m p)
    (O : Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ)
    (right : Matrix (Fin (M + 1) × Fin m) (Fin n) ℂ)
    (hfac : O * R = hankel v.markov L M 0) (hright : R * right = 1) :
    O = observations v L * (reachability v M * right) := by
  calc
    O = (O * R) * right := by rw [Matrix.mul_assoc, hright, Matrix.mul_one]
    _ = _ := by rw [hfac, ← factorization, Matrix.mul_assoc]

theorem recover_eq_gauge {n m p L M : ℕ} (v : Realization n m p)
    (O : Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ)
    (left : Matrix (Fin n) (Fin (L + 1) × Fin p) ℂ)
    (right : Matrix (Fin (M + 1) × Fin m) (Fin n) ℂ)
    (hfac : O * R = hankel v.markov L M 0)
    (hleft : left * O = 1) (hright : R * right = 1) :
    recover O R (hankel v.markov L M 1) left right =
      Realization.gauge (stateGauge v O R left right hfac hleft hright) v := by
  have hR := factor_reachability v O R left hfac hleft
  have hO := factor_observations v O R right hfac hright
  unfold recover Realization.gauge Realization.conjugate
  change Realization.mk _ _ _ = Realization.mk
    ((left * observations v L) * v.A * (reachability v M * right))
    ((left * observations v L) * v.B) (v.C * (reachability v M * right))
  congr 1
  · rw [← shifted_once_factorization]
    simp only [Matrix.mul_assoc]
  · ext i b
    conv_lhs => rw [hR]
    simp only [Matrix.mul_apply, reachability_first]
  · ext a j
    conv_lhs => rw [hO]
    simp only [Matrix.mul_apply, observations_first]

theorem recover_markov {n m p L M : ℕ} (v : Realization n m p)
    (O : Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ)
    (left : Matrix (Fin n) (Fin (L + 1) × Fin p) ℂ)
    (right : Matrix (Fin (M + 1) × Fin m) (Fin n) ℂ)
    (hfac : O * R = hankel v.markov L M 0)
    (hleft : left * O = 1) (hright : R * right = 1) (k : ℕ) :
    (recover O R (hankel v.markov L M 1) left right).markov k = v.markov k := by
  rw [recover_eq_gauge v O R left right hfac hleft hright, Realization.markov_gauge]

theorem recover_transfer {n m p L M : ℕ} (v : Realization n m p)
    (O : Matrix (Fin (L + 1) × Fin p) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin (M + 1) × Fin m) ℂ)
    (left : Matrix (Fin n) (Fin (L + 1) × Fin p) ℂ)
    (right : Matrix (Fin (M + 1) × Fin m) (Fin n) ℂ)
    (hfac : O * R = hankel v.markov L M 0)
    (hleft : left * O = 1) (hright : R * right = 1) :
    (recover O R (hankel v.markov L M 1) left right).rationalTransfer =
      v.rationalTransfer := by
  rw [recover_eq_gauge v O R left right hfac hleft hright, Realization.rationalTransfer_gauge]

end KempfNess.HoKalman
