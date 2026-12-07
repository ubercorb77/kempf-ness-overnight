import KempfNess.GaussNewtonOperator

/-!
# The capped conjugate-gradient recurrence and its actual residual

The state and update order match scale_gn.py: Ap, alpha, iterate, residual,
new residual norm, stopping test, then beta and the next direction. A positive
operator, positive threshold and nonzero initial right-hand side imply all
executed divisions are safe. The returned residual and stopping condition are
proved, without claiming convergence before the iteration cap.
-/

namespace KempfNess.ConjugateGradient

open GaussNewton

abbrev Vector (N : ℕ) := Fin N → ℂ

noncomputable def pair {N : ℕ} (x y : Vector N) : ℝ := (dot x y).re

theorem pair_comm {N : ℕ} (x y : Vector N) : pair x y = pair y x := dot_re_swap x y

theorem pair_add_left {N : ℕ} (x y z : Vector N) :
    pair (x + y) z = pair x z + pair y z := by
  simp [pair, dot_add_left]

theorem pair_smul_left {N : ℕ} (a : ℝ) (x y : Vector N) :
    pair ((a : ℂ) • x) y = a * pair x y := by
  unfold pair
  rw [dot_smul_left]
  simp [Complex.mul_re]

theorem pair_smul_right {N : ℕ} (a : ℝ) (x y : Vector N) :
    pair x ((a : ℂ) • y) = a * pair x y := by
  rw [pair_comm, pair_smul_left, pair_comm y x]

theorem pair_sub_right {N : ℕ} (x y z : Vector N) :
    pair x (y - z) = pair x y - pair x z := by
  simp [pair, dot, mul_sub, Finset.sum_sub_distrib]

theorem pair_zero_left {N : ℕ} (x : Vector N) : pair 0 x = 0 := by simp [pair, dot]

theorem pair_zero_right {N : ℕ} (x : Vector N) : pair x 0 = 0 := by simp [pair, dot]

structure State (N : ℕ) where
  iterate : Vector N
  residual : Vector N
  direction : Vector N
  rr : ℝ

structure Step (N : ℕ) where
  ap : Vector N
  alpha : ℝ
  iterate : Vector N
  residual : Vector N
  rr : ℝ

structure Output (N : ℕ) where
  iterate : Vector N
  residual : Vector N
  steps : ℕ
  stopped : Bool

noncomputable def initial {N : ℕ} (b : Vector N) : State N := ⟨0, b, b, pair b b⟩

noncomputable def advance {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (s : State N) : Step N :=
  let ap := H s.direction
  let alpha := s.rr / pair s.direction ap
  let x := s.iterate + (alpha : ℂ) • s.direction
  let r := s.residual - (alpha : ℂ) • ap
  ⟨ap, alpha, x, r, pair r r⟩

noncomputable def continueState {N : ℕ} (s : State N) (t : Step N) : State N :=
  ⟨t.iterate, t.residual, t.residual + ((t.rr / s.rr : ℝ) : ℂ) • s.direction, t.rr⟩

def WellFormed {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (b : Vector N) (s : State N) : Prop :=
  s.residual = b - H s.iterate ∧ s.rr = pair s.residual s.residual ∧
    pair s.direction s.residual = s.rr

def Positive {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) : Prop :=
  ∀ x : Vector N, x ≠ 0 → 0 < pair x (H x)

theorem initial_wellFormed {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (b : Vector N) :
    WellFormed H b (initial b) := by
  simp [WellFormed, initial]

theorem initial_rr_pos {N : ℕ} (b : Vector N) (hb : b ≠ 0) : 0 < (initial b).rr :=
  dot_self_pos b hb

theorem direction_ne_zero {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (b : Vector N)
    (s : State N) (hs : WellFormed H b s) (hr : 0 < s.rr) : s.direction ≠ 0 := by
  intro hz
  have hp := hs.2.2
  rw [hz, pair_zero_left] at hp
  linarith

theorem denominator_pos {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (hH : Positive H)
    (b : Vector N) (s : State N) (hs : WellFormed H b s) (hr : 0 < s.rr) :
    0 < pair s.direction (H s.direction) := hH _ (direction_ne_zero H b s hs hr)

theorem advance_residual {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (b : Vector N)
    (s : State N) (hs : WellFormed H b s) :
    (advance H s).residual = b - H (advance H s).iterate := by
  change s.residual - ((s.rr / pair s.direction (H s.direction) : ℝ) : ℂ) • H s.direction =
    b - H (s.iterate + ((s.rr / pair s.direction (H s.direction) : ℝ) : ℂ) • s.direction)
  rw [hs.1, map_add, map_smul]
  abel

theorem advance_orthogonal {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (b : Vector N)
    (s : State N) (hs : WellFormed H b s)
    (hd : pair s.direction (H s.direction) ≠ 0) :
    pair s.direction (advance H s).residual = 0 := by
  change pair s.direction
    (s.residual - ((s.rr / pair s.direction (H s.direction) : ℝ) : ℂ) • H s.direction) = 0
  rw [pair_sub_right, pair_smul_right, hs.2.2, div_mul_cancel₀ _ hd, sub_self]

theorem continue_wellFormed {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (b : Vector N)
    (s : State N) (hs : WellFormed H b s)
    (hd : pair s.direction (H s.direction) ≠ 0) :
    WellFormed H b (continueState s (advance H s)) := by
  refine ⟨advance_residual H b s hs, rfl, ?_⟩
  change pair ((advance H s).residual +
    (((advance H s).rr / s.rr : ℝ) : ℂ) • s.direction) (advance H s).residual = (advance H s).rr
  rw [pair_add_left, pair_smul_left, advance_orthogonal H b s hs hd, mul_zero, add_zero]
  rfl

noncomputable def run {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (threshold : ℝ) :
    ℕ → State N → Output N
  | 0, s => ⟨s.iterate, s.residual, 0, false⟩
  | fuel + 1, s =>
      let t := advance H s
      if t.rr < threshold then ⟨t.iterate, t.residual, 1, true⟩
      else
        let out := run H threshold fuel (continueState s t)
        ⟨out.iterate, out.residual, out.steps + 1, out.stopped⟩

def SafeRun {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (threshold : ℝ) :
    ℕ → State N → Prop
  | 0, _ => True
  | fuel + 1, s =>
      pair s.direction (H s.direction) ≠ 0 ∧
        (¬ (advance H s).rr < threshold → s.rr ≠ 0 ∧
          SafeRun H threshold fuel (continueState s (advance H s)))

theorem run_safe {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (hH : Positive H)
    (b : Vector N) (threshold : ℝ) (ht : 0 < threshold) (fuel : ℕ)
    (s : State N) (hs : WellFormed H b s) (hr : 0 < s.rr) : SafeRun H threshold fuel s := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
      have hd := denominator_pos H hH b s hs hr
      refine ⟨ne_of_gt hd, ?_⟩
      intro hn
      exact ⟨ne_of_gt hr, ih _ (continue_wellFormed H b s hs (ne_of_gt hd))
        (lt_of_lt_of_le ht (le_of_not_gt hn))⟩

theorem run_correct {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (hH : Positive H)
    (b : Vector N) (threshold : ℝ) (ht : 0 < threshold) (fuel : ℕ)
    (s : State N) (hs : WellFormed H b s) (hr : 0 < s.rr) :
    (run H threshold fuel s).residual = b - H (run H threshold fuel s).iterate ∧
      (run H threshold fuel s).steps ≤ fuel ∧
      ((run H threshold fuel s).stopped = true →
        pair (run H threshold fuel s).residual (run H threshold fuel s).residual < threshold) := by
  induction fuel generalizing s with
  | zero => simp [run, hs.1]
  | succ fuel ih =>
      have hd := denominator_pos H hH b s hs hr
      by_cases hn : (advance H s).rr < threshold
      · simp only [run, if_pos hn]
        exact ⟨advance_residual H b s hs, by omega, fun _ => hn⟩
      · have hh := ih _ (continue_wellFormed H b s hs (ne_of_gt hd))
          (lt_of_lt_of_le ht (le_of_not_gt hn))
        simp only [run, if_neg hn]
        exact ⟨hh.1, by omega, hh.2.2⟩

theorem zero_initial_denominator {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) :
    pair (initial (0 : Vector N)).direction (H (initial (0 : Vector N)).direction) = 0 := by
  simp [initial, pair_zero_left]

end KempfNess.ConjugateGradient
