import KempfNess.ConjugateGradient

/-!
# The quadratic meaning of the checked CG step

For a self-adjoint positive operator, solving the normal equation gives the
unique quadratic minimizer. Every running CG state with positive residual norm
has a positive step size, minimizes this quadratic on its search line, and
strictly decreases it. The nonlinear fitting-loss acceptance test is separate.
-/

namespace KempfNess.ConjugateGradient

open GaussNewton

theorem pair_add_right {N : ℕ} (x y z : Vector N) :
    pair x (y + z) = pair x y + pair x z := by
  rw [pair_comm, pair_add_left, pair_comm y x, pair_comm z x]

theorem pair_sub_left {N : ℕ} (x y z : Vector N) :
    pair (x - y) z = pair x z - pair y z := by
  rw [pair_comm, pair_sub_right, pair_comm z x, pair_comm z y]

theorem pair_neg_left {N : ℕ} (x y : Vector N) : pair (-x) y = -pair x y := by
  simpa using pair_smul_left (-1) x y

def SelfAdjoint {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) : Prop :=
  ∀ x y : Vector N, pair (H x) y = pair x (H y)

noncomputable def quadratic {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (b x : Vector N) : ℝ := (1 / 2) * pair x (H x) - pair b x

theorem quadratic_expansion {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (hH : SelfAdjoint H)
    (b x w : Vector N) : quadratic H b (x + w) =
      quadratic H b x + pair (H x - b) w + (1 / 2) * pair w (H w) := by
  simp only [quadratic, map_add, pair_add_left, pair_add_right, pair_sub_left]
  rw [← hH x w, pair_comm w (H x)]
  ring

theorem quadratic_difference_of_solution {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (b x : Vector N) (hx : H x = b) (y : Vector N) :
    quadratic H b y - quadratic H b x = (1 / 2) * pair (y - x) (H (y - x)) := by
  have he := quadratic_expansion H hH b x (y - x)
  have heq : x + (y - x) = y := by abel
  rw [heq, hx, sub_self, pair_zero_left, add_zero] at he
  linarith

theorem quadratic_strict_minimum {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (hpos : Positive H) (b x : Vector N) (hx : H x = b)
    (y : Vector N) (hy : y ≠ x) : quadratic H b x < quadratic H b y := by
  have he := quadratic_difference_of_solution H hH b x hx y
  have hp := hpos (y - x) (sub_ne_zero.mpr hy)
  linarith

theorem quadratic_minimum {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (hpos : Positive H) (b x : Vector N) (hx : H x = b)
    (y : Vector N) : quadratic H b x ≤ quadratic H b y := by
  by_cases he : y = x
  · subst y
    exact le_refl _
  · exact (quadratic_strict_minimum H hH hpos b x hx y he).le

theorem advance_alpha_pos {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N) (hH : Positive H)
    (b : Vector N) (s : State N) (hs : WellFormed H b s) (hr : 0 < s.rr) :
    0 < (advance H s).alpha := div_pos hr (denominator_pos H hH b s hs hr)

theorem quadratic_line_expansion {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (b : Vector N) (s : State N) (hs : WellFormed H b s) (t : ℝ) :
    quadratic H b (s.iterate + (t : ℂ) • s.direction) =
      quadratic H b s.iterate - t * s.rr +
        (t ^ 2 / 2) * pair s.direction (H s.direction) := by
  rw [quadratic_expansion H hH]
  have hg : H s.iterate - b = -s.residual := by rw [hs.1]; abel
  simp only [map_smul, pair_smul_left, pair_smul_right]
  rw [hg, pair_neg_left, pair_comm s.residual s.direction, hs.2.2]
  ring

theorem quadratic_line_difference {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (b : Vector N) (s : State N) (hs : WellFormed H b s)
    (hd : pair s.direction (H s.direction) ≠ 0) (t : ℝ) :
    quadratic H b (s.iterate + (t : ℂ) • s.direction) -
        quadratic H b (advance H s).iterate =
      (pair s.direction (H s.direction) / 2) * (t - (advance H s).alpha) ^ 2 := by
  change quadratic H b (s.iterate + (t : ℂ) • s.direction) -
    quadratic H b (s.iterate + ((s.rr / pair s.direction (H s.direction) : ℝ) : ℂ) • s.direction) =
      (pair s.direction (H s.direction) / 2) * (t - s.rr / pair s.direction (H s.direction)) ^ 2
  rw [quadratic_line_expansion H hH b s hs t,
    quadratic_line_expansion H hH b s hs (s.rr / pair s.direction (H s.direction))]
  field_simp [hd]
  ring

theorem advance_line_minimum {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (hpos : Positive H) (b : Vector N) (s : State N)
    (hs : WellFormed H b s) (hr : 0 < s.rr) (t : ℝ) :
    quadratic H b (advance H s).iterate ≤
      quadratic H b (s.iterate + (t : ℂ) • s.direction) := by
  have hd := denominator_pos H hpos b s hs hr
  apply sub_nonneg.mp
  rw [quadratic_line_difference H hH b s hs (ne_of_gt hd)]
  exact mul_nonneg (div_nonneg hd.le (by norm_num)) (sq_nonneg _)

theorem advance_decreases_quadratic {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (hpos : Positive H) (b : Vector N) (s : State N)
    (hs : WellFormed H b s) (hr : 0 < s.rr) :
    quadratic H b (advance H s).iterate < quadratic H b s.iterate := by
  have hd := denominator_pos H hpos b s hs hr
  have ha := advance_alpha_pos H hpos b s hs hr
  have he := quadratic_line_difference H hH b s hs (ne_of_gt hd) 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at he
  apply sub_pos.mp
  rw [he]
  exact mul_pos (div_pos hd (by norm_num)) (sq_pos_of_ne_zero (by linarith))

theorem run_quadratic_nonincrease {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (hpos : Positive H) (b : Vector N) (threshold : ℝ)
    (ht : 0 < threshold) (fuel : ℕ) (s : State N) (hs : WellFormed H b s) (hr : 0 < s.rr) :
    quadratic H b (run H threshold fuel s).iterate ≤ quadratic H b s.iterate := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ fuel ih =>
      have hd := denominator_pos H hpos b s hs hr
      have hstep := advance_decreases_quadratic H hH hpos b s hs hr
      by_cases hn : (advance H s).rr < threshold
      · simp only [run, if_pos hn]
        exact hstep.le
      · have hh := ih _ (continue_wellFormed H b s hs (ne_of_gt hd))
          (lt_of_lt_of_le ht (le_of_not_gt hn))
        simp only [run, if_neg hn]
        exact hh.trans hstep.le

theorem run_quadratic_decreases {N : ℕ} (H : Vector N →ₗ[ℂ] Vector N)
    (hH : SelfAdjoint H) (hpos : Positive H) (b : Vector N) (threshold : ℝ)
    (ht : 0 < threshold) (fuel : ℕ) (s : State N) (hs : WellFormed H b s) (hr : 0 < s.rr) :
    quadratic H b (run H threshold (fuel + 1) s).iterate < quadratic H b s.iterate := by
  have hd := denominator_pos H hpos b s hs hr
  have hstep := advance_decreases_quadratic H hH hpos b s hs hr
  by_cases hn : (advance H s).rr < threshold
  · simp only [run, if_pos hn]
    exact hstep
  · have hh := run_quadratic_nonincrease H hH hpos b threshold ht fuel _
      (continue_wellFormed H b s hs (ne_of_gt hd)) (lt_of_lt_of_le ht (le_of_not_gt hn))
    simp only [run, if_neg hn]
    exact lt_of_le_of_lt hh hstep

end KempfNess.ConjugateGradient
