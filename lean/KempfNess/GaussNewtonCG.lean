import KempfNess.GaussNewtonModel

/-!
# The source Gauss–Newton inner loop

The initial right-hand side, residual threshold, source normal operator and
capped recurrence are explicit. Positive damping and a nonzero initial gradient
make every executed division safe; the returned residual, cap and reported
stopping condition are checked. The linearized model decreases after a nonempty
run. No tolerance guarantee within the cap or floating-point guarantee is inferred.
-/

namespace KempfNess.GaussNewton

open PackedTridiagonal ConjugateGradient

noncomputable def sourceThreshold {N : ℕ} (g : Vector N) : ℝ := (1 / 1000000) * pair g g

theorem sourceThreshold_pos {N : ℕ} (g : Vector N) (hg : g ≠ 0) : 0 < sourceThreshold g :=
  mul_pos (by norm_num) (dot_self_pos g hg)

noncomputable def sourceRun {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (K : ℕ) (lam : ℝ) (u : ℕ → ℂ) (fuel : ℕ) : Output (length n) :=
  let g := sourceAdjoint d B C u K
  run (sourceNormalLinear d B C K lam) (sourceThreshold g) fuel (initial (-g))

theorem sourceRun_safe {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (K : ℕ) (lam : ℝ) (hlam : 0 < lam) (u : ℕ → ℂ)
    (hg : sourceAdjoint d B C u K ≠ 0) (fuel : ℕ) :
    SafeRun (sourceNormalLinear d B C K lam) (sourceThreshold (sourceAdjoint d B C u K))
      fuel (initial (-sourceAdjoint d B C u K)) :=
  run_safe (sourceNormalLinear d B C K lam) (sourceNormal_real_positive d B C K lam hlam)
    (-sourceAdjoint d B C u K) _ (sourceThreshold_pos _ hg) fuel _
    (initial_wellFormed _ _) (initial_rr_pos _ (neg_ne_zero.mpr hg))

theorem sourceRun_correct {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (K : ℕ) (lam : ℝ) (hlam : 0 < lam) (u : ℕ → ℂ)
    (hg : sourceAdjoint d B C u K ≠ 0) (fuel : ℕ) :
    (sourceRun d B C K lam u fuel).residual = -sourceAdjoint d B C u K -
      sourceNormal d B C K lam (sourceRun d B C K lam u fuel).iterate ∧
    (sourceRun d B C K lam u fuel).steps ≤ fuel ∧
    ((sourceRun d B C K lam u fuel).stopped = true →
      pair (sourceRun d B C K lam u fuel).residual (sourceRun d B C K lam u fuel).residual <
        sourceThreshold (sourceAdjoint d B C u K)) :=
  run_correct (sourceNormalLinear d B C K lam) (sourceNormal_real_positive d B C K lam hlam)
    (-sourceAdjoint d B C u K) _ (sourceThreshold_pos _ hg) fuel _
    (initial_wellFormed _ _) (initial_rr_pos _ (neg_ne_zero.mpr hg))

theorem sourceRun_model_nonincrease {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (hlam : 0 < lam) (u : ℕ → ℂ)
    (hg : sourceAdjoint d B C u K ≠ 0) (fuel : ℕ) :
    model d B C K lam u (sourceRun d B C K lam u fuel).iterate ≤ model d B C K lam u 0 := by
  have hq := run_quadratic_nonincrease (sourceNormalLinear d B C K lam)
    (sourceNormal_real_selfAdjoint d B C K lam) (sourceNormal_real_positive d B C K lam hlam)
    (-sourceAdjoint d B C u K) _ (sourceThreshold_pos _ hg) fuel _
    (initial_wellFormed _ _) (initial_rr_pos _ (neg_ne_zero.mpr hg))
  rw [model_as_quadratic, model_as_quadratic]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hq (by norm_num)) _

theorem sourceRun_model_decreases {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (hlam : 0 < lam) (u : ℕ → ℂ)
    (hg : sourceAdjoint d B C u K ≠ 0) (fuel : ℕ) :
    model d B C K lam u (sourceRun d B C K lam u (fuel + 1)).iterate < model d B C K lam u 0 := by
  have hq := run_quadratic_decreases (sourceNormalLinear d B C K lam)
    (sourceNormal_real_selfAdjoint d B C K lam) (sourceNormal_real_positive d B C K lam hlam)
    (-sourceAdjoint d B C u K) _ (sourceThreshold_pos _ hg) fuel _
    (initial_wellFormed _ _) (initial_rr_pos _ (neg_ne_zero.mpr hg))
  rw [model_as_quadratic, model_as_quadratic]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hq (by norm_num)) _

theorem source_updated_parameters {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (x : Fin (length n) → ℂ) :
    unpack (pack (d.parameters B C) + x) = d.parameters B C + unpack x := by
  rw [unpack_add, unpack_pack]

noncomputable def dampingUpdate (accepted : Bool) (lam : ℝ) : ℝ :=
  if accepted then max (lam / 3) (1 / 1000000000) else lam * 4

theorem dampingUpdate_positive (accepted : Bool) (lam : ℝ) (hlam : 0 < lam) :
    0 < dampingUpdate accepted lam := by
  cases accepted
  · simpa [dampingUpdate] using mul_pos hlam (by norm_num : (0 : ℝ) < 4)
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 1000000000)
      (le_max_right (lam / 3) _)

theorem damping_fold_positive (events : List Bool) (lam : ℝ) (hlam : 0 < lam) :
    0 < events.foldl (fun value accepted => dampingUpdate accepted value) lam := by
  induction events generalizing lam with
  | nil => exact hlam
  | cons accepted events ih =>
      exact ih _ (dampingUpdate_positive accepted lam hlam)

theorem sourceAdjoint_zero {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) : sourceAdjoint d B C (fun _ => 0) K = 0 := by
  apply dot_left_ext
  intro x
  rw [sourceAdjoint_pairing]
  simp [dot]

theorem source_zero_residual_denominator {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) :
    pair (initial (-sourceAdjoint d B C (fun _ => 0) K)).direction
      (sourceNormalLinear d B C K lam (initial (-sourceAdjoint d B C (fun _ => 0) K)).direction) = 0 := by
  rw [sourceAdjoint_zero, neg_zero]
  exact zero_initial_denominator _

end KempfNess.GaussNewton
