import KempfNess.ConjugateGradientQuadratic

/-!
# The linearized fitting objective behind the source normal equation

The packed JVP and VJP give the actual linearized squared-error model with
positive damping. Its expansion is the checked positive quadratic, and solving
the source normal equation gives its unique global minimizer. This concerns the
linearized model; the source tests the nonlinear loss separately before acceptance.
-/

namespace KempfNess.GaussNewton

open PackedTridiagonal ConjugateGradient

theorem sourceNormal_real_selfAdjoint {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) :
    ConjugateGradient.SelfAdjoint (sourceNormalLinear d B C K lam) := by
  intro x y
  exact congrArg Complex.re (sourceNormal_selfAdjoint d B C K lam x y)

theorem sourceNormal_real_positive {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ConjugateGradient.Positive (sourceNormalLinear d B C K lam) :=
  fun x hx => sourceNormal_positive d B C K lam hlam x hx

theorem norm_add_square (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (star u * v).re + ‖v‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

noncomputable def model {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (K : ℕ) (lam : ℝ) (u : ℕ → ℂ) (x : Fin (length n) → ℂ) : ℝ :=
  (∑ k ∈ Finset.range K, ‖u k + jv d B C x k‖ ^ 2) + lam * pair x x

theorem model_expansion {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (K : ℕ) (lam : ℝ) (u : ℕ → ℂ) (x : Fin (length n) → ℂ) :
    model d B C K lam u x = (∑ k ∈ Finset.range K, ‖u k‖ ^ 2) +
      2 * pair (sourceAdjoint d B C u K) x + pair x (sourceNormal d B C K lam x) := by
  have ha : pair (sourceAdjoint d B C u K) x =
      ∑ k ∈ Finset.range K, (star (u k) * jv d B C x k).re := by
    simpa only [pair, Complex.re_sum] using
      congrArg Complex.re (sourceAdjoint_pairing d B C u K x)
  have hn : pair x (sourceNormal d B C K lam x) =
      (∑ k ∈ Finset.range K, ‖jv d B C x k‖ ^ 2) + lam * pair x x :=
    sourceNormal_quadratic d B C K lam x
  rw [model, ha, hn]
  simp only [norm_add_square, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem model_as_quadratic {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (K : ℕ) (lam : ℝ) (u : ℕ → ℂ) (x : Fin (length n) → ℂ) :
    model d B C K lam u x = (∑ k ∈ Finset.range K, ‖u k‖ ^ 2) +
      2 * quadratic (sourceNormalLinear d B C K lam) (-sourceAdjoint d B C u K) x := by
  rw [model_expansion]
  change (∑ k ∈ Finset.range K, ‖u k‖ ^ 2) + 2 * pair (sourceAdjoint d B C u K) x +
      pair x (sourceNormal d B C K lam x) =
    (∑ k ∈ Finset.range K, ‖u k‖ ^ 2) + 2 *
      ((1 / 2) * pair x (sourceNormal d B C K lam x) - pair (-sourceAdjoint d B C u K) x)
  rw [pair_neg_left]
  ring

theorem model_strict_minimum {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (K : ℕ) (lam : ℝ) (hlam : 0 < lam) (u : ℕ → ℂ) (x : Fin (length n) → ℂ)
    (hx : sourceNormal d B C K lam x = -sourceAdjoint d B C u K)
    (y : Fin (length n) → ℂ) (hy : y ≠ x) :
    model d B C K lam u x < model d B C K lam u y := by
  have hq := quadratic_strict_minimum (sourceNormalLinear d B C K lam)
    (sourceNormal_real_selfAdjoint d B C K lam) (sourceNormal_real_positive d B C K lam hlam)
    (-sourceAdjoint d B C u K) x hx y hy
  rw [model_as_quadratic, model_as_quadratic]
  linarith

theorem model_existsUnique_minimizer {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (hlam : 0 < lam) (u : ℕ → ℂ) :
    ∃! x : Fin (length n) → ℂ, ∀ y, model d B C K lam u x ≤ model d B C K lam u y := by
  obtain ⟨x, hx, _⟩ := sourceNormal_existsUnique_solution d B C K lam hlam
    (-sourceAdjoint d B C u K)
  refine ⟨x, ?_, ?_⟩
  · intro y
    by_cases hy : y = x
    · subst y
      exact le_refl _
    · exact (model_strict_minimum d B C K lam hlam u x hx y hy).le
  · intro y hy
    by_contra hne
    have hlt := model_strict_minimum d B C K lam hlam u x hx y hne
    have hle := hy x
    linarith

end KempfNess.GaussNewton
