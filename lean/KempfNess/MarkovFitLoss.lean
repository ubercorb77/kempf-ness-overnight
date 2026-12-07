import KempfNess.SquaredMarkovLoss

/-!
# Finite Markov least-squares losses

The loss sums squared entrywise errors, with no matrix-operator-norm
substitution. Its actual real derivative retains the factor of two in the
scripts' Wirtinger convention. State, port and horizon dimensions are arbitrary.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def markovFitLoss {n m p : ℕ} (K : ℕ)
    (target : ℕ → Matrix (Fin p) (Fin m) ℂ) (x : Ambient n m p) : ℝ :=
  ∑ k ∈ Finset.range K, ∑ i, ∑ j, squaredMarkovLoss k i j (target k i j) x

theorem markovFitLoss_zero {n m p : ℕ} (target : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (x : Ambient n m p) : markovFitLoss 0 target x = 0 := by simp [markovFitLoss]

theorem markovFitLoss_nonneg {n m p : ℕ} (K : ℕ)
    (target : ℕ → Matrix (Fin p) (Fin m) ℂ) (x : Ambient n m p) :
    0 ≤ markovFitLoss K target x :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => squaredMarkovLoss_nonneg k i j (target k i j) x

theorem markovFitLoss_contDiff (n m p K : ℕ) (target : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    ContDiff ℝ ⊤ (@markovFitLoss n m p K target) :=
  ContDiff.sum fun k _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    squaredMarkovLoss_contDiff n m p k i j (target k i j)

theorem markovFitLoss_gaugeInvariant {n m p : ℕ} (K : ℕ)
    (target : ℕ → Matrix (Fin p) (Fin m) ℂ) : GaugeInvariant (@markovFitLoss n m p K target) := by
  intro v g
  unfold markovFitLoss
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact squaredMarkovLoss_gaugeInvariant k i j (target k i j) v g

theorem markovFitLoss_hasFDerivAt {n m p : ℕ} (K : ℕ)
    (target : ℕ → Matrix (Fin p) (Fin m) ℂ) (x : Ambient n m p) :
    HasFDerivAt (markovFitLoss K target)
      (∑ k ∈ Finset.range K, ∑ i, ∑ j, fderiv ℝ (squaredMarkovLoss k i j (target k i j)) x) x :=
  HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
    ((squaredMarkovLoss_contDiff n m p k i j (target k i j)).differentiable (by simp) x).hasFDerivAt

theorem markovFitLoss_fderiv_apply {n m p : ℕ} (K : ℕ)
    (target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v w : KempfNess.Realization n m p) :
    fderiv ℝ (markovFitLoss K target) v.coordinates w.coordinates =
      2 * (∑ k ∈ Finset.range K, KempfNess.frobenius (v.markov k - target k)
        (v.markovVariation w k)).re := by
  rw [(markovFitLoss_hasFDerivAt K target v.coordinates).fderiv]
  simp only [ContinuousLinearMap.sum_apply, squaredMarkovLoss_fderiv_apply,
    KempfNess.frobenius, Matrix.sub_apply, Complex.re_sum, Finset.mul_sum]

end KempfNess.Realization
