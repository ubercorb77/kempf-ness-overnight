import KempfNess.DenseKrylovArrays

/-!
# The dense source gradient agrees with the actual real derivative

The state accumulator runs over indices `1, ..., K - 1`, using the stored
prefix and reversed-prefix arrays. The port accumulators use all stored rows.
Empty and one-term horizons are included, and the source's Wirtinger factor
of two is retained.
-/

namespace KempfNess.DenseMarkov

open Matrix Realization
open scoped Matrix.Norms.Elementwise

theorem fold_add_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (len k : ℕ) (a : α) :
    (List.range' k len).foldl (fun b j => b + f j) a =
      a + ∑ j ∈ Finset.range len, f (k + j) := by
  induction len generalizing k a with
  | zero => simp
  | succ len ih =>
      rw [List.range'_succ, List.foldl_cons, ih, Finset.sum_range_succ']
      have hshift (j : ℕ) : k + 1 + j = k + (j + 1) := by omega
      simp only [hshift, Nat.add_zero]
      rw [add_assoc, add_comm (f k)]

noncomputable def skipZeroLoop {α : Type*} [AddCommMonoid α] (f : ℕ → α) (K : ℕ) : α :=
  (List.range' 1 (K - 1)).foldl (fun a k => a + f k) 0

theorem skipZeroLoop_eq_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (K : ℕ)
    (hf : f 0 = 0) : skipZeroLoop f K = ∑ k ∈ Finset.range K, f k := by
  cases K with
  | zero => simp [skipZeroLoop]
  | succ K =>
      rw [skipZeroLoop, Nat.add_sub_cancel, fold_add_range, zero_add,
        Finset.sum_range_succ', hf, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm 1 j]

noncomputable def arrayConvolutionAt {n : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℕ → ℂ) (K k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  if hk : k < K then arrayConvolution v (r k) ⟨k, hk⟩ else 0

theorem arrayConvolutionAt_of_lt {n : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℕ → ℂ) (K k : ℕ) (hk : k < K) :
    arrayConvolutionAt v r K k = convolutionTerm v (r k) k := by
  rw [arrayConvolutionAt, dif_pos hk, arrayConvolution_eq]

theorem arrayConvolutionAt_zero {n : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℕ → ℂ) (K : ℕ) : arrayConvolutionAt v r K 0 = 0 := by
  by_cases hK : 0 < K
  · rw [arrayConvolutionAt_of_lt v r K 0 hK, convolutionTerm_zero]
  · simp only [arrayConvolutionAt, dif_neg hK]

noncomputable def sourceStateGradient {n : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℕ → ℂ) (K : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  skipZeroLoop (arrayConvolutionAt v r K) K

theorem sourceStateGradient_eq_sum {n : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℕ → ℂ) (K : ℕ) :
    sourceStateGradient v r K = ∑ k ∈ Finset.range K, convolutionTerm v (r k) k := by
  rw [sourceStateGradient, skipZeroLoop_eq_sum _ K (arrayConvolutionAt_zero v r K)]
  apply Finset.sum_congr rfl
  intro k hk
  exact arrayConvolutionAt_of_lt v r K k (Finset.mem_range.mp hk)

noncomputable def sourceGradient {n : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℕ → ℂ) (K : ℕ) : KempfNess.Realization n 1 1 :=
  ⟨sourceStateGradient v r K,
    fun i _ => ∑ k : Fin K, r k.val * star (storedQ v K k 0 i),
    fun _ i => ∑ k : Fin K, r k.val * star (storedP v K k i 0)⟩

theorem sourceGradient_eq_denseAdjoint {n : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℕ → ℂ) (K : ℕ) :
    sourceGradient v r K = denseAdjoint v (fun k _ _ => r k) K := by
  apply (coordinateEquiv n 1 1).injective
  ext i j
  · change sourceStateGradient v r K i j =
      (∑ k ∈ Finset.range K, convolutionTerm v (r k) k) i j
    rw [sourceStateGradient_eq_sum]
  · change (∑ k : Fin K, r k.val * star (storedQ v K k 0 i)) =
      (denseAdjoint v (fun k _ _ => r k) K).B i j
    simp only [storedQ_eq, denseAdjoint, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_one]
    change (∑ k : Fin K, r k.val * star ((v.C * v.A ^ k.val) 0 i)) =
      ∑ k ∈ Finset.range K, star ((v.C * v.A ^ k) 0 i) * r k
    rw [Fin.sum_univ_eq_sum_range (fun k => r k * star ((v.C * v.A ^ k) 0 i)) K]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · change (∑ k : Fin K, r k.val * star (storedP v K k j 0)) =
      (denseAdjoint v (fun k _ _ => r k) K).C i j
    simp only [storedP_eq, denseAdjoint, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_one]
    exact Fin.sum_univ_eq_sum_range (fun k => r k * star ((v.A ^ k * v.B) j 0)) K

noncomputable def sourceLoss {n : ℕ} (v : KempfNess.Realization n 1 1)
    (target : ℕ → ℂ) (K : ℕ) : ℝ :=
  ∑ k : Fin K, ‖(v.C * storedP v K k) 0 0 - target k.val‖ ^ 2

theorem sourceLoss_eq {n : ℕ} (v : KempfNess.Realization n 1 1)
    (target : ℕ → ℂ) (K : ℕ) :
    sourceLoss v target K = markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k) v.coordinates := by
  have hv : (coordinateEquiv n 1 1).symm v.coordinates = v := rfl
  simp only [sourceLoss, stored_output, markovFitLoss, Fin.sum_univ_one,
    squaredMarkovLoss, hv]
  exact Fin.sum_univ_eq_sum_range (fun k => ‖v.markov k 0 0 - target k‖ ^ 2) K

theorem sourceGradient_is_halfGradient {n : ℕ} (v : KempfNess.Realization n 1 1)
    (target : ℕ → ℂ) (K : ℕ) :
    IsFrobeniusGradient (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k)) v
      ((sourceGradient v (fun k => v.markov k 0 0 - target k) K).smul 2) := by
  have hr : (fun k (_ : Fin 1) (_ : Fin 1) => v.markov k 0 0 - target k) =
      (fun k => v.markov k - Matrix.of (fun (_ : Fin 1) (_ : Fin 1) => target k)) := by
    funext k i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    rfl
  rw [sourceGradient_eq_denseAdjoint, hr]
  exact denseAdjoint_gradient v (fun k _ _ => target k) K

end KempfNess.DenseMarkov
