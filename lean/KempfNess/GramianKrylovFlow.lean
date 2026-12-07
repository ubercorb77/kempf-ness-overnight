import KempfNess.GramianCovariance

/-! Native Krylov, outer-product and finite Gramian derivatives along arbitrary gauge velocity paths. -/

namespace KempfNess.GramianFlow
open Matrix Realization

theorem forwardVariation_gauge {n m p : ℕ} (v : Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    v.forwardVariation (v.orbitTangent X) k = X * v.forwardState k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [forwardVariation, ih, forwardState]
    change v.A * (X * v.forwardState k) + (X * v.A - v.A * X) * v.forwardState k = _
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
    abel

theorem forward_flow_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (((v t).orbitTangent X).B i j) t)
    (k : ℕ) (i : Fin n) (j : Fin m) :
    HasDerivAt (fun s => (v s).forwardState k i j) ((X * (v t).forwardState k) i j) t := by
  simpa only [forwardVariation_gauge] using
    forwardState_hasDerivAt_entry v ((v t).orbitTangent X) t hA hB k i j

theorem backward_flow_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (((v t).orbitTangent X).C i j) t)
    (k : ℕ) (i : Fin p) (j : Fin n) :
    HasDerivAt (fun s => DenseMarkov.backwardState (v s) k i j)
      ((-(DenseMarkov.backwardState (v t) k * X)) i j) t := by
  have hpow := power_hasDerivAt_entry (fun s => (v s).A) ((v t).orbitTangent X).A t hA k
  have hm := hasDerivAt_matrix_mul (fun s => (v s).C) (fun s => (v s).A ^ k)
    ((v t).orbitTangent X).C _ t hC hpow i j
  have he : ((v t).orbitTangent X).C * (v t).A ^ k +
      (v t).C * powerVariation (v t).A ((v t).orbitTangent X).A k =
      -(DenseMarkov.backwardState (v t) k * X) := by
    simp only [orbitTangent, powerVariation_commutator, DenseMarkov.backwardState_eq]
    simp only [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  simpa only [he, DenseMarkov.backwardState_eq] using hm

theorem inputTerm_flow_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (((v t).orbitTangent X).B i j) t)
    (k : ℕ) (i j : Fin n) : HasDerivAt (fun s => inputTerm (v s) k i j)
      ((X * inputTerm (v t) k + inputTerm (v t) k * Xᴴ) i j) t := by
  have hY := forward_flow_hasDerivAt v X t hA hB k
  have hYH : ∀ a b, HasDerivAt (fun s => ((v s).forwardState k)ᴴ a b)
      ((X * (v t).forwardState k)ᴴ a b) t := fun a b => (hY b a).star
  simpa only [inputTerm, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    hasDerivAt_matrix_mul (fun s => (v s).forwardState k) (fun s => ((v s).forwardState k)ᴴ)
      _ _ t hY hYH i j

theorem outputTerm_flow_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (((v t).orbitTangent X).C i j) t)
    (k : ℕ) (i j : Fin n) : HasDerivAt (fun s => outputTerm (v s) k i j)
      (-(Xᴴ * outputTerm (v t) k + outputTerm (v t) k * X) i j) t := by
  have hZ := backward_flow_hasDerivAt v X t hA hC k
  have hZH : ∀ a b, HasDerivAt (fun s => (DenseMarkov.backwardState (v s) k)ᴴ a b)
      ((-(DenseMarkov.backwardState (v t) k * X))ᴴ a b) t := fun a b => (hZ b a).star
  simpa only [outputTerm, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.add_apply, Matrix.neg_apply, neg_add] using
    hasDerivAt_matrix_mul (fun s => (DenseMarkov.backwardState (v s) k)ᴴ)
      (fun s => DenseMarkov.backwardState (v s) k) _ _ t hZH hZ i j

theorem finite_input_flow_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (((v t).orbitTangent X).B i j) t)
    (K : ℕ) (i j : Fin n) :
    HasDerivAt (fun s => (∑ k ∈ Finset.range K, inputTerm (v s) k) i j)
      ((X * (∑ k ∈ Finset.range K, inputTerm (v t) k) +
        (∑ k ∈ Finset.range K, inputTerm (v t) k) * Xᴴ) i j) t := by
  simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_apply, Matrix.add_apply,
    Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.range K) (fun k _ => inputTerm_flow_hasDerivAt v X t hA hB k i j)

theorem finite_output_flow_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (((v t).orbitTangent X).C i j) t)
    (K : ℕ) (i j : Fin n) :
    HasDerivAt (fun s => (∑ k ∈ Finset.range K, outputTerm (v s) k) i j)
      (-(Xᴴ * (∑ k ∈ Finset.range K, outputTerm (v t) k) +
        (∑ k ∈ Finset.range K, outputTerm (v t) k) * X) i j) t := by
  simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_apply, Matrix.add_apply,
    Matrix.neg_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.range K) (fun k _ => outputTerm_flow_hasDerivAt v X t hA hC k i j)

end KempfNess.GramianFlow
