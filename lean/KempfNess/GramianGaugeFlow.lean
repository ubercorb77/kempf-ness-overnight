import KempfNess.GramianCovariance

/-! Native derivatives of infinite Gramian congruences along actual gauge curves. -/

namespace KempfNess.GramianFlow
open Matrix Realization
open scoped Topology Matrix.Norms.Elementwise

theorem sandwich_hasDerivAt {n : ℕ} (W X : Matrix (Fin n) (Fin n) ℂ)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0)
    (i j : Fin n) :
    HasDerivAt (fun t => ((↑(g t) : Matrix (Fin n) (Fin n) ℂ) * W *
      (↑(g t) : Matrix (Fin n) (Fin n) ℂ)ᴴ) i j) ((X * W + W * Xᴴ) i j) 0 := by
  have hstar : ∀ a b, HasDerivAt
      (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ)ᴴ a b) (Xᴴ a b) 0 :=
    fun a b => (hd b a).star
  have hleft := hasDerivAt_matrix_mul (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ))
    (fun _ => W) X 0 0 hd (fun a b => hasDerivAt_const 0 (W a b))
  simpa only [hg, Units.val_one, Matrix.conjTranspose_one, Matrix.mul_zero,
    add_zero, Matrix.mul_one, Matrix.one_mul] using
    hasDerivAt_matrix_mul (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) * W)
      (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ)ᴴ) _ Xᴴ 0 hleft hstar i j

theorem inverse_sandwich_hasDerivAt {n : ℕ} (W X : Matrix (Fin n) (Fin n) ℂ)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0)
    (i j : Fin n) :
    HasDerivAt (fun t => ((↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * W *
      (↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)) i j) (-(Xᴴ * W + W * X) i j) 0 := by
  have hi : ∀ a b, HasDerivAt (fun t => (↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ) a b)
      ((-X) a b) 0 := by
    intro a b
    simpa only [Matrix.coe_units_inv, hg, Units.val_one, inv_one,
      Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one] using
      hasDerivAt_matrix_inv_entry (fun t => ↑(g t)) X 0 hd (by simp [hg]) a b
  have hstar : ∀ a b, HasDerivAt
      (fun t => (↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ a b) ((-X)ᴴ a b) 0 :=
    fun a b => (hi b a).star
  have hleft := hasDerivAt_matrix_mul (fun t => (↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    (fun _ => W) (-X)ᴴ 0 0 hstar (fun a b => hasDerivAt_const 0 (W a b))
  simpa only [hg, inv_one, Units.val_one, Matrix.conjTranspose_one, Matrix.mul_zero,
    add_zero, Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_neg,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.add_apply, Matrix.neg_apply, neg_add] using
    hasDerivAt_matrix_mul (fun t => (↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * W)
      (fun t => (↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)) _ (-X) 0 hleft hi i j

theorem inputGramian_gauge_hasDerivAt {n m p : ℕ} (v : Realization n m p)
    (h : Summable (inputTerm v)) (X : Matrix (Fin n) (Fin n) ℂ)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0)
    (i j : Fin n) : HasDerivAt (fun t => inputGramian (gauge (g t) v) i j)
      ((X * inputGramian v + inputGramian v * Xᴴ) i j) 0 := by
  simpa only [inputGramian_gauge v _ h] using sandwich_hasDerivAt (inputGramian v) X g hg hd i j

theorem outputGramian_gauge_hasDerivAt {n m p : ℕ} (v : Realization n m p)
    (h : Summable (outputTerm v)) (X : Matrix (Fin n) (Fin n) ℂ)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0)
    (i j : Fin n) : HasDerivAt (fun t => outputGramian (gauge (g t) v) i j)
      (-(Xᴴ * outputGramian v + outputGramian v * X) i j) 0 := by
  simpa only [outputGramian_gauge v _ h] using
    inverse_sandwich_hasDerivAt (outputGramian v) X g hg hd i j

end KempfNess.GramianFlow
