import KempfNess.PolynomialInvariantCertificate
import KempfNess.PolynomialInvariantCoordinates
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact dimensions and degrees of the known conserved family; no completeness assertion. -/

namespace KempfNess.PolynomialInvariants

open Matrix Realization MvPolynomial

theorem familyPolynomial_linearIndependent : LinearIndependent ℝ familyPolynomial := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  apply (Fintype.linearIndependent_iff.mp family_linearIndependent) g ?_ j
  funext v
  have h := congrArg (eval (encode v)) hg
  simpa [Finset.sum_apply, MvPolynomial.smul_eq_C_mul,
    eval_familyPolynomial, decode_encode, smul_eq_mul] using h

theorem familyPolynomial_totalDegree (j : Fin 15) :
    (familyPolynomial j).totalDegree = familyDegree j :=
  (familyPolynomial_homogeneous j).totalDegree (familyPolynomial_linearIndependent.ne_zero j)

theorem familyPolynomial_span_finrank :
    Module.finrank ℝ (Submodule.span ℝ (Set.range familyPolynomial)) = 15 := by
  simpa using finrank_span_eq_card familyPolynomial_linearIndependent

noncomputable def nonconstantFamily (j : Fin 14) : MvPolynomial (Fin 16) ℝ :=
  familyPolynomial j.succ

theorem nonconstantFamily_linearIndependent : LinearIndependent ℝ nonconstantFamily :=
  familyPolynomial_linearIndependent.comp Fin.succ (Fin.succ_injective 14)

theorem nonconstantFamily_span_finrank :
    Module.finrank ℝ (Submodule.span ℝ (Set.range nonconstantFamily)) = 14 := by
  simpa using finrank_span_eq_card nonconstantFamily_linearIndependent

theorem nonconstantFamily_totalDegree_le (j : Fin 14) :
    (nonconstantFamily j).totalDegree ≤ 4 :=
  familyPolynomial_totalDegree_le j.succ

theorem nonconstantFamily_zero_constant (j : Fin 14) :
    eval (0 : Fin 16 → ℝ) (nonconstantFamily j) = 0 := by
  fin_cases j
  all_goals
    norm_num [nonconstantFamily, familyPolynomial, features, momentPolynomial,
      Matrix.cons_val_two, Matrix.cons_val_three]

theorem momentPolynomial_linearIndependent : LinearIndependent ℝ momentPolynomial := by
  let f : Fin 4 → Fin 15 := fun j => ⟨j.val + 1, by omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hv := congrArg Fin.val hij
    simpa [f] using hv
  have h := familyPolynomial_linearIndependent.comp f hf
  have he : (fun j => familyPolynomial (f j)) = momentPolynomial := by
    funext j
    fin_cases j <;> rfl
  exact he ▸ h

theorem momentPolynomial_span_finrank :
    Module.finrank ℝ (Submodule.span ℝ (Set.range momentPolynomial)) = 4 := by
  simpa using finrank_span_eq_card momentPolynomial_linearIndependent

theorem momentPolynomial_totalDegree (j : Fin 4) :
    (momentPolynomial j).totalDegree = 2 :=
  (momentPolynomial_homogeneous j).totalDegree (momentPolynomial_linearIndependent.ne_zero j)

theorem polynomial_family_constant (K : ℕ)
    (target : ℕ → Matrix (Fin 1) (Fin 1) ℂ)
    (v G : ℝ → Realization 2 1 1) (I : Set ℝ) (hI : Convex ℝ I)
    (hG : ∀ t ∈ I, IsFrobeniusGradient (markovFitLoss K target) (v t) (G t))
    (hA : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).A i j) (((G t).smul (-1)).A i j) t)
    (hB : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).B i j) (((G t).smul (-1)).B i j) t)
    (hC : ∀ t ∈ I, ∀ i j,
      HasDerivAt (fun s => (v s).C i j) (((G t).smul (-1)).C i j) t)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (j : Fin 14) :
    eval (encode (v a)) (nonconstantFamily j) =
      eval (encode (v b)) (nonconstantFamily j) := by
  simp only [nonconstantFamily, eval_familyPolynomial, decode_encode]
  exact markov_family_constant K target v G I hI hG hA hB hC a b ha hb j.succ

end KempfNess.PolynomialInvariants
