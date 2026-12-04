import KempfNess.Ellipticity
import KempfNess.TransferCalculus

/-!
# Helmke–Moore balancing dynamics

The inverse defining the generator exists by controllability. The moment and
Gramian evolution equations are actual path derivatives. Transfer conservation
is supplied by `gauge_flow_transfer_constant`, for this and every gauge field.
Global existence and convergence of a solution path remain separate questions.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def helmkeGenerator {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Matrix (Fin n) (Fin n) ℂ :=
  (v.orbitOperatorEquiv hv).symm (-v.moment)

theorem helmkeGenerator_equation {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : v.orbitOperator (v.helmkeGenerator hv) = -v.moment :=
  (v.orbitOperatorEquiv hv).apply_symm_apply (-v.moment)

noncomputable def helmkeField {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : KempfNess.Realization n m p :=
  v.orbitTangent (v.helmkeGenerator hv)

theorem helmke_momentVariation {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : v.orbitOperator X = -v.moment) :
    v.momentVariation (v.orbitTangent X) = (-2 : ℂ) • v.moment := by
  change v.orbitOperator X + (v.orbitOperator X)ᴴ = _
  rw [hX, Matrix.conjTranspose_neg, moment_hermitian]
  simp only [neg_smul, two_smul ℂ, neg_add]

theorem helmke_moment_hasDerivAt_entry {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hX : (v t).orbitOperator X = -(v t).moment)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (((v t).orbitTangent X).B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (((v t).orbitTangent X).C i j) t)
    (i j : Fin n) :
    HasDerivAt (fun s => (v s).moment i j) ((-2 : ℂ) * (v t).moment i j) t := by
  simpa only [helmke_momentVariation (v t) X hX, Matrix.smul_apply, smul_eq_mul] using
    moment_hasDerivAt_entry v ((v t).orbitTangent X) t hA hB hC i j

theorem gauge_inputGramian_hasDerivAt_entry {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (((v t).orbitTangent X).B i j) t)
    (i j : Fin n) :
    HasDerivAt (fun s => ((v s).B * (v s).Bᴴ) i j)
      ((X * ((v t).B * (v t).Bᴴ) + ((v t).B * (v t).Bᴴ) * Xᴴ) i j) t := by
  have hBH : ∀ a b, HasDerivAt (fun s => (v s).Bᴴ a b)
      (((v t).orbitTangent X).Bᴴ a b) t := fun a b => (hB b a).star
  simpa only [orbitTangent, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    KempfNess.hasDerivAt_matrix_mul (fun s => (v s).B) (fun s => (v s).Bᴴ)
      _ _ t hB hBH i j

theorem gauge_outputGramian_hasDerivAt_entry {n m p : ℕ}
    (v : ℝ → KempfNess.Realization n m p) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (((v t).orbitTangent X).C i j) t)
    (i j : Fin n) :
    HasDerivAt (fun s => ((v s).Cᴴ * (v s).C) i j)
      (-(Xᴴ * ((v t).Cᴴ * (v t).C) + ((v t).Cᴴ * (v t).C) * X) i j) t := by
  have hCH : ∀ a b, HasDerivAt (fun s => (v s).Cᴴ a b)
      (((v t).orbitTangent X).Cᴴ a b) t := fun a b => (hC b a).star
  simpa only [orbitTangent, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.add_apply,
    Matrix.neg_apply, neg_add] using
    KempfNess.hasDerivAt_matrix_mul (fun s => (v s).Cᴴ) (fun s => (v s).C)
      _ _ t hCH hC i j

end KempfNess.Realization
