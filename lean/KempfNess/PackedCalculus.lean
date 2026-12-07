import KempfNess.PackedAdjoint

/-!
# Actual derivatives in the packed parameter space

The five parameter blocks use the source order: lower, main, upper, input,
output. Their linear embedding in realization coordinates connects the exact
packed JVP and costate pass to complex and real Frechet derivatives.
-/

namespace KempfNess.PackedTridiagonal

open Matrix Realization
open scoped Matrix.Norms.Elementwise

abbrev ParameterSpace (n : ℕ) :=
  (Fin n → ℂ) × ((Fin (n + 1) → ℂ) ×
    ((Fin n → ℂ) × ((Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ))))

noncomputable def parameters {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) : ParameterSpace n :=
  (d.sub, d.main, d.sup, B, C)

theorem decode_add {n : ℕ} (d e : PackedTridiagonal n) :
    (PackedTridiagonal.mk (d.sub + e.sub) (d.main + e.main) (d.sup + e.sup)).decode =
      d.decode + e.decode := by
  simp only [decode, Pi.add_apply, Matrix.single_add,
    Finset.sum_add_distrib]
  rw [show Matrix.diagonal (d.main + e.main) = Matrix.diagonal d.main + Matrix.diagonal e.main
    from (Matrix.diagonal_add d.main e.main).symm]
  abel

theorem decode_smul {n : ℕ} (d : PackedTridiagonal n) (a : ℂ) :
    (PackedTridiagonal.mk (a • d.sub) (a • d.main) (a • d.sup)).decode = a • d.decode := by
  simp only [decode, Matrix.diagonal_smul, smul_add, Finset.smul_sum, Matrix.smul_single,
    Pi.smul_apply]

noncomputable def embeddingLinear (n : ℕ) : ParameterSpace n →ₗ[ℂ] Ambient (n + 1) 1 1 where
  toFun x := ((PackedTridiagonal.mk x.1 x.2.1 x.2.2.1).decode,
    (fun i _ => x.2.2.2.1 i), fun _ i => x.2.2.2.2 i)
  map_add' x y := by
    apply Prod.ext
    · exact decode_add ⟨x.1, x.2.1, x.2.2.1⟩ ⟨y.1, y.2.1, y.2.2.1⟩
    · rfl
  map_smul' a x := by
    apply Prod.ext
    · exact decode_smul ⟨x.1, x.2.1, x.2.2.1⟩ a
    · rfl

noncomputable def embedding (n : ℕ) : ParameterSpace n →L[ℂ] Ambient (n + 1) 1 1 :=
  (embeddingLinear n).toContinuousLinearMap

theorem embedding_parameters {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ) :
    embedding n (d.parameters B C) = (d.realization B C).coordinates := rfl

noncomputable def markovMap (n K : ℕ) (x : ParameterSpace n) :
    Fin K → Matrix (Fin 1) (Fin 1) ℂ := finiteMarkovMap (n + 1) 1 1 K (embedding n x)

noncomputable def jacobian {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (K : ℕ) : ParameterSpace n →L[ℂ] (Fin K → Matrix (Fin 1) (Fin 1) ℂ) :=
  (markovJacobian (d.realization B C) K).comp (embedding n)

theorem markovMap_hasFDerivAt {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) :
    HasFDerivAt (markovMap n K) (d.jacobian B C K) (d.parameters B C) :=
  (finiteMarkovMap_hasFDerivAt (d.realization B C) K).comp (d.parameters B C)
    (embedding n).hasFDerivAt

theorem jacobian_apply {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (K : ℕ) (k : Fin K) :
    d.jacobian B C K (dd.parameters dB dC) k 0 0 = d.jvp dd B C dB dC k.val := by
  change markovJacobian (d.realization B C) K (embedding n (dd.parameters dB dC)) k 0 0 = _
  rw [embedding_parameters, ← jvp_eq_complex_derivative]

noncomputable def tangentStore {n : ℕ} (d dd : PackedTridiagonal n)
    (C dC : Fin (n + 1) → ℂ) (P : ℕ → Fin (n + 1) → ℂ) (k : ℕ)
    (X : Fin (n + 1) → ℂ) : ℕ → List ℂ × (Fin (n + 1) → ℂ)
  | 0 => ([], X)
  | len + 1 =>
      let tail := tangentStore d dd C dC P (k + 1) (d.matvec X + dd.matvec (P k)) len
      ((C ⬝ᵥ X + dC ⬝ᵥ P k) :: tail.1, tail.2)

theorem tangentStore_outputs_tail {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (len k : ℕ) :
    (tangentStore d dd C dC (d.forward B) k (d.tangent dd B dB k) len).1 =
      (List.range' k len).map (d.jvp dd B C dB dC) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
      simpa only [tangentStore, List.range'_succ, List.map_cons, tangent, jvp] using
        congrArg (List.cons (d.jvp dd B C dB dC k)) (ih (k + 1))

theorem tangentStore_outputs {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (K : ℕ) :
    (tangentStore d dd C dC (d.forward B) 0 dB K).1 =
      (List.range K).map (d.jvp dd B C dB dC) := by
  change (tangentStore d dd C dC (d.forward B) 0 (d.tangent dd B dB 0) K).1 = _
  rw [tangentStore_outputs_tail, ← List.range_eq_range']

noncomputable def fitLoss (n K : ℕ) (target : ℕ → ℂ) (x : ParameterSpace n) : ℝ :=
  markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k) (embedding n x)

theorem fitLoss_fderiv_apply {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (target : ℕ → ℂ) (K : ℕ) :
    fderiv ℝ (fitLoss n K target) (d.parameters B C) (dd.parameters dB dC) =
      2 * ((PackedGradient.reverseLoop d B C
        (fun k => C ⬝ᵥ d.forward B k - target k) K).pairing dd dB dC).re := by
  have hd := ((markovFitLoss_contDiff (n + 1) 1 1 K
    (fun k (_ : Fin 1) (_ : Fin 1) => target k)).differentiable (by simp)
      (d.realization B C).coordinates).hasFDerivAt.comp (d.parameters B C)
        ((embedding n).restrictScalars ℝ).hasFDerivAt
  change fderiv ℝ (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k) ∘
    (embedding n).restrictScalars ℝ) (d.parameters B C) (dd.parameters dB dC) = _
  rw [hd.fderiv]
  exact PackedGradient.reverseLoop_loss_derivative d dd B C dB dC target K

end KempfNess.PackedTridiagonal

namespace KempfNess.PackedGradient

open Matrix PackedTridiagonal

noncomputable def lossHalfGradient {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (target : ℕ → ℂ) (K : ℕ) : PackedGradient n :=
  reverseLoop d B C (fun k => C ⬝ᵥ d.forward B k - target k) K

noncomputable def vjp {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (u : ℕ → ℂ) (K : ℕ) : PackedGradient n :=
  lossHalfGradient d B C (fun k => C ⬝ᵥ d.forward B k - u k) K

theorem vjp_eq_reverseLoop {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (u : ℕ → ℂ) (K : ℕ) :
    vjp d B C u K = reverseLoop d B C u K := by
  simp only [vjp, lossHalfGradient, sub_sub_cancel]

theorem vjp_adjoint {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (u : ℕ → ℂ) (K : ℕ) :
    (vjp d B C u K).pairing dd dB dC =
      ∑ k ∈ Finset.range K, star (u k) * d.jvp dd B C dB dC k := by
  rw [vjp_eq_reverseLoop, reverseLoop_adjoint]

end KempfNess.PackedGradient
