import KempfNess.MarkovReverse

/-!
# Finite Markov Jacobians and exact loop indexing

The finite-output Jacobian is the actual complex Frechet derivative. The
forward loop stores each state before advancing it, and the reverse loop
folds over precisely the reversed finite range used by the source program.
-/

namespace KempfNess.Realization

open scoped Matrix.Norms.Elementwise

noncomputable def finiteMarkovMap (n m p K : ℕ) (x : Ambient n m p) :
    Fin K → Matrix (Fin p) (Fin m) ℂ :=
  fun k => ((coordinateEquiv n m p).symm x).markov k.val

noncomputable def markovJacobian {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ) :
    Ambient n m p →L[ℂ] (Fin K → Matrix (Fin p) (Fin m) ℂ) :=
  ContinuousLinearMap.pi fun k => v.markovDerivative k.val

theorem finiteMarkovMap_hasFDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ) :
    HasFDerivAt (finiteMarkovMap n m p K) (markovJacobian v K) v.coordinates :=
  hasFDerivAt_pi.mpr fun k => markovCoordinates_hasFDerivAt v k.val

theorem markovJacobian_apply {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (K : ℕ) (k : Fin K) : markovJacobian v K w.coordinates k = v.forwardOutputVariation w k.val := by
  change v.markovDerivative k.val w.coordinates = _
  rw [markovDerivative_apply, forwardOutputVariation_eq_markovVariation]

noncomputable def forwardStore {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin m) ℂ) : ℕ → List (Matrix (Fin n) (Fin m) ℂ) × Matrix (Fin n) (Fin m) ℂ
  | 0 => ([], X)
  | len + 1 =>
      let tail := forwardStore v (v.A * X) len
      (X :: tail.1, tail.2)

theorem forwardStore_states {n m p : ℕ} (v : KempfNess.Realization n m p) (len k : ℕ) :
    (forwardStore v (v.forwardState k) len).1 = (List.range' k len).map v.forwardState := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
      simpa only [forwardStore, List.range'_succ, List.map_cons, forwardState] using
        congrArg (List.cons (v.forwardState k)) (ih (k + 1))

theorem forwardStore_final {n m p : ℕ} (v : KempfNess.Realization n m p) (len k : ℕ) :
    (forwardStore v (v.forwardState k) len).2 = v.forwardState (k + len) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
      change (forwardStore v (v.forwardState (k + 1)) len).2 = _
      rw [ih]
      rw [show k + 1 + len = k + (len + 1) by omega]

theorem forwardStore_length {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ) :
    (forwardStore v v.B K).1.length = K := by
  change (forwardStore v (v.forwardState 0) K).1.length = K
  rw [forwardStore_states]
  simp

theorem forwardStore_outputs {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ) :
    (forwardStore v v.B K).1.map (fun P => v.C * P) = (List.range K).map v.markov := by
  change (forwardStore v (v.forwardState 0) K).1.map _ = _
  rw [forwardStore_states, ← List.range_eq_range', List.map_map]
  simp only [Function.comp_def, forward_output_eq_markov]

noncomputable def reverseMarkovLoop {n m p : ℕ} (v : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (K : ℕ) : KempfNess.Realization n m p :=
  (List.range K).reverse.foldl
    (fun tail k => reverseMarkovStep v (r k) (v.forwardState k) tail) (zeroSystem n m p)

theorem reverseMarkovPass_eq_foldr {n m p : ℕ} (v : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (len k : ℕ) :
    reverseMarkovPass v r k len = (List.range' k len).foldr
      (fun k tail => reverseMarkovStep v (r k) (v.forwardState k) tail) (zeroSystem n m p) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih => simp only [reverseMarkovPass, List.range'_succ, List.foldr_cons, ih]

theorem reverseMarkovLoop_eq_pass {n m p : ℕ} (v : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (K : ℕ) :
    reverseMarkovLoop v r K = reverseMarkovPass v r 0 K := by
  simp only [reverseMarkovLoop, List.foldl_reverse, reverseMarkovPass_eq_foldr,
    List.range_eq_range']

theorem reverseMarkovLoop_adjoint {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (r : ℕ → Matrix (Fin p) (Fin m) ℂ) (K : ℕ) :
    (reverseMarkovLoop v r K).frobenius w =
      ∑ k ∈ Finset.range K, KempfNess.frobenius (r k) (v.markovVariation w k) := by
  rw [reverseMarkovLoop_eq_pass, reverseMarkovPass_adjoint]

end KempfNess.Realization
