import KempfNess.DenseMarkov
import KempfNess.MarkovAlgorithms

/-!
# Stored forward/backward Krylov arrays and sliced matrix products

Both array loops store before advancing. Bounded indices model the source's
prefix and reversed-prefix slices, so every array access is justified. The
convolution block is the actual matrix product of those sliced arrays.
-/

namespace KempfNess.DenseMarkov

open Matrix Realization
open scoped Matrix.Norms.Elementwise

noncomputable def backwardStore {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : Matrix (Fin p) (Fin n) ℂ) : ℕ → List (Matrix (Fin p) (Fin n) ℂ) × Matrix (Fin p) (Fin n) ℂ
  | 0 => ([], X)
  | len + 1 =>
      let tail := backwardStore v (X * v.A) len
      (X :: tail.1, tail.2)

theorem backwardStore_states {n m p : ℕ} (v : KempfNess.Realization n m p) (len k : ℕ) :
    (backwardStore v (backwardState v k) len).1 = (List.range' k len).map (backwardState v) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
      simpa only [backwardStore, List.range'_succ, List.map_cons, backwardState] using
        congrArg (List.cons (backwardState v k)) (ih (k + 1))

theorem backwardStore_final {n m p : ℕ} (v : KempfNess.Realization n m p) (len k : ℕ) :
    (backwardStore v (backwardState v k) len).2 = backwardState v (k + len) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
      change (backwardStore v (backwardState v (k + 1)) len).2 = _
      rw [ih, show k + 1 + len = k + (len + 1) by omega]

theorem backwardStore_length {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ) :
    (backwardStore v v.C K).1.length = K := by
  change (backwardStore v (backwardState v 0) K).1.length = K
  rw [backwardStore_states]
  simp

noncomputable def storedP {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ)
    (k : Fin K) : Matrix (Fin n) (Fin m) ℂ :=
  (forwardStore v v.B K).1[k.val]'(by rw [forwardStore_length]; exact k.isLt)

noncomputable def storedQ {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ)
    (k : Fin K) : Matrix (Fin p) (Fin n) ℂ :=
  (backwardStore v v.C K).1[k.val]'(by rw [backwardStore_length]; exact k.isLt)

theorem storedP_eq {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ) (k : Fin K) :
    storedP v K k = v.A ^ k.val * v.B := by
  have hs : (forwardStore v v.B K).1 = (List.range' 0 K).map v.forwardState :=
    forwardStore_states v K 0
  simp only [storedP, hs, List.getElem_map, List.getElem_range', Nat.one_mul,
    Nat.zero_add, forwardState_eq]

theorem storedQ_eq {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ) (k : Fin K) :
    storedQ v K k = v.C * v.A ^ k.val := by
  have hs : (backwardStore v v.C K).1 = (List.range' 0 K).map (backwardState v) :=
    backwardStore_states v K 0
  simp only [storedQ, hs, List.getElem_map, List.getElem_range', Nat.one_mul,
    Nat.zero_add, backwardState_eq]

theorem stored_output {n m p : ℕ} (v : KempfNess.Realization n m p) (K : ℕ) (k : Fin K) :
    v.C * storedP v K k = v.markov k.val := by
  rw [storedP_eq, markov, Matrix.mul_assoc]

def prefixIndex {K : ℕ} (k : Fin K) (j : Fin k.val) : Fin K := ⟨j.val, by omega⟩

def reversePrefixIndex {K : ℕ} (k : Fin K) (j : Fin k.val) : Fin K :=
  ⟨k.val - 1 - j.val, by omega⟩

noncomputable def backwardPrefix {n K : ℕ} (v : KempfNess.Realization n 1 1) (k : Fin K) :
    Matrix (Fin n) (Fin k.val) ℂ := fun i j => star (storedQ v K (prefixIndex k j) 0 i)

noncomputable def forwardReversePrefix {n K : ℕ} (v : KempfNess.Realization n 1 1)
    (k : Fin K) : Matrix (Fin k.val) (Fin n) ℂ :=
  fun j i => star (storedP v K (reversePrefixIndex k j) i 0)

noncomputable def arrayConvolution {n K : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℂ) (k : Fin K) : Matrix (Fin n) (Fin n) ℂ :=
  r • (backwardPrefix v k * forwardReversePrefix v k)

noncomputable def convolutionTerm {n : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℂ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j ∈ Finset.range k,
    ((v.C * v.A ^ j)ᴴ * Matrix.of (fun (_ : Fin 1) (_ : Fin 1) => r)) *
      (v.A ^ (k - 1 - j) * v.B)ᴴ

theorem arrayConvolution_eq {n K : ℕ} (v : KempfNess.Realization n 1 1)
    (r : ℂ) (k : Fin K) : arrayConvolution v r k = convolutionTerm v r k.val := by
  ext i l
  simp only [arrayConvolution, backwardPrefix, forwardReversePrefix, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, storedP_eq, storedQ_eq, prefixIndex, reversePrefixIndex,
    convolutionTerm, Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_one,
    Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range k.val,
        r * (star ((v.C * v.A ^ j) 0 i) * star ((v.A ^ (k.val - 1 - j) * v.B) l 0)) :=
      Fin.sum_univ_eq_sum_range
        (fun j => r * (star ((v.C * v.A ^ j) 0 i) *
          star ((v.A ^ (k.val - 1 - j) * v.B) l 0))) k.val
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change r * (star ((v.C * v.A ^ j) 0 i) * star ((v.A ^ (k.val - 1 - j) * v.B) l 0)) =
        star ((v.C * v.A ^ j) 0 i) * r * star ((v.A ^ (k.val - 1 - j) * v.B) l 0)
      ring

theorem convolutionTerm_zero {n : ℕ} (v : KempfNess.Realization n 1 1) (r : ℂ) :
    convolutionTerm v r 0 = 0 := by simp [convolutionTerm]

end KempfNess.DenseMarkov
