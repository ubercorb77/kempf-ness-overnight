import KempfNess.PackedTridiagonal
import KempfNess.MarkovAlgorithms

/-!
# The packed forward and tangent passes compute the actual Markov map

These recurrences use the three stored diagonals and the source's store-before-
advance convention. Finite lists record the exact array contents in exact
arithmetic. No floating-point accuracy or running-time claim is inferred.
-/

namespace KempfNess.PackedTridiagonal

open Matrix Realization
open scoped Matrix.Norms.Elementwise

noncomputable def realization {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) : KempfNess.Realization (n + 1) 1 1 :=
  ⟨d.decode, fun i _ => B i, fun _ i => C i⟩

noncomputable def forward {n : ℕ} (d : PackedTridiagonal n) (B : Fin (n + 1) → ℂ) :
    ℕ → (Fin (n + 1) → ℂ)
  | 0 => B
  | k + 1 => d.matvec (d.forward B k)

theorem forward_eq_native {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (k : ℕ) :
    (fun i => (d.realization B C).forwardState k i 0) = d.forward B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext i
      change (d.decode *ᵥ (fun j => (d.realization B C).forwardState k j 0)) i =
        d.matvec (d.forward B k) i
      rw [ih, decode_mulVec]

theorem forward_output {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (k : ℕ) :
    C ⬝ᵥ d.forward B k = (d.realization B C).markov k 0 0 := by
  rw [← Realization.forward_output_eq_markov]
  rw [← forward_eq_native d B C k]
  rfl

noncomputable def store {n : ℕ} (d : PackedTridiagonal n) (X : Fin (n + 1) → ℂ) :
    ℕ → List (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)
  | 0 => ([], X)
  | len + 1 =>
      let tail := d.store (d.matvec X) len
      (X :: tail.1, tail.2)

theorem store_states {n : ℕ} (d : PackedTridiagonal n) (B : Fin (n + 1) → ℂ)
    (len k : ℕ) : (d.store (d.forward B k) len).1 = (List.range' k len).map (d.forward B) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
      simpa only [store, List.range'_succ, List.map_cons, forward] using
        congrArg (List.cons (d.forward B k)) (ih (k + 1))

theorem store_final {n : ℕ} (d : PackedTridiagonal n) (B : Fin (n + 1) → ℂ)
    (len k : ℕ) : (d.store (d.forward B k) len).2 = d.forward B (k + len) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
      change (d.store (d.forward B (k + 1)) len).2 = _
      rw [ih, show k + 1 + len = k + (len + 1) by omega]

theorem store_length {n : ℕ} (d : PackedTridiagonal n) (B : Fin (n + 1) → ℂ) (K : ℕ) :
    (d.store B K).1.length = K := by
  change (d.store (d.forward B 0) K).1.length = K
  rw [store_states]
  simp

theorem store_outputs {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) :
    (d.store B K).1.map (fun P => C ⬝ᵥ P) =
      (List.range K).map (fun k => (d.realization B C).markov k 0 0) := by
  change (d.store (d.forward B 0) K).1.map _ = _
  rw [store_states, ← List.range_eq_range', List.map_map]
  simp only [Function.comp_def, forward_output]

noncomputable def tangent {n : ℕ} (d dd : PackedTridiagonal n)
    (B dB : Fin (n + 1) → ℂ) : ℕ → (Fin (n + 1) → ℂ)
  | 0 => dB
  | k + 1 => d.matvec (d.tangent dd B dB k) + dd.matvec (d.forward B k)

theorem tangent_eq_native {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (k : ℕ) :
    (fun i => (d.realization B C).forwardVariation (dd.realization dB dC) k i 0) =
      d.tangent dd B dB k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext i
      change (d.decode *ᵥ (fun j =>
        (d.realization B C).forwardVariation (dd.realization dB dC) k j 0)) i +
        (dd.decode *ᵥ (fun j => (d.realization B C).forwardState k j 0)) i = _
      rw [ih, forward_eq_native, decode_mulVec, decode_mulVec]
      rfl

noncomputable def jvp {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (k : ℕ) : ℂ :=
  C ⬝ᵥ d.tangent dd B dB k + dC ⬝ᵥ d.forward B k

theorem jvp_eq_markovVariation {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (k : ℕ) :
    d.jvp dd B C dB dC k =
      (d.realization B C).markovVariation (dd.realization dB dC) k 0 0 := by
  rw [← forwardOutputVariation_eq_markovVariation]
  unfold jvp
  rw [← tangent_eq_native d dd B C dB dC k, ← forward_eq_native d B C k]
  rfl

theorem jvp_eq_complex_derivative {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (K : ℕ) (k : Fin K) :
    d.jvp dd B C dB dC k.val =
      markovJacobian (d.realization B C) K (dd.realization dB dC).coordinates k 0 0 := by
  rw [markovJacobian_apply, forwardOutputVariation_eq_markovVariation, jvp_eq_markovVariation]

end KempfNess.PackedTridiagonal
