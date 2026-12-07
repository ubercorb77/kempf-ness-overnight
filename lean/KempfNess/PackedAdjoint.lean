import KempfNess.PackedMarkov
import KempfNess.BandReverse

/-!
# Exact packed costate accumulation and its complex adjoint identity

The three state accumulators use exactly the source's main, lower and upper
diagonal slices. Their pairing is the ordinary complex dot product of the
stored parameters. The pass agrees with extraction of the full reverse pass
and of the band-projected reverse pass, including the zero-horizon case.
-/

namespace KempfNess

@[ext] structure PackedGradient (n : ℕ) where
  diagonals : PackedTridiagonal n
  input : Fin (n + 1) → ℂ
  output : Fin (n + 1) → ℂ

namespace PackedGradient

open Matrix Realization PackedTridiagonal
open scoped Matrix.Norms.Elementwise

@[ext] theorem tridiagonal_ext {n : ℕ} {d e : PackedTridiagonal n}
    (hsub : d.sub = e.sub) (hmain : d.main = e.main) (hsup : d.sup = e.sup) : d = e := by
  cases d
  cases e
  cases hsub
  cases hmain
  cases hsup
  rfl

noncomputable def extract {n : ℕ} (v : KempfNess.Realization (n + 1) 1 1) : PackedGradient n :=
  ⟨⟨fun j => v.A j.succ j.castSucc, fun i => v.A i i, fun j => v.A j.castSucc j.succ⟩,
    fun i => v.B i 0, fun i => v.C 0 i⟩

noncomputable def zero (n : ℕ) : PackedGradient n := ⟨⟨0, 0, 0⟩, 0, 0⟩

noncomputable def pairing {n : ℕ} (g : PackedGradient n) (dd : PackedTridiagonal n)
    (dB dC : Fin (n + 1) → ℂ) : ℂ :=
  (∑ j, star (g.diagonals.sub j) * dd.sub j) +
    (∑ i, star (g.diagonals.main i) * dd.main i) +
    (∑ j, star (g.diagonals.sup j) * dd.sup j) +
    (∑ i, star (g.input i) * dB i) + (∑ i, star (g.output i) * dC i)

theorem frobenius_single_right {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (i : Fin n) (j : Fin m) (a : ℂ) :
    KempfNess.frobenius M (Matrix.single i j a) = star (M i j) * a := by
  simp [KempfNess.frobenius, Matrix.single, ite_and]

theorem frobenius_diagonal_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    KempfNess.frobenius M (Matrix.diagonal d) = ∑ i, star (M i i) * d i := by
  simp [KempfNess.frobenius, Matrix.diagonal]

theorem frobenius_sum_right {n m q : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (N : Fin q → Matrix (Fin n) (Fin m) ℂ) :
    KempfNess.frobenius M (∑ j, N j) = ∑ j, KempfNess.frobenius M (N j) := by
  simp only [KempfNess.frobenius_eq_trace, Matrix.mul_sum, Matrix.trace_sum]

theorem pairing_extract {n : ℕ} (v : KempfNess.Realization (n + 1) 1 1)
    (dd : PackedTridiagonal n) (dB dC : Fin (n + 1) → ℂ) :
    (extract v).pairing dd dB dC = v.frobenius (dd.realization dB dC) := by
  simp only [pairing, extract, Realization.frobenius, PackedTridiagonal.realization,
    PackedTridiagonal.decode, KempfNess.frobenius_add_right, frobenius_diagonal_right,
    frobenius_sum_right, frobenius_single_right]
  simp only [KempfNess.frobenius, Fin.sum_univ_one]
  abel

noncomputable def reverseStep {n : ℕ} (d : PackedTridiagonal n)
    (C P : Fin (n + 1) → ℂ) (r : ℂ) (tail : PackedGradient n) : PackedGradient n :=
  ⟨⟨fun j => tail.diagonals.sub j + tail.input j.succ * star (P j.castSucc),
      fun i => tail.diagonals.main i + tail.input i * star (P i),
      fun j => tail.diagonals.sup j + tail.input j.castSucc * star (P j.succ)⟩,
    fun i => d.matvecH tail.input i + star (C i) * r,
    fun i => tail.output i + r * star (P i)⟩

theorem extract_reverseStep {n : ℕ} (d : PackedTridiagonal n)
    (B C P : Fin (n + 1) → ℂ) (r : ℂ) (tail : KempfNess.Realization (n + 1) 1 1) :
    extract (reverseMarkovStep (d.realization B C) (fun _ _ => r) (fun i _ => P i) tail) =
      reverseStep d C P r (extract tail) := by
  ext i
  · simp [extract, reverseMarkovStep, reverseStep, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [extract, reverseMarkovStep, reverseStep, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [extract, reverseMarkovStep, reverseStep, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · change (d.decodeᴴ *ᵥ (fun j => tail.B j 0)) i +
      (∑ _ : Fin 1, star (C i) * r) = _
    rw [decode_conjTranspose_mulVec]
    simp [extract, reverseStep]
  · simp [extract, reverseMarkovStep, reverseStep, Matrix.mul_apply, Matrix.conjTranspose_apply]

noncomputable def reversePass {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (r : ℕ → ℂ) (k : ℕ) : ℕ → PackedGradient n
  | 0 => zero n
  | len + 1 => reverseStep d C (d.forward B k) (r k) (reversePass d B C r (k + 1) len)

theorem forwardState_column {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (k : ℕ) :
    (d.realization B C).forwardState k = fun i (_ : Fin 1) => d.forward B k i := by
  ext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact congrFun (forward_eq_native d B C k) i

theorem reversePass_eq_extract {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (r : ℕ → ℂ) (len k : ℕ) :
    reversePass d B C r k len =
      extract (reverseMarkovPass (d.realization B C) (fun k _ _ => r k) k len) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
      rw [reversePass, reverseMarkovPass, forwardState_column, extract_reverseStep, ih]

theorem extract_bandProjection {n : ℕ} (v : KempfNess.Realization (n + 1) 1 1) :
    extract (bandProjection 1 v) = extract v := by
  ext i
  · change (bandProjection 1 v).A i.succ i.castSucc = v.A i.succ i.castSucc
    rw [bandProjection_A, if_pos (by constructor <;> simp only [Fin.val_succ, Fin.coe_castSucc] <;> omega)]
  · change (bandProjection 1 v).A i i = v.A i i
    rw [bandProjection_A, if_pos (by constructor <;> omega)]
  · change (bandProjection 1 v).A i.castSucc i.succ = v.A i.castSucc i.succ
    rw [bandProjection_A, if_pos (by constructor <;> simp only [Fin.val_succ, Fin.coe_castSucc] <;> omega)]
  · rfl
  · rfl

theorem reversePass_eq_band_extract {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (r : ℕ → ℂ) (len k : ℕ) :
    reversePass d B C r k len =
      extract (bandReversePass 1 (d.realization B C) (fun k _ _ => r k) k len) := by
  rw [bandReversePass_eq_projection, extract_bandProjection, reversePass_eq_extract]

noncomputable def reverseLoop {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (r : ℕ → ℂ) (K : ℕ) : PackedGradient n :=
  (List.range K).reverse.foldl
    (fun tail k => reverseStep d C (d.forward B k) (r k) tail) (zero n)

theorem reversePass_eq_foldr {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (r : ℕ → ℂ) (len k : ℕ) :
    reversePass d B C r k len = (List.range' k len).foldr
      (fun k tail => reverseStep d C (d.forward B k) (r k) tail) (zero n) := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih => simp only [reversePass, List.range'_succ, List.foldr_cons, ih]

theorem reverseLoop_eq_pass {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (r : ℕ → ℂ) (K : ℕ) :
    reverseLoop d B C r K = reversePass d B C r 0 K := by
  simp only [reverseLoop, List.foldl_reverse, reversePass_eq_foldr, List.range_eq_range']

theorem reverseLoop_adjoint {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (r : ℕ → ℂ) (K : ℕ) :
    (reverseLoop d B C r K).pairing dd dB dC =
      ∑ k ∈ Finset.range K, star (r k) * d.jvp dd B C dB dC k := by
  rw [reverseLoop_eq_pass, reversePass_eq_extract, pairing_extract, reverseMarkovPass_adjoint]
  simp only [KempfNess.frobenius, Fin.sum_univ_one, jvp_eq_markovVariation]

theorem reverseLoop_loss_derivative {n : ℕ} (d dd : PackedTridiagonal n)
    (B C dB dC : Fin (n + 1) → ℂ) (target : ℕ → ℂ) (K : ℕ) :
    fderiv ℝ (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k))
      (d.realization B C).coordinates (dd.realization dB dC).coordinates =
      2 * ((reverseLoop d B C (fun k => C ⬝ᵥ d.forward B k - target k) K).pairing dd dB dC).re := by
  rw [markovFitLoss_fderiv_apply, reverseLoop_adjoint]
  simp only [KempfNess.frobenius, Fin.sum_univ_one, Matrix.sub_apply,
    forward_output, jvp_eq_markovVariation]

end PackedGradient
end KempfNess
