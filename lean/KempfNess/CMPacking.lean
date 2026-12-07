import KempfNess.CMSourceGradient
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The flat CM parameter array

The four consecutive blocks are x, y, u, v, each of length n. A proved
bijection identifies their tuple with the flat array of length 4n, preserving
the real dot product. The actual derivative of the flat-array loss is the
dot product with the concatenated source gradient.
-/

namespace KempfNess.CMGradient

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev PackedParameters (n : ℕ) := Fin (4 * n) → ℝ

def blockIndex {n : ℕ} (b : Fin 4) (i : Fin n) : Fin (4 * n) := finProdFinEquiv (b, i)

theorem blockIndex_val {n : ℕ} (b : Fin 4) (i : Fin n) :
    (blockIndex b i).val = b.val * n + i.val := by
  change i.val + n * b.val = b.val * n + i.val
  rw [Nat.mul_comm n b.val, Nat.add_comm]

def blocks {n : ℕ} (θ : Parameters n) : Fin 4 → Fin n → ℝ :=
  ![θ.1, θ.2.1, θ.2.2.1, θ.2.2.2]

def pack {n : ℕ} (θ : Parameters n) : PackedParameters n :=
  fun k => blocks θ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def unpack {n : ℕ} (z : PackedParameters n) : Parameters n :=
  (fun i => z (blockIndex 0 i), (fun i => z (blockIndex 1 i)),
    (fun i => z (blockIndex 2 i)), fun i => z (blockIndex 3 i))

theorem pack_blockIndex {n : ℕ} (θ : Parameters n) (b : Fin 4) (i : Fin n) :
    pack θ (blockIndex b i) = blocks θ b i := by
  simp only [pack, blockIndex, Equiv.symm_apply_apply]

theorem unpack_pack {n : ℕ} (θ : Parameters n) : unpack (pack θ) = θ := by
  simp [unpack, pack_blockIndex, blocks]

theorem pack_unpack {n : ℕ} (z : PackedParameters n) : pack (unpack z) = z := by
  funext k
  obtain ⟨⟨b, i⟩, rfl⟩ := (@finProdFinEquiv 4 n).surjective k
  fin_cases b <;> simp [pack, unpack, blocks, blockIndex]

def packEquiv (n : ℕ) : Parameters n ≃ PackedParameters n where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv := pack_unpack

theorem pack_pairing {n : ℕ} (g δ : Parameters n) :
    (∑ k, pack g k * pack δ k) = realPairing g δ := by
  rw [← Equiv.sum_comp (@finProdFinEquiv 4 n)]
  simp only [pack, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp [blocks, realPairing, Fin.sum_univ_four, Finset.sum_add_distrib, add_assoc]

noncomputable def unpackLinear (n : ℕ) : PackedParameters n →ₗ[ℝ] Parameters n where
  toFun := unpack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def unpackOperator (n : ℕ) : PackedParameters n →L[ℝ] Parameters n :=
  (unpackLinear n).toContinuousLinearMap

noncomputable def packedLoss (n K : ℕ) (target : ℕ → ℂ) (z : PackedParameters n) : ℝ :=
  fitLoss n K target (unpackOperator n z)

noncomputable def packedGradient {n : ℕ} (z : PackedParameters n) (target : ℕ → ℂ) (K : ℕ) :
    PackedParameters n := pack (sourceGradient (unpack z) target K)

theorem packedLoss_eq_source {n : ℕ} (z : PackedParameters n) (target : ℕ → ℂ) (K : ℕ) :
    packedLoss n K target z = DenseMarkov.sourceLoss
      (SymmetricGradient.realization (sourcePair (unpack z))) target K :=
  fitLoss_eq_sourceLoss (unpack z) target K

theorem packedLoss_contDiffAt {n : ℕ} (z : PackedParameters n)
    (hx : Function.Injective (unpack z).1) (target : ℕ → ℂ) (K : ℕ) :
    ContDiffAt ℝ ⊤ (packedLoss n K target) z :=
  (fitLoss_contDiffAt (unpack z) hx target K).comp z (unpackOperator n).contDiff.contDiffAt

theorem packedLoss_fderiv_apply {n : ℕ} (z d : PackedParameters n)
    (hx : Function.Injective (unpack z).1) (target : ℕ → ℂ) (K : ℕ) :
    fderiv ℝ (packedLoss n K target) z d = ∑ k, packedGradient z target K k * d k := by
  have hd := ((fitLoss_contDiffAt (unpack z) hx target K).differentiableAt
    (by simp)).hasFDerivAt.comp z (unpackOperator n).hasFDerivAt
  change HasFDerivAt (packedLoss n K target) _ z at hd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fitLoss n K target) (unpack z) (unpack d) = _
  rw [fitLoss_fderiv_apply _ _ hx, ← pack_pairing, pack_unpack]
  rfl

theorem packedGradient_actual_derivative {n : ℕ} (z : PackedParameters n)
    (hx : Function.Injective (unpack z).1) (target : ℕ → ℂ) (K : ℕ) :
    DifferentiableAt ℝ (packedLoss n K target) z ∧
      ∀ d, fderiv ℝ (packedLoss n K target) z d = ∑ k, packedGradient z target K k * d k :=
  ⟨(packedLoss_contDiffAt z hx target K).differentiableAt (by simp),
    fun d => packedLoss_fderiv_apply z d hx target K⟩

end KempfNess.CMGradient
