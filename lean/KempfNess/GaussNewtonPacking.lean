import KempfNess.PackedCalculus
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact packing of the five Gauss–Newton parameter blocks

The flat length is 5N-2 for positive state size N. Both inverse identities,
the source slice offsets and the complex adjoint pairing are checked.
-/

namespace KempfNess.GaussNewton

open PackedTridiagonal

abbrev Index (n : ℕ) :=
  Fin n ⊕ (Fin (n + 1) ⊕ (Fin n ⊕ (Fin (n + 1) ⊕ Fin (n + 1))))

def length (n : ℕ) := n + ((n + 1) + (n + ((n + 1) + (n + 1))))

theorem length_eq (n : ℕ) : length n = 5 * (n + 1) - 2 := by
  unfold length
  omega

def indexEquiv (n : ℕ) : Index n ≃ Fin (length n) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def blockValues {n : ℕ} (x : ParameterSpace n) : Index n → ℂ :=
  Sum.elim x.1 (Sum.elim x.2.1 (Sum.elim x.2.2.1 (Sum.elim x.2.2.2.1 x.2.2.2.2)))

def pack {n : ℕ} (x : ParameterSpace n) : Fin (length n) → ℂ :=
  fun i => blockValues x ((indexEquiv n).symm i)

def unpack {n : ℕ} (z : Fin (length n) → ℂ) : ParameterSpace n :=
  (fun i => z (indexEquiv n (Sum.inl i)),
    (fun i => z (indexEquiv n (Sum.inr (Sum.inl i)))),
    (fun i => z (indexEquiv n (Sum.inr (Sum.inr (Sum.inl i))))),
    (fun i => z (indexEquiv n (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))),
    fun i => z (indexEquiv n (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))

theorem pack_index {n : ℕ} (x : ParameterSpace n) (i : Index n) :
    pack x (indexEquiv n i) = blockValues x i := by
  simp only [pack, Equiv.symm_apply_apply]

theorem unpack_pack {n : ℕ} (x : ParameterSpace n) : unpack (pack x) = x := by
  simp [unpack, pack_index, blockValues]

theorem pack_unpack {n : ℕ} (z : Fin (length n) → ℂ) : pack (unpack z) = z := by
  funext i
  obtain ⟨i, rfl⟩ := (indexEquiv n).surjective i
  rcases i with i | i
  · simp [pack_index, blockValues, unpack]
  rcases i with i | i
  · simp [pack_index, blockValues, unpack]
  rcases i with i | i
  · simp [pack_index, blockValues, unpack]
  rcases i with i | i <;> simp [pack_index, blockValues, unpack]

def packEquiv (n : ℕ) : ParameterSpace n ≃ (Fin (length n) → ℂ) where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv := pack_unpack

theorem sub_index {n : ℕ} (i : Fin n) :
    (indexEquiv n (Sum.inl i)).val = i.val := rfl

theorem main_index {n : ℕ} (i : Fin (n + 1)) :
    (indexEquiv n (Sum.inr (Sum.inl i))).val = n + i.val := rfl

theorem sup_index {n : ℕ} (i : Fin n) :
    (indexEquiv n (Sum.inr (Sum.inr (Sum.inl i)))).val = 2 * (n + 1) - 1 + i.val := by
  change n + ((n + 1) + i.val) = 2 * (n + 1) - 1 + i.val
  omega

theorem input_index {n : ℕ} (i : Fin (n + 1)) :
    (indexEquiv n (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))).val =
      3 * (n + 1) - 2 + i.val := by
  change n + ((n + 1) + (n + i.val)) = 3 * (n + 1) - 2 + i.val
  omega

theorem output_index {n : ℕ} (i : Fin (n + 1)) :
    (indexEquiv n (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))).val =
      (3 * (n + 1) - 2) + (n + 1) + i.val := by
  change n + ((n + 1) + (n + ((n + 1) + i.val))) =
    (3 * (n + 1) - 2) + (n + 1) + i.val
  omega

theorem pack_gradient_pairing {n : ℕ} (g : PackedGradient n)
    (dd : PackedTridiagonal n) (dB dC : Fin (n + 1) → ℂ) :
    (∑ i, star (pack (g.diagonals.parameters g.input g.output) i) *
      pack (dd.parameters dB dC) i) = g.pairing dd dB dC := by
  rw [← Equiv.sum_comp (indexEquiv n)]
  simp only [pack, Equiv.symm_apply_apply, Fintype.sum_sum_type, blockValues,
    Sum.elim_inl, Sum.elim_inr, parameters, PackedGradient.pairing]
  abel

end KempfNess.GaussNewton
