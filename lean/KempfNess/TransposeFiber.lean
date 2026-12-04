import KempfNess.Duality
import KempfNess.BalanceUniqueness

/-!
# Transpose on rational-transfer fibers

The reciprocal hypothesis is equality of the actual rational transfer matrix
with its transpose. The symmetric unitary intertwiner is derived from minimal
realization uniqueness and freeness, in arbitrary equal port dimensions.
-/

namespace KempfNess

open Matrix

theorem rationalPencil_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    rationalPencil Aᵀ = (rationalPencil A)ᵀ := by
  simp [rationalPencil, Matrix.transpose_sub]
  rfl

namespace Realization

theorem rationalTransfer_transpose {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.transpose.rationalTransfer = v.rationalTransferᵀ := by
  simp [rationalTransfer, transpose, rationalPencil_transpose,
    ← Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.mul_assoc]
  rfl

def RationalReciprocal {n m : ℕ} (v : KempfNess.Realization n m m) : Prop :=
  v.rationalTransferᵀ = v.rationalTransfer

theorem siso_rationalReciprocal {n : ℕ} (v : KempfNess.Realization n 1 1) :
    v.RationalReciprocal := by
  apply Matrix.ext
  intro i j
  have : i = j := Subsingleton.elim _ _
  subst j
  rfl

theorem rationalReciprocal_transferAt {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.RationalReciprocal) :
    v.ReciprocalTransfer := by
  intro z R hR
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) (RatFunc ℂ) =>
    M.map (RatFunc.eval (RingHom.id ℂ) z)) hv
  change (v.rationalTransfer.map (RatFunc.eval (RingHom.id ℂ) z))ᵀ =
    v.rationalTransfer.map (RatFunc.eval (RingHom.id ℂ) z) at h
  simpa only [rationalTransfer_eval_resolvent v z R hR] using h

theorem reciprocal_transpose_same_transfer {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.RationalReciprocal) :
    v.transpose.rationalTransfer = v.rationalTransfer := by
  rw [rationalTransfer_transpose]
  exact hv

theorem reciprocal_transpose_minimal {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.Minimal) (hH : v.RationalReciprocal) :
    v.transpose.Minimal :=
  minimal_of_rationalTransfer_eq v v.transpose hv
    (reciprocal_transpose_same_transfer v hH).symm

theorem transpose_momentZero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.transpose.MomentZero := by
  change v.transpose.moment = 0
  rw [moment_transpose, hv, Matrix.transpose_zero, neg_zero]

noncomputable def transposeContragredient {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ
  inv := (↑g : Matrix (Fin n) (Fin n) ℂ)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

theorem transpose_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).transpose = gauge (transposeContragredient g) v.transpose := by
  simp [gauge, conjugate, transpose, transposeContragredient,
    Matrix.transpose_mul, Matrix.mul_assoc]

theorem transpose_intertwiner_symmetric {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.Controllable)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : gauge g v = v.transpose) :
    (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = ↑g := by
  have hgg : transposeContragredient g * g = 1 := by
    apply gauge_stabilizer_trivial v hv
    rw [gauge_mul, hg, ← transpose_gauge, hg, transpose_transpose]
  have hi : transposeContragredient g = g⁻¹ := eq_inv_of_mul_eq_one_left hgg
  have h := congrArg (fun q : (Matrix (Fin n) (Fin n) ℂ)ˣ =>
    (↑q⁻¹ : Matrix (Fin n) (Fin n) ℂ)) hi
  simpa only [transposeContragredient, inv_inv] using h

theorem reciprocal_balanced_unique_symmetric_unitary {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.Minimal)
    (hmu : v.MomentZero) (hH : v.RationalReciprocal) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      gauge g v = v.transpose ∧
        (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹ ∧
        (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = ↑g := by
  obtain ⟨g, ⟨hg, hu⟩, huniq⟩ := balanced_transfer_fiber_unique_unitary
    v v.transpose hv hmu (transpose_momentZero v hmu)
      (reciprocal_transpose_same_transfer v hH).symm
  refine ⟨g, ⟨hg, hu, transpose_intertwiner_symmetric v hv.1 g hg⟩, ?_⟩
  intro q hq
  exact huniq q ⟨hq.1, hq.2.1⟩

end Realization
end KempfNess
