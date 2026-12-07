import KempfNess.LossGradients

/-!
# Orthogonal projection onto a state-matrix band

Only the state-matrix entries outside the chosen band are removed. The input
and output matrices are unrestricted. This is a complex-linear self-adjoint
projection for the source Frobenius pairing, with an actual derivative rule
for restricting a real loss to the banded parameter space.
-/

namespace KempfNess.Realization

open scoped Matrix.Norms.Elementwise

abbrev InBand {n : ℕ} (width : ℕ) (i j : Fin n) : Prop :=
  i.val ≤ j.val + width ∧ j.val ≤ i.val + width

noncomputable def bandMatrixOperator (n width : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    if InBand width i j then
      (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.proj i : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ))
    else 0

theorem bandMatrixOperator_apply {n : ℕ} (width : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : bandMatrixOperator n width M i j = if InBand width i j then M i j else 0 := by
  change (if InBand width i j then
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj i : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ))
    else 0) M = _
  split_ifs <;> rfl

noncomputable def bandOperator (n m p width : ℕ) : Ambient n m p →L[ℂ] Ambient n m p :=
  (bandMatrixOperator n width).prodMap (ContinuousLinearMap.id ℂ _)

noncomputable def bandProjection {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p) :
    KempfNess.Realization n m p := (coordinateEquiv n m p).symm (bandOperator n m p width v.coordinates)

theorem bandProjection_A {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p) (i j : Fin n) :
    (bandProjection width v).A i j = if InBand width i j then v.A i j else 0 :=
  bandMatrixOperator_apply width v.A i j

theorem bandProjection_B {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p) :
    (bandProjection width v).B = v.B := rfl

theorem bandProjection_C {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p) :
    (bandProjection width v).C = v.C := rfl

def IsBanded {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p) : Prop :=
  ∀ i j, ¬ InBand width i j → v.A i j = 0

theorem bandProjection_isBanded {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p) :
    IsBanded width (bandProjection width v) := by
  intro i j h
  simp only [bandProjection_A, if_neg h]

theorem bandProjection_eq_of_banded {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p)
    (hv : IsBanded width v) : bandProjection width v = v := by
  apply (coordinateEquiv n m p).injective
  ext i j
  · change (bandProjection width v).A i j = v.A i j
    rw [bandProjection_A]
    split_ifs with h
    · rfl
    · exact (hv i j h).symm
  · rfl
  · rfl

theorem bandProjection_idempotent {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p) :
    bandProjection width (bandProjection width v) = bandProjection width v :=
  bandProjection_eq_of_banded width _ (bandProjection_isBanded width v)

theorem bandProjection_smul {n m p : ℕ} (width : ℕ) (v : KempfNess.Realization n m p) (a : ℂ) :
    bandProjection width (v.smul a) = (bandProjection width v).smul a := by
  apply (coordinateEquiv n m p).injective
  change bandOperator n m p width (a • v.coordinates) = a • bandOperator n m p width v.coordinates
  exact map_smul _ _ _

theorem bandProjection_selfAdjoint {n m p : ℕ} (width : ℕ) (v w : KempfNess.Realization n m p) :
    (bandProjection width v).frobenius w = v.frobenius (bandProjection width w) := by
  have hA : KempfNess.frobenius (bandProjection width v).A w.A =
      KempfNess.frobenius v.A (bandProjection width w).A := by
    unfold KempfNess.frobenius
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : InBand width i j
    · simp only [bandProjection_A, if_pos h]
    · simp only [bandProjection_A, if_neg h, star_zero, zero_mul, mul_zero]
  exact congrArg (fun z : ℂ => z + KempfNess.frobenius v.B w.B + KempfNess.frobenius v.C w.C) hA

theorem bandProjection_pairing_banded {n m p : ℕ} (width : ℕ)
    (v w : KempfNess.Realization n m p) (hw : IsBanded width w) :
    (bandProjection width v).frobenius w = v.frobenius w := by
  rw [bandProjection_selfAdjoint, bandProjection_eq_of_banded width w hw]

theorem bandProjection_isFrobeniusGradient {n m p : ℕ} (width : ℕ)
    (L : Ambient n m p → ℝ) (v G : KempfNess.Realization n m p)
    (hv : IsBanded width v) (hG : IsFrobeniusGradient L v G) :
    IsFrobeniusGradient (fun x => L (bandOperator n m p width x)) v (bandProjection width G) := by
  have he : bandOperator n m p width v.coordinates = v.coordinates :=
    congrArg coordinates (bandProjection_eq_of_banded width v hv)
  have hL : DifferentiableAt ℝ L (bandOperator n m p width v.coordinates) := by rw [he]; exact hG.1
  have hd := hL.hasFDerivAt.comp v.coordinates
    ((bandOperator n m p width).restrictScalars ℝ).hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  intro w
  change fderiv ℝ (L ∘ bandOperator n m p width) v.coordinates w.coordinates = _
  rw [hd.fderiv]
  change fderiv ℝ L (bandOperator n m p width v.coordinates) (bandProjection width w).coordinates = _
  rw [he, hG.2, bandProjection_selfAdjoint]

end KempfNess.Realization
