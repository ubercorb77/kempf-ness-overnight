import KempfNess.ProfileFiber

/-! Inherited fiber topology, the open Gram quotient map, and the actual unitary quotient. -/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology Manifold

theorem matrix_inv_continuousAt_isUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M) :
    ContinuousAt (fun N : Matrix (Fin n) (Fin n) ℂ => N⁻¹) M := by
  have hd : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  apply continuousAt_matrix_inv
  have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := funext Ring.inverse_eq_inv
  rw [he]
  exact continuousAt_inv₀ hd

theorem matrixUnits_openEmbedding (n : ℕ) :
    Topology.IsOpenEmbedding (Units.val : (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨Units.isEmbedding_val_mk'
    (fun M hM => (matrix_inv_continuousAt_isUnit M hM).continuousWithinAt)
    (fun g => (Matrix.coe_units_inv g).symm), ?_⟩
  have hr : Set.range (Units.val : (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) =
      {M | IsUnit M} := by
    ext M
    constructor
    · rintro ⟨g, rfl⟩
      exact g.isUnit
    · intro hM
      exact ⟨hM.unit, hM.unit_spec⟩
  rw [hr]
  simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using
    (isOpen_ne (x := (0 : ℂ))).preimage
      (continuous_id.matrix_det : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det))

theorem fiberGauge_val_reachFrame {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) (w : FixedTransferFiber v) :
    (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ) = (fiberRealization w).reachFrame c := by
  have he := reachFrame_gauge v (fiberGauge v hv w) c
  rw [fiberGauge_spec, hc, Matrix.mul_one] at he
  exact he.symm

theorem fiberGauge_continuous {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Continuous (fiberGauge v hv) := by
  apply (matrixUnits_openEmbedding n).isEmbedding.isInducing.continuous_iff.mpr
  obtain ⟨c, hc⟩ := controllable_exists_reachFrame_identity v hv.1
  have he : Units.val ∘ fiberGauge v hv =
      fun w : FixedTransferFiber v => (fiberRealization w).reachFrame c :=
    funext (fiberGauge_val_reachFrame v hv c hc)
  rw [he]
  exact (complex_contDiff_reachFrame_coordinates n m p c).continuous.comp continuous_subtype_val

theorem fiberOfGauge_continuous {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Continuous (fiberOfGauge v) := by
  apply Continuous.subtype_mk
  change Continuous (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ =>
    ((g : Matrix (Fin n) (Fin n) ℂ) * v.A * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ),
      (g : Matrix (Fin n) (Fin n) ℂ) * v.B,
      v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)))
  exact ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_coe_inv).prodMk
    ((Units.continuous_val.matrix_mul continuous_const).prodMk
      (continuous_const.matrix_mul Units.continuous_coe_inv))

noncomputable def fiberGaugeHomeomorph {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    FixedTransferFiber v ≃ₜ (Matrix (Fin n) (Fin n) ℂ)ˣ where
  toEquiv := fiberGaugeEquiv v hv
  continuous_toFun := fiberGauge_continuous v hv
  continuous_invFun := fiberOfGauge_continuous v

noncomputable def unitGram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : PositiveGram n :=
  ⟨⟨(g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ),
    (gauge_gram_posDef g).isHermitian⟩, gauge_gram_posDef g⟩

theorem unitGram_continuous (n : ℕ) : Continuous (@unitGram n) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact Units.continuous_val.matrix_conjTranspose.matrix_mul Units.continuous_val

theorem unitGram_surjective (n : ℕ) : Function.Surjective (@unitGram n) := by
  intro G
  obtain ⟨g, _, hg⟩ := exists_gauge_with_gram (G.val : Matrix (Fin n) (Fin n) ℂ) G.property
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hg

theorem unitGram_isOpenMap (n : ℕ) : IsOpenMap (@unitGram n) := by
  apply ((positiveGram_isOpen n).isOpenEmbedding_subtypeVal.isOpenMap_iff).mpr
  change IsOpenMap ((Subtype.val : PositiveGram n → HermitianMatrix n) ∘ (@unitGram n))
  have he : (Subtype.val : PositiveGram n → HermitianMatrix n) ∘ (@unitGram n) =
      (@gramHermitian n) ∘ Units.val := by
    funext g
    apply Subtype.ext
    exact (gramHermitian_coe (g : Matrix (Fin n) (Fin n) ℂ)).symm
  rw [he]
  apply isOpenMap_iff_nhds_le.mpr
  intro g
  rw [← Filter.map_map, (matrixUnits_openEmbedding n).map_nhds_eq]
  have hs : HasStrictFDerivAt (@gramHermitian n)
      (fderiv ℝ (@gramHermitian n) (g : Matrix (Fin n) (Fin n) ℂ))
      (g : Matrix (Fin n) (Fin n) ℂ) :=
    (gramHermitian_contDiff n).hasStrictFDerivAt (by simp)
  exact (hs.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (gramHermitian_derivative_surjective g))).symm.le

theorem unitGram_isQuotientMap (n : ℕ) : Topology.IsQuotientMap (@unitGram n) :=
  (unitGram_isOpenMap n).isQuotientMap (unitGram_continuous n) (unitGram_surjective n)

theorem fiberGram_continuous {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Continuous (fiberGram v hv) :=
  (unitGram_continuous n).comp (fiberGauge_continuous v hv)

theorem fiberGram_isQuotientMap {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Topology.IsQuotientMap (fiberGram v hv) :=
  (unitGram_isQuotientMap n).comp (fiberGaugeHomeomorph v hv).isQuotientMap

noncomputable def fiberUnitaryQuotientHomeomorph {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Quotient (fiberUnitarySetoid v hv) ≃ₜ PositiveGram n :=
  (fiberGram_isQuotientMap v hv).homeomorph (f := ⟨fiberGram v hv, fiberGram_continuous v hv⟩)

theorem fiberUnitaryQuotientHomeomorph_mk {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    fiberUnitaryQuotientHomeomorph v hv (Quotient.mk (fiberUnitarySetoid v hv) w) =
      fiberGram v hv w := rfl

end KempfNess.Master
