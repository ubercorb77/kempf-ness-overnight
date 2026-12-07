import KempfNess.ProfileFiberRealization

/-! Smooth fiber and unitary-quotient structures in their inherited topologies. -/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology Manifold

theorem fixedTransferFiber_nonempty {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Nonempty (FixedTransferFiber v) := ⟨fiberOfGauge v 1⟩

attribute [instance] fixedTransferFiber_nonempty

noncomputable def fixedFiberCoordinates {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    FixedTransferFiber v → Matrix (Fin n) (Fin n) ℂ := Units.val ∘ fiberGauge v hv

theorem fixedFiberCoordinates_openEmbedding {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Topology.IsOpenEmbedding (fixedFiberCoordinates v hv) :=
  (matrixUnits_openEmbedding n).comp (fiberGaugeHomeomorph v hv).isOpenEmbedding

noncomputable def fixedFiberChartedSpace {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ChartedSpace (Matrix (Fin n) (Fin n) ℂ) (FixedTransferFiber v) :=
  (fixedFiberCoordinates_openEmbedding v hv).singletonChartedSpace

theorem fixedFiber_isManifold {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fixedFiberChartedSpace v hv
    IsManifold (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) ⊤ (FixedTransferFiber v) :=
  (fixedFiberCoordinates_openEmbedding v hv).isManifold_singleton

theorem fixedFiberCoordinates_contMDiff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fixedFiberChartedSpace v hv
    ContMDiff (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) ⊤
      (fixedFiberCoordinates v hv) :=
  contMDiff_isOpenEmbedding (fixedFiberCoordinates_openEmbedding v hv)

theorem fixedFiber_tangentSpace_finrank {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    letI := fixedFiberChartedSpace v hv
    Module.finrank ℝ (TangentSpace (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) w) = 2 * n * n :=
  complexMatrix_finrank_real n n

theorem fiberUnitaryQuotient_nonempty {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Nonempty (Quotient (fiberUnitarySetoid v hv)) :=
  ⟨Quotient.mk (fiberUnitarySetoid v hv) (fiberOfGauge v 1)⟩

attribute [instance] fiberUnitaryQuotient_nonempty

noncomputable def fiberUnitaryQuotientCoordinates {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Quotient (fiberUnitarySetoid v hv) → HermitianMatrix n :=
  fun q => (fiberUnitaryQuotientHomeomorph v hv q).val

theorem fiberUnitaryQuotientCoordinates_openEmbedding {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Topology.IsOpenEmbedding (fiberUnitaryQuotientCoordinates v hv) :=
  (positiveGram_isOpen n).isOpenEmbedding_subtypeVal.comp
    (fiberUnitaryQuotientHomeomorph v hv).isOpenEmbedding

noncomputable def fiberUnitaryQuotientChartedSpace {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ChartedSpace (HermitianMatrix n) (Quotient (fiberUnitarySetoid v hv)) :=
  (fiberUnitaryQuotientCoordinates_openEmbedding v hv).singletonChartedSpace

theorem fiberUnitaryQuotient_isManifold {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fiberUnitaryQuotientChartedSpace v hv
    IsManifold (𝓘(ℝ, HermitianMatrix n)) ⊤ (Quotient (fiberUnitarySetoid v hv)) :=
  (fiberUnitaryQuotientCoordinates_openEmbedding v hv).isManifold_singleton

theorem fiberUnitaryQuotientCoordinates_contMDiff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fiberUnitaryQuotientChartedSpace v hv
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (fiberUnitaryQuotientCoordinates v hv) :=
  contMDiff_isOpenEmbedding (fiberUnitaryQuotientCoordinates_openEmbedding v hv)

theorem fiberUnitaryQuotient_tangentSpace_finrank {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (q : Quotient (fiberUnitarySetoid v hv)) :
    letI := fiberUnitaryQuotientChartedSpace v hv
    Module.finrank ℝ (TangentSpace (𝓘(ℝ, HermitianMatrix n)) q) = n * n :=
  hermitianMatrix_finrank n

theorem fiberUnitaryQuotientHomeomorph_contMDiff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fiberUnitaryQuotientChartedSpace v hv
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (fiberUnitaryQuotientHomeomorph v hv) := by
  letI := fiberUnitaryQuotientChartedSpace v hv
  apply (contMDiff_intoOpen_iff _ (positiveGramOpenSet n) _).mpr
  exact fiberUnitaryQuotientCoordinates_contMDiff v hv

theorem fiberUnitaryQuotientHomeomorph_symm_contMDiff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fiberUnitaryQuotientChartedSpace v hv
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (fiberUnitaryQuotientHomeomorph v hv).symm := by
  letI := fiberUnitaryQuotientChartedSpace v hv
  have he : fiberUnitaryQuotientCoordinates v hv ∘ (fiberUnitaryQuotientHomeomorph v hv).symm =
      fun G : PositiveGram n => G.val := by
    funext G
    change (fiberUnitaryQuotientHomeomorph v hv
      ((fiberUnitaryQuotientHomeomorph v hv).symm G)).val = G.val
    rw [(fiberUnitaryQuotientHomeomorph v hv).apply_symm_apply]
  have h : ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (fiberUnitaryQuotientCoordinates v hv ∘ (fiberUnitaryQuotientHomeomorph v hv).symm) := by
    rw [he]
    exact contMDiff_subtype_val (U := positiveGramOpenSet n)
  exact h.of_comp_isOpenEmbedding (fiberUnitaryQuotientCoordinates_openEmbedding v hv)

theorem profileFiberQuotientHomeomorph_contMDiff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fiberUnitaryQuotientChartedSpace v hv
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (profileFiberQuotientHomeomorph v hv) := by
  letI := fiberUnitaryQuotientChartedSpace v hv
  exact (fiberUnitaryQuotientHomeomorph_symm_contMDiff v hv).comp
    (residualQuotientHomeomorph_contMDiff n)

theorem profileFiberQuotientHomeomorph_symm_contMDiff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fiberUnitaryQuotientChartedSpace v hv
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (profileFiberQuotientHomeomorph v hv).symm := by
  letI := fiberUnitaryQuotientChartedSpace v hv
  exact (residualQuotientHomeomorph_symm_contMDiff n).comp
    (fiberUnitaryQuotientHomeomorph_contMDiff v hv)

theorem fiberUnitaryQuotientMk_contMDiff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fixedFiberChartedSpace v hv
    letI := fiberUnitaryQuotientChartedSpace v hv
    ContMDiff (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (Quotient.mk (fiberUnitarySetoid v hv)) := by
  letI := fixedFiberChartedSpace v hv
  letI := fiberUnitaryQuotientChartedSpace v hv
  have he : fiberUnitaryQuotientCoordinates v hv ∘ Quotient.mk (fiberUnitarySetoid v hv) =
      (@gramHermitian n) ∘ fixedFiberCoordinates v hv := by
    funext w
    apply Subtype.ext
    exact (gramHermitian_coe (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ)).symm
  have h : ContMDiff (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (fiberUnitaryQuotientCoordinates v hv ∘ Quotient.mk (fiberUnitarySetoid v hv)) := by
    rw [he]
    exact (gramHermitian_contDiff n).contMDiff.comp (fixedFiberCoordinates_contMDiff v hv)
  exact h.of_comp_isOpenEmbedding (fiberUnitaryQuotientCoordinates_openEmbedding v hv)

end KempfNess.Master
