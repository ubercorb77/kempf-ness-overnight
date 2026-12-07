import KempfNess.ProfileQuotient
import KempfNess.OpenManifoldCalculus

/-!
Actual open-subset and residual-quotient manifolds for the profile coordinates, with their real dimensions.
-/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology Manifold

theorem complexTorus_isOpen (n : ℕ) : IsOpen {t : Fin n → ℂ | ∀ i, t i ≠ 0} := by
  have h := isOpen_iInter_of_finite (fun i : Fin n =>
    (isOpen_ne (x := (0 : ℂ))).preimage (continuous_apply i : Continuous (fun t : Fin n → ℂ => t i)))
  simpa only [Set.setOf_forall] using h

def positiveGramOpenSet (n : ℕ) : TopologicalSpace.Opens (HermitianMatrix n) :=
  ⟨{G | (G : Matrix (Fin n) (Fin n) ℂ).PosDef}, positiveGram_isOpen n⟩

def complexTorusOpenSet (n : ℕ) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨{t | ∀ i, t i ≠ 0}, complexTorus_isOpen n⟩

noncomputable def positiveGramChartedSpace (n : ℕ) : ChartedSpace (HermitianMatrix n) (PositiveGram n) :=
  inferInstanceAs (ChartedSpace (HermitianMatrix n) (positiveGramOpenSet n))

noncomputable def complexTorusChartedSpace (n : ℕ) : ChartedSpace (Fin n → ℂ) (ComplexTorus n) :=
  inferInstanceAs (ChartedSpace (Fin n → ℂ) (complexTorusOpenSet n))

attribute [instance] positiveGramChartedSpace complexTorusChartedSpace

theorem positiveGram_isManifold (n : ℕ) : IsManifold (𝓘(ℝ, HermitianMatrix n)) ⊤ (PositiveGram n) :=
  inferInstanceAs (IsManifold (𝓘(ℝ, HermitianMatrix n)) ⊤ (positiveGramOpenSet n))

theorem complexTorus_isManifold (n : ℕ) : IsManifold (𝓘(ℝ, Fin n → ℂ)) ⊤ (ComplexTorus n) :=
  inferInstanceAs (IsManifold (𝓘(ℝ, Fin n → ℂ)) ⊤ (complexTorusOpenSet n))

attribute [instance] positiveGram_isManifold complexTorus_isManifold

abbrev ProfileModel (n : ℕ) := HermitianMatrix n × (Fin n → ℂ)

theorem profilePoint_isManifold (n : ℕ) :
    IsManifold ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ))) ⊤ (ProfilePoint n) := by
  infer_instance

theorem complexTorus_model_finrank (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem profilePoint_model_finrank (n : ℕ) : Module.finrank ℝ (ProfileModel n) = n * n + 2 * n := by
  rw [Module.finrank_prod, hermitianMatrix_finrank, complexTorus_model_finrank]

noncomputable def positiveGramOne (n : ℕ) : PositiveGram n :=
  ⟨⟨1, Matrix.isHermitian_one⟩, Matrix.PosDef.one⟩

theorem residualQuotient_nonempty (n : ℕ) : Nonempty (Quotient (residualSetoid n)) :=
  ⟨Quotient.mk (residualSetoid n) (profileSection (positiveGramOne n))⟩

attribute [instance] residualQuotient_nonempty

noncomputable def residualQuotientCoordinates (n : ℕ) :
    Quotient (residualSetoid n) → HermitianMatrix n :=
  fun q => (residualQuotientHomeomorph n q).val

theorem residualQuotientCoordinates_openEmbedding (n : ℕ) :
    Topology.IsOpenEmbedding (residualQuotientCoordinates n) :=
  (positiveGram_isOpen n).isOpenEmbedding_subtypeVal.comp
    (residualQuotientHomeomorph n).isOpenEmbedding

noncomputable def residualQuotientChartedSpace (n : ℕ) :
    ChartedSpace (HermitianMatrix n) (Quotient (residualSetoid n)) :=
  (residualQuotientCoordinates_openEmbedding n).singletonChartedSpace

attribute [instance] residualQuotientChartedSpace

theorem residualQuotient_isManifold (n : ℕ) :
    IsManifold (𝓘(ℝ, HermitianMatrix n)) ⊤ (Quotient (residualSetoid n)) :=
  (residualQuotientCoordinates_openEmbedding n).isManifold_singleton

attribute [instance] residualQuotient_isManifold

theorem residualQuotientCoordinates_contMDiff (n : ℕ) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (residualQuotientCoordinates n) :=
  contMDiff_isOpenEmbedding (residualQuotientCoordinates_openEmbedding n)

theorem profile_parameter_dimensions (n : ℕ) :
    IsManifold ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ))) ⊤ (ProfilePoint n) ∧
    Module.finrank ℝ (ProfileModel n) = n * n + 2 * n ∧
    IsManifold (𝓘(ℝ, Fin n → ℂ)) ⊤ (ComplexTorus n) ∧
    Module.finrank ℝ (Fin n → ℂ) = 2 * n ∧
    IsManifold (𝓘(ℝ, HermitianMatrix n)) ⊤ (Quotient (residualSetoid n)) ∧
    Module.finrank ℝ (HermitianMatrix n) = n * n :=
  ⟨profilePoint_isManifold n, profilePoint_model_finrank n,
    complexTorus_isManifold n, complexTorus_model_finrank n,
    residualQuotient_isManifold n, hermitianMatrix_finrank n⟩

end KempfNess.Master
