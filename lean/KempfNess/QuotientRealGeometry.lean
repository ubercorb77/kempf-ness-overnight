import KempfNess.ManifoldScalarRestriction
import KempfNess.QuotientHorizontalEquiv
import Mathlib.Data.Complex.FiniteDimensional

/-!
# The real manifold underlying the complex gauge quotient

The original charts and topology are retained. Their complex transitions
are real smooth, and the real derivative of the original projection is
exactly its already proved complex derivative restricted to real scalars.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem quotient_isRealManifold (n m p : ℕ) :
    IsManifold (𝓘(ℝ, TransferModel n m p)) ⊤ (TransferQuotient n m p) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨c, v⟩, rfl⟩ ⟨⟨d, w⟩, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using
    (quotientChart_transition_contDiff c d v w).restrict_scalars ℝ

attribute [instance] quotient_isRealManifold

theorem transferModel_finrank_real (n m p : ℕ) :
    Module.finrank ℝ (TransferModel n m p) = 2 * n * (m + p) := by
  simp only [TransferModel, Module.finrank_pi_fintype, Complex.finrank_real_complex,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem quotient_real_tangentSpace_finrank {n m p : ℕ} (q : TransferQuotient n m p) :
    Module.finrank ℝ (TangentSpace (𝓘(ℝ, TransferModel n m p)) q) = 2 * n * (m + p) :=
  transferModel_finrank_real n m p

theorem minimalLocus_isRealManifold (n m p : ℕ) :
    IsManifold (𝓘(ℝ, Ambient n m p)) ⊤ (MinimalLocus n m p) :=
  inferInstanceAs (IsManifold (𝓘(ℝ, Ambient n m p)) ⊤ (minimalOpenSet n m p))

attribute [instance] minimalLocus_isRealManifold

theorem transferQuotientMk_real_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, TransferModel n m p)) ⊤
      (@transferQuotientMk n m p) :=
  contMDiff_complex_to_real (transferQuotientMk_contMDiff n m p)

theorem transferQuotientMk_real_mfderiv {n m p : ℕ} (v : MinimalLocus n m p) :
    mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, TransferModel n m p)) transferQuotientMk v =
      (quotientDerivative v).restrictScalars ℝ :=
  mfderiv_complex_to_real ((transferQuotientMk_contMDiff n m p) v)

theorem quotientSection_real_contMDiff {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, Ambient n m p)) ⊤
      (quotientSection (p := p) c) :=
  contMDiff_complex_to_real (quotientSection_contMDiff c)

end KempfNess.Realization
