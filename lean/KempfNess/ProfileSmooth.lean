import KempfNess.ProfileManifold

/-!
Smooth residual coordinates, actual profile-energy descent and native tangent dimensions.
-/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology Manifold

noncomputable def scaledGramFormula {n : ℕ} (X : ProfileModel n) : HermitianMatrix n :=
  hermitianProjection n (fun i j => star (X.2 i) * (X.1 : Matrix (Fin n) (Fin n) ℂ) i j * X.2 j)

theorem scaledGramFormula_contDiff (n : ℕ) : ContDiff ℝ ⊤ (@scaledGramFormula n) := by
  have hs : ContDiff ℝ ⊤ (star : ℂ → ℂ) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
  have hG : ContDiff ℝ ⊤ (fun X : ProfileModel n => (X.1 : Matrix (Fin n) (Fin n) ℂ)) :=
    (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtypeL.contDiff.comp contDiff_fst
  have hm : ContDiff ℝ ⊤ (fun X : ProfileModel n =>
      fun i j => star (X.2 i) * (X.1 : Matrix (Fin n) (Fin n) ℂ) i j * X.2 j) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have ht (k : Fin n) : ContDiff ℝ ⊤ (fun X : ProfileModel n => X.2 k) := by fun_prop
    have hGij : ContDiff ℝ ⊤ (fun X : ProfileModel n => (X.1 : Matrix (Fin n) (Fin n) ℂ) i j) :=
      (contDiff_apply ℝ ℂ j).comp ((contDiff_apply ℝ (Fin n → ℂ) i).comp hG)
    exact ((hs.comp (ht i)).mul hGij).mul (ht j)
  exact (hermitianProjection n).contDiff.comp hm

theorem scaledGramFormula_eq {n : ℕ} (G : PositiveGram n) (t : ComplexTorus n) :
    scaledGramFormula (G.val, t.val) = (positiveCongruence G (scalingUnit t.val t.property)).val := by
  have he : (fun i j => star (t.val i) * (G.val : Matrix (Fin n) (Fin n) ℂ) i j * t.val j) =
      ((positiveCongruence G (scalingUnit t.val t.property)).val : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp [positiveCongruence, scalingUnit,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
  apply Subtype.ext
  change (hermitianProjection n _ : Matrix (Fin n) (Fin n) ℂ) = _
  rw [he]
  exact hermitianProjection_coe _ (positiveCongruence G (scalingUnit t.val t.property)).val.property

noncomputable def effectiveGramFormula {n : ℕ} (X : ProfileModel n) : HermitianMatrix n :=
  scaledGramFormula (X.1, fun i => (X.2 i)⁻¹)

theorem effectiveGramFormula_contDiffAt {n : ℕ} (X : ProfileModel n) (ht : ∀ i, X.2 i ≠ 0) :
    ContDiffAt ℝ ⊤ (@effectiveGramFormula n) X := by
  have hi : ContDiffAt ℝ ⊤ (fun Y : ProfileModel n => fun i => (Y.2 i)⁻¹) X := by
    apply contDiffAt_pi.mpr
    intro i
    exact (show ContDiffAt ℝ ⊤ (fun Y : ProfileModel n => Y.2 i) X by fun_prop).inv (ht i)
  exact (scaledGramFormula_contDiff n).contDiffAt.comp X (contDiffAt_fst.prodMk hi)

noncomputable def profileCoordinates {n : ℕ} (x : ProfilePoint n) : ProfileModel n :=
  (x.1.val, x.2.val)

theorem effectiveGramFormula_eq {n : ℕ} (x : ProfilePoint n) :
    effectiveGramFormula (profileCoordinates x) = (effectiveGram x).val := by
  change scaledGramFormula (x.1.val, (torusInv x.2).val) = _
  rw [scaledGramFormula_eq, scalingUnit_torusInv]
  rfl

theorem profileCoordinates_contMDiff (n : ℕ) :
    ContMDiff ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ)))
      (𝓘(ℝ, ProfileModel n)) ⊤ (@profileCoordinates n) := by
  apply (contMDiff_prod_module_iff _).mpr
  exact ⟨(contMDiff_subtype_val (U := positiveGramOpenSet n)).comp contMDiff_fst,
    (contMDiff_subtype_val (U := complexTorusOpenSet n)).comp contMDiff_snd⟩

theorem effectiveGram_contMDiff (n : ℕ) :
    ContMDiff ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ)))
      (𝓘(ℝ, HermitianMatrix n)) ⊤ (@effectiveGram n) := by
  apply (contMDiff_intoOpen_iff _ (positiveGramOpenSet n) effectiveGram).mpr
  have he : (fun x : ProfilePoint n => (effectiveGram x).val) =
      fun x => effectiveGramFormula (profileCoordinates x) :=
    funext (fun x => (effectiveGramFormula_eq x).symm)
  rw [he]
  intro x
  exact (effectiveGramFormula_contDiffAt (profileCoordinates x) x.2.property).contMDiffAt.comp x
    (profileCoordinates_contMDiff n x)

theorem profileTrivialization_contMDiff (n : ℕ) :
    ContMDiff ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ)))
      ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ))) ⊤ (profileTrivialization n) :=
  (effectiveGram_contMDiff n).prodMk contMDiff_snd

theorem profileTrivialization_symm_contMDiff (n : ℕ) :
    ContMDiff ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ)))
      ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ))) ⊤ (profileTrivialization n).symm := by
  apply ContMDiff.prodMk _ contMDiff_snd
  apply (contMDiff_intoOpen_iff _ (positiveGramOpenSet n) _).mpr
  have he : (fun x : ProfilePoint n =>
      (positiveCongruence x.1 (scalingUnit x.2.val x.2.property)).val) =
      fun x => scaledGramFormula (profileCoordinates x) :=
    funext (fun x => (scaledGramFormula_eq x.1 x.2).symm)
  rw [he]
  exact (scaledGramFormula_contDiff n).contMDiff.comp (profileCoordinates_contMDiff n)

theorem rescalePorts_one {n m p : ℕ} (v : KempfNess.Realization n m p) :
    rescalePorts v (fun _ => 1) = v := by
  apply (coordinateEquiv n m p).injective
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp [rescalePorts]

theorem profileEnergy_effectiveGram {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (x : ProfilePoint n) :
    profileEnergy v (x.1.val : Matrix (Fin n) (Fin n) ℂ) x.2.val =
      Shear.gramEnergy v ((effectiveGram x).val : Matrix (Fin n) (Fin n) ℂ) := by
  have he := profileEnergy_residual_gauge v l hA (x.1.val : Matrix (Fin n) (Fin n) ℂ)
    x.1.property x.2.val (torusInv x.2).val (torusInv x.2).property
  have ht : (fun i => x.2.val i * (torusInv x.2).val i) = fun _ => (1 : ℂ) := by
    funext i
    exact mul_inv_cancel₀ (x.2.property i)
  rw [ht, profileEnergy, rescalePorts_one] at he
  exact he.symm

theorem residualQuotientMk_contMDiff (n : ℕ) :
    ContMDiff ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ)))
      (𝓘(ℝ, HermitianMatrix n)) ⊤ (Quotient.mk (residualSetoid n)) := by
  have h : ContMDiff ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ)))
      (𝓘(ℝ, HermitianMatrix n)) ⊤
      (residualQuotientCoordinates n ∘ Quotient.mk (residualSetoid n)) :=
    (contMDiff_subtype_val (U := positiveGramOpenSet n)).comp (effectiveGram_contMDiff n)
  exact h.of_comp_isOpenEmbedding (residualQuotientCoordinates_openEmbedding n)

theorem residualQuotientHomeomorph_contMDiff (n : ℕ) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (residualQuotientHomeomorph n) := by
  apply (contMDiff_intoOpen_iff _ (positiveGramOpenSet n) _).mpr
  exact residualQuotientCoordinates_contMDiff n

theorem residualQuotientHomeomorph_symm_contMDiff (n : ℕ) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (residualQuotientHomeomorph n).symm := by
  have he : residualQuotientCoordinates n ∘ (residualQuotientHomeomorph n).symm =
      fun G : PositiveGram n => G.val := by
    funext G
    change (residualQuotientHomeomorph n ((residualQuotientHomeomorph n).symm G)).val = G.val
    rw [(residualQuotientHomeomorph n).apply_symm_apply]
  have h : ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (residualQuotientCoordinates n ∘ (residualQuotientHomeomorph n).symm) := by
    rw [he]
    exact contMDiff_subtype_val (U := positiveGramOpenSet n)
  exact h.of_comp_isOpenEmbedding (residualQuotientCoordinates_openEmbedding n)

theorem profilePoint_tangentSpace_finrank {n : ℕ} (x : ProfilePoint n) :
    Module.finrank ℝ (TangentSpace ((𝓘(ℝ, HermitianMatrix n)).prod (𝓘(ℝ, Fin n → ℂ))) x) =
      n * n + 2 * n := profilePoint_model_finrank n

theorem complexTorus_tangentSpace_finrank {n : ℕ} (t : ComplexTorus n) :
    Module.finrank ℝ (TangentSpace (𝓘(ℝ, Fin n → ℂ)) t) = 2 * n := complexTorus_model_finrank n

theorem residualQuotient_tangentSpace_finrank {n : ℕ} (q : Quotient (residualSetoid n)) :
    Module.finrank ℝ (TangentSpace (𝓘(ℝ, HermitianMatrix n)) q) = n * n := hermitianMatrix_finrank n


end KempfNess.Master
