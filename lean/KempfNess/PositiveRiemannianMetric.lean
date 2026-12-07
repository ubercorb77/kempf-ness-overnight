import KempfNess.PositiveMetricForm
import KempfNess.EnergyCompact
import KempfNess.SmoothBilinearField

/-!
# The smooth canonical Riemannian metric with the inherited topology

The norm helpers name existing norm structures to make instance resolution explicit. The tangent-bundle metric is constructed, not assumed.
-/

namespace KempfNess.PositiveCone

open Bundle Matrix Master Realization
open scoped ComplexOrder Topology Manifold Matrix.Norms.Elementwise

noncomputable def hermitianNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (HermitianMatrix n) :=
  inferInstance

noncomputable def hermitianNormedSpace (n : ℕ) : NormedSpace ℝ (HermitianMatrix n) :=
  inferInstance

attribute [local instance] hermitianNormedAddCommGroup hermitianNormedSpace

noncomputable def hermitianOperatorNorm (n : ℕ) :
    NormedAddCommGroup (HermitianMatrix n →L[ℝ] HermitianMatrix n) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable def hermitianDualNorm (n : ℕ) :
    NormedAddCommGroup (HermitianMatrix n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

attribute [local instance] hermitianOperatorNorm hermitianDualNorm

noncomputable def hermitianBilinearNorm (n : ℕ) :
    NormedAddCommGroup (HermitianMatrix n →L[ℝ] HermitianMatrix n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

attribute [local instance] hermitianBilinearNorm

theorem affineMetricForm_isVonNBounded {n : ℕ} (P : PositiveGram n) :
    Bornology.IsVonNBounded ℝ {X : HermitianMatrix n | affineMetricForm P X X < 1} := by
  apply (NormedSpace.isVonNBounded_iff ℝ).mpr
  apply isBounded_iff_forall_norm_le.mpr
  let e := hermitianSandwichEquiv (squareRoot (inverse P))
  refine ⟨‖e.symm.toContinuousLinearMap‖ * 2, ?_⟩
  intro X hX
  have he : hermitianPairing n (e X) (e X) < 1 := by
    change affineMetricForm P X X < 1 at hX
    rwa [affineMetricForm_whitening] at hX
  have hn : ‖e X‖ ≤ hermitianPairing n (e X) (e X) + 1 := by
    rw [hermitianPairing_apply]
    exact matrix_norm_le_frobenius_self_re_add_one (e X).val
  calc
    ‖X‖ = ‖e.symm (e X)‖ := congrArg norm (e.symm_apply_apply X).symm
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e X‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (hermitianPairing n (e X) (e X) + 1) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem hermitianSandwich_contDiff (n : ℕ) :
    ContDiff ℝ ⊤ (fun z : HermitianMatrix n × HermitianMatrix n =>
      hermitianSandwich z.1 z.2) := by
  have hc : ContDiff ℝ ⊤ (fun X : HermitianMatrix n => X.val) :=
    (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtypeL.contDiff
  have hf (i j : Fin n) : ContDiff ℝ ⊤
      (fun z : HermitianMatrix n × HermitianMatrix n => z.1.val i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hc i) j).comp contDiff_fst
  have hs (i j : Fin n) : ContDiff ℝ ⊤
      (fun z : HermitianMatrix n × HermitianMatrix n => z.2.val i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hc i) j).comp contDiff_snd
  have hm : ContDiff ℝ ⊤ (fun z : HermitianMatrix n × HermitianMatrix n =>
      z.1.val * z.2.val * z.1.val) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum (fun k _ =>
      (ContDiff.sum (fun l _ => (hf i l).mul (hs l k))).mul (hf k j))
  exact (hermitianProjection n).contDiff.comp hm

theorem positiveTangentCoordinates_contMDiff (n : ℕ) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n)).tangent (𝓘(ℝ, HermitianMatrix n)) ⊤
      (fun z : TangentBundle (𝓘(ℝ, HermitianMatrix n)) (PositiveGram n) => z.2) := by
  have h := (contMDiff_snd_tangentBundle_modelSpace (HermitianMatrix n)
    (𝓘(ℝ, HermitianMatrix n))).comp
      ((contMDiff_subtype_val (I := 𝓘(ℝ, HermitianMatrix n)) (n := ⊤)
        (U := positiveGramOpenSet n)).contMDiff_tangentMap (m := ⊤) (by simp))
  change ContMDiff (𝓘(ℝ, HermitianMatrix n)).tangent (𝓘(ℝ, HermitianMatrix n)) ⊤
    (fun z : TangentBundle (𝓘(ℝ, HermitianMatrix n)) (PositiveGram n) =>
      mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n))
        (Subtype.val : PositiveGram n → HermitianMatrix n) z.proj z.2) at h
  have he : (fun z : TangentBundle (𝓘(ℝ, HermitianMatrix n)) (PositiveGram n) =>
      mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n))
        (Subtype.val : PositiveGram n → HermitianMatrix n) z.proj z.2) =
      (fun z => z.2) := by
    funext z
    erw [openInclusion_mfderiv (positiveGramOpenSet n) z.proj]
    rfl
  rwa [he] at h

theorem affineMetricForm_contMDiff (n : ℕ) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n))
      ((𝓘(ℝ, HermitianMatrix n)).prod
        (𝓘(ℝ, HermitianMatrix n →L[ℝ] HermitianMatrix n →L[ℝ] ℝ))) ⊤
      (fun P : PositiveGram n =>
        TotalSpace.mk' (HermitianMatrix n →L[ℝ] HermitianMatrix n →L[ℝ] ℝ)
          P (affineMetricForm P)) := by
  intro P₀
  refine contMDiffAt_bilinearField_of_vectorFields (E := HermitianMatrix n)
    (M := PositiveGram n) affineMetricForm P₀ ?_
  intro X Y hX hY
  have hx := (positiveTangentCoordinates_contMDiff n).contMDiffAt.comp P₀ hX
  have hy := (positiveTangentCoordinates_contMDiff n).contMDiffAt.comp P₀ hY
  have hi : ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (fun P : PositiveGram n => (inverse P).val) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, HermitianMatrix n)) (n := ⊤)
      (U := positiveGramOpenSet n)).comp (inverse_contMDiff n)
  have hs := (hermitianSandwich_contDiff n).contMDiff.contMDiffAt.comp P₀
    (hi.contMDiffAt.prodMk_space hx)
  have hp : ContMDiffAt (𝓘(ℝ, HermitianMatrix n))
      (𝓘(ℝ, HermitianMatrix n →L[ℝ] ℝ)) ⊤
      (fun P => hermitianPairing n (hermitianSandwich (inverse P).val (X P))) P₀ :=
    (hermitianPairing n).contDiff.contMDiff.contMDiffAt.comp P₀ hs
  exact hp.clm_apply hy

noncomputable def affineRiemannianMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, HermitianMatrix n)) ⊤ (HermitianMatrix n)
      (TangentSpace (𝓘(ℝ, HermitianMatrix n)) (M := PositiveGram n)) where
  inner := affineMetricForm
  symm := affineMetricForm_symm
  pos := affineMetricForm_pos
  isVonNBounded := affineMetricForm_isVonNBounded
  contMDiff := affineMetricForm_contMDiff n

theorem affineRiemannianMetric_trace {n : ℕ} (P : PositiveGram n)
    (X Y : TangentSpace (𝓘(ℝ, HermitianMatrix n)) P) :
    (affineRiemannianMetric n).inner P X Y =
      (Matrix.trace ((P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ * X.val *
        (P.val : Matrix (Fin n) (Fin n) ℂ)⁻¹ * Y.val)).re :=
  affineMetricForm_trace P X Y

theorem affineRiemannianMetric_inverse {n : ℕ} (P : PositiveGram n)
    (X Y : TangentSpace (𝓘(ℝ, HermitianMatrix n)) P) :
    (affineRiemannianMetric n).inner (inverse P)
      (mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P X)
      (mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P Y) =
      (affineRiemannianMetric n).inner P X Y := by
  rw [inverse_mfderiv_apply, inverse_mfderiv_apply]
  exact affineMetricForm_inverse P X Y

end KempfNess.PositiveCone
