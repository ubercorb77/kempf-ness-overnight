import KempfNess.DenseMarkov
import KempfNess.ResidueMultiplierCalculus
import KempfNess.TransposeGradients

/-! The real multiplier functional and balancing Lagrangian have the native Markov-adjoint derivatives. -/

namespace KempfNess.MarkovMultipliers

open Matrix Realization DenseMarkov
open scoped Topology Matrix.Norms.Elementwise

noncomputable def matrixPairCLM {m p : ℕ} (theta : Matrix (Fin p) (Fin m) ℂ) :
    Matrix (Fin p) (Fin m) ℂ →L[ℝ] ℝ :=
  ∑ i, ∑ j, Complex.reCLM.comp (star (theta i j) • complexMatrixEntryRealCLM i j)

theorem matrixPairCLM_apply {m p : ℕ} (theta x : Matrix (Fin p) (Fin m) ℂ) :
    matrixPairCLM theta x = (KempfNess.frobenius theta x).re := by
  simp only [matrixPairCLM,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,complexMatrixEntryRealCLM,ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply,smul_eq_mul,KempfNess.frobenius,Complex.re_sum]
  rfl

noncomputable def multiplierFunctional {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (x : Ambient n m p) : ℝ :=
  ∑ k ∈ Finset.range K, matrixPairCLM (theta k)
    (((coordinateEquiv n m p).symm x).markov k - target k)

theorem multiplierFunctional_contDiff (n m p K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    ContDiff ℝ ⊤ (@multiplierFunctional n m p K theta target) :=
  ContDiff.sum fun k _ => (matrixPairCLM (theta k)).contDiff.comp
    (((complex_contDiff_markov_coordinates n m p k).restrict_scalars ℝ).sub contDiff_const)

theorem multiplierFunctional_fderiv_apply {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v w : KempfNess.Realization n m p) :
    fderiv ℝ (multiplierFunctional K theta target) v.coordinates w.coordinates =
      ((denseAdjoint v theta K).frobenius w).re := by
  have hd (k : ℕ) := (matrixPairCLM (theta k)).hasFDerivAt.comp v.coordinates
    (((markovCoordinates_hasFDerivAt v k).restrictScalars ℝ).sub_const (target k))
  have hs := HasFDerivAt.fun_sum (u := Finset.range K) (fun k _ => hd k)
  change HasFDerivAt (multiplierFunctional K theta target) _ v.coordinates at hs
  rw [hs.fderiv]
  have happ (k : ℕ) : (markovDerivative v k).restrictScalars ℝ w.coordinates =
      v.markovVariation w k := markovDerivative_apply v w k
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    happ,matrixPairCLM_apply]
  rw [denseAdjoint_pairing,Complex.re_sum]

theorem multiplierFunctional_gradient {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v : KempfNess.Realization n m p) :
    IsFrobeniusGradient (multiplierFunctional K theta target) v (denseAdjoint v theta K) :=
  ⟨(multiplierFunctional_contDiff n m p K theta target).differentiable (by simp) v.coordinates,
    multiplierFunctional_fderiv_apply K theta target v⟩

theorem energyCoordinates_contDiff (n m p : ℕ) : ContDiff ℝ ⊤ (@energyCoordinates n m p) := by
  have he : energyCoordinates = fun x : Ambient n m p => ambientRealPairing n m p x x := by
    funext x
    exact (ambientRealPairing_self ((coordinateEquiv n m p).symm x)).symm
  have h := (ambientRealPairing_contDiff n m p).comp (contDiff_id.prodMk contDiff_id)
  change ContDiff ℝ ⊤ (fun x : Ambient n m p => ambientRealPairing n m p x x) at h
  exact he.symm ▸ h

theorem energyCoordinates_fderiv_apply {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    fderiv ℝ energyCoordinates v.coordinates w.coordinates = 2*(v.frobenius w).re := by
  have hline : HasDerivAt (fun t : ℝ => v.coordinates + t • w.coordinates) w.coordinates 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w.coordinates).const_add v.coordinates
  have hd := ((energyCoordinates_contDiff n m p).differentiable (by simp) v.coordinates).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  have he := Equipartition.Multiplier.energy_line_hasDerivAt v w
  have heq (t : ℝ) : (coordinateEquiv n m p).symm (v.coordinates + t • w.coordinates) =
      v.add (w.smul (t : ℂ)) := by
    apply (coordinateEquiv n m p).injective
    simp only [Equiv.apply_symm_apply]
    ext i j <;> simp [coordinateEquiv,coordinates,Realization.add,Realization.smul,Complex.real_smul]
  have hfun : (fun t : ℝ => energyCoordinates (v.coordinates + t • w.coordinates)) =
      (fun t : ℝ => (v.add (w.smul (t : ℂ))).energy) := by
    funext t
    exact congrArg Realization.energy (heq t)
  dsimp only [Function.comp_def] at hd
  rw [hfun] at hd
  have h := hd.unique he
  rw [← Realization.frobenius_star_comm v w] at h
  simpa using h

noncomputable def lagrangian {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (x : Ambient n m p) : ℝ :=
  energyCoordinates x - 2 * multiplierFunctional K theta target x

theorem lagrangian_contDiff (n m p K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    ContDiff ℝ ⊤ (@lagrangian n m p K theta target) :=
  (energyCoordinates_contDiff n m p).sub
    (contDiff_const.mul (multiplierFunctional_contDiff n m p K theta target))

theorem lagrangian_fderiv_apply {n m p : ℕ} (K : ℕ)
    (theta target : ℕ → Matrix (Fin p) (Fin m) ℂ) (v w : KempfNess.Realization n m p) :
    fderiv ℝ (lagrangian K theta target) v.coordinates w.coordinates =
      2*((v.frobenius w).re - ((denseAdjoint v theta K).frobenius w).re) := by
  have he := (energyCoordinates_contDiff n m p).differentiable (by simp) v.coordinates
  have hm := (multiplierFunctional_contDiff n m p K theta target).differentiable (by simp) v.coordinates
  have hd := he.hasFDerivAt.sub (hm.hasFDerivAt.const_mul 2)
  change HasFDerivAt (lagrangian K theta target) _ v.coordinates at hd
  rw [hd.fderiv,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    energyCoordinates_fderiv_apply,multiplierFunctional_fderiv_apply]
  simp only [smul_eq_mul]
  ring

end KempfNess.MarkovMultipliers
