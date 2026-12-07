import KempfNess.CMCalculus
import KempfNess.CMAdjoint

/-!
# The CM source builder and its actual parameter derivative

The source sets the diagonal of its gap array to infinity before taking
reciprocals. Its exact-arithmetic effect is a zero diagonal in `inverseGap`.
Off-diagonal denominators are nonzero on the distinct-coordinate domain.
The builder and its variation are identified with the existing CM realization.
-/

namespace KempfNess.CMGradient

open Matrix Realization
open scoped Matrix.Norms.Elementwise

noncomputable def inverseGap {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else (x i - x j)⁻¹

noncomputable def wedge {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v i * u j - u i * v j

theorem inverseGap_diagonal {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : inverseGap x i i = 0 := by
  simp [inverseGap]

theorem inverseGap_off_diagonal {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    inverseGap x i j = (x i - x j)⁻¹ := by simp [inverseGap, hij]

theorem gap_ne_zero {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (i j : Fin n) (hij : i ≠ j) : x i - x j ≠ 0 :=
  sub_ne_zero.mpr (fun h => hij (hx h))

noncomputable def sourceY {n : ℕ} (x y u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal y + Matrix.of (fun i j => wedge u v i j * inverseGap x i j)

theorem sourceY_eq {n : ℕ} (x y u v : Fin n → ℝ) : sourceY x y u v = cmY x y u v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [sourceY, cmY, inverseGap]
  · simp [sourceY, cmY, inverseGap, hij, wedge, div_eq_mul_inv]

noncomputable def sourcePair {n : ℕ} (θ : Parameters n) : SymmetricGradient.Parameters n :=
  (complexify (Matrix.diagonal θ.1) + Complex.I • complexify (sourceY θ.1 θ.2.1 θ.2.2.1 θ.2.2.2),
    Matrix.of (fun i (_ : Fin 1) => (θ.2.2.1 i : ℂ) + Complex.I * (θ.2.2.2 i : ℂ)))

theorem sourcePair_eq {n : ℕ} (θ : Parameters n) :
    sourcePair θ = ((cmRealization θ.1 θ.2.1 θ.2.2.1 θ.2.2.2).A,
      (cmRealization θ.1 θ.2.1 θ.2.2.1 θ.2.2.2).B) := by
  rw [sourcePair, sourceY_eq]
  rfl

theorem sourceRealization_eq {n : ℕ} (θ : Parameters n) :
    SymmetricGradient.realization (sourcePair θ) = cmRealization θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 := by
  rw [sourcePair_eq]
  rfl

theorem sourcePair_symmetric {n : ℕ} (θ : Parameters n) : (sourcePair θ).1ᵀ = (sourcePair θ).1 := by
  rw [sourcePair_eq]
  exact congrArg KempfNess.Realization.A (cmRealization_transpose θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)

noncomputable def sourceVariation {n : ℕ} (θ δ : Parameters n) : SymmetricGradient.Parameters n :=
  (CMAdjoint.stateVariation (complexify (inverseGap θ.1)) (complexify (wedge θ.2.2.1 θ.2.2.2))
    (fun i => (θ.2.2.1 i : ℂ)) (fun i => (θ.2.2.2 i : ℂ))
    (fun i => (δ.1 i : ℂ)) (fun i => (δ.2.1 i : ℂ))
    (fun i => (δ.2.2.1 i : ℂ)) (fun i => (δ.2.2.2 i : ℂ)),
    Matrix.of (fun i (_ : Fin 1) => (δ.2.2.1 i : ℂ) + Complex.I * (δ.2.2.2 i : ℂ)))

theorem sourceVariation_eq {n : ℕ} (θ δ : Parameters n) :
    sourceVariation θ δ =
      ((variation θ.1 θ.2.2.1 θ.2.2.2 δ.1 δ.2.1 δ.2.2.1 δ.2.2.2).A,
        (variation θ.1 θ.2.2.1 θ.2.2.2 δ.1 δ.2.1 δ.2.2.1 δ.2.2.2).B) := by
  apply Prod.ext
  · ext i j
    by_cases hij : i = j
    · subst j
      simp [sourceVariation, CMAdjoint.stateVariation, variation, realSymmetricSystem,
        yVariation, inverseGap, complexify]
    · simp only [sourceVariation, CMAdjoint.stateVariation, variation, realSymmetricSystem,
        yVariation, inverseGap, complexify, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.diagonal_apply, if_neg hij, smul_eq_mul, wedge,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_zero, zero_add, div_eq_mul_inv,
        inv_pow]
      ring
  · rfl

noncomputable def pairProjectionLinear (n : ℕ) : Ambient n 1 1 →ₗ[ℝ] SymmetricGradient.Parameters n where
  toFun x := (x.1, x.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pairProjection (n : ℕ) : Ambient n 1 1 →L[ℝ] SymmetricGradient.Parameters n :=
  (pairProjectionLinear n).toContinuousLinearMap

theorem sourcePair_eq_composition (n : ℕ) :
    @sourcePair n = pairProjection n ∘ parameterMap n := by
  funext θ
  exact sourcePair_eq θ

theorem sourcePair_contDiffAt {n : ℕ} (θ : Parameters n) (hx : Function.Injective θ.1) :
    ContDiffAt ℝ ⊤ (@sourcePair n) θ := by
  rw [sourcePair_eq_composition]
  exact (pairProjection n).contDiff.contDiffAt.comp θ (parameterMap_contDiffAt θ hx)

theorem sourcePair_fderiv_apply {n : ℕ} (θ δ : Parameters n) (hx : Function.Injective θ.1) :
    fderiv ℝ (@sourcePair n) θ δ = sourceVariation θ δ := by
  have hd := (pairProjection n).hasFDerivAt.comp θ
    ((parameterMap_contDiffAt θ hx).differentiableAt (by simp)).hasFDerivAt
  rw [← sourcePair_eq_composition] at hd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, parameterMap_fderiv_apply θ δ hx,
    sourceVariation_eq]
  rfl

end KempfNess.CMGradient
