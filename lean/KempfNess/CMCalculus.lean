import KempfNess.CalogeroMoser
import KempfNess.SymmetricGradient
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The actual real Calogero–Moser parameter derivative

Source: `scripts/scale_cm.py:1-25`. These are exact-arithmetic identities.
The source parameter arrays and returned real gradient are connected in the
dependent implementation modules. Distinct coordinates are explicit wherever
differentiating an inverse gap requires them.
-/

namespace KempfNess.CMGradient

open Matrix Realization
open scoped Matrix.Norms.Elementwise

noncomputable def line {n : ℕ} (x dx : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => x i + t * dx i

theorem line_hasDerivAt (a da : ℝ) : HasDerivAt (fun t : ℝ => a + t * da) da 0 := by
  simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const da).const_add a

noncomputable def yVariation {n : ℕ} (x u v dx dy du dv : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = j then dy i else
    (dv i * u j + v i * du j - du i * v j - u i * dv j) / (x i - x j) -
    (v i * u j - u i * v j) * (dx i - dx j) / (x i - x j) ^ 2

theorem cmY_line_derivative {n : ℕ} (x y u v dx dy du dv : Fin n → ℝ)
    (hx : Function.Injective x) (i j : Fin n) :
    HasDerivAt (fun t => cmY (line x dx t) (line y dy t) (line u du t) (line v dv t) i j)
      (yVariation x u v dx dy du dv i j) 0 := by
  by_cases hij : i = j
  · subst j
    simpa only [cmY, yVariation, if_pos rfl, line] using line_hasDerivAt (y i) (dy i)
  · have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx h))
    have hn := ((line_hasDerivAt (v i) (dv i)).mul (line_hasDerivAt (u j) (du j))).sub
      ((line_hasDerivAt (u i) (du i)).mul (line_hasDerivAt (v j) (dv j)))
    have hd := (line_hasDerivAt (x i) (dx i)).sub (line_hasDerivAt (x j) (dx j))
    have hq := hn.div hd (by simpa using hgap)
    simp only [zero_mul, add_zero] at hq
    simp only [cmY, if_neg hij, line]
    apply hq.congr_deriv
    simp only [yVariation, if_neg hij]
    field_simp
    ring

noncomputable def variation {n : ℕ} (x u v dx dy du dv : Fin n → ℝ) :
    KempfNess.Realization n 1 1 :=
  realSymmetricSystem (Matrix.diagonal dx) (yVariation x u v dx dy du dv) (column du) (column dv)

theorem cmRealization_line_derivative {n : ℕ} (x y u v dx dy du dv : Fin n → ℝ)
    (hx : Function.Injective x) :
    HasDerivAt (fun t => (cmRealization (line x dx t) (line y dy t) (line u du t) (line v dv t)).coordinates)
      (variation x u v dx dy du dv).coordinates 0 := by
  have hY (i j : Fin n) := (cmY_line_derivative x y u v dx dy du dv hx i j).ofReal_comp
  have hA (i j : Fin n) :
      HasDerivAt (fun t => (cmRealization (line x dx t) (line y dy t) (line u du t) (line v dv t)).A i j)
        ((variation x u v dx dy du dv).A i j) 0 := by
    have hX : HasDerivAt (fun t => (complexify (Matrix.diagonal (line x dx t))) i j)
        (complexify (Matrix.diagonal dx) i j) 0 := by
      by_cases hij : i = j
      · subst j
        simpa [complexify, line] using (line_hasDerivAt (x i) (dx i)).ofReal_comp
      · simpa [complexify, Matrix.diagonal_apply, hij] using
          hasDerivAt_const (0 : ℝ) (0 : ℂ)
    exact hX.add ((hY i j).const_mul Complex.I)
  have hB (i : Fin n) (j : Fin 1) :
      HasDerivAt (fun t => (cmRealization (line x dx t) (line y dy t) (line u du t) (line v dv t)).B i j)
        ((variation x u v dx dy du dv).B i j) 0 :=
    ((line_hasDerivAt (u i) (du i)).ofReal_comp).add
      (((line_hasDerivAt (v i) (dv i)).ofReal_comp).const_mul Complex.I)
  have hC (i : Fin 1) (j : Fin n) :
      HasDerivAt (fun t => (cmRealization (line x dx t) (line y dy t) (line u du t) (line v dv t)).C i j)
        ((variation x u v dx dy du dv).C i j) 0 :=
    ((line_hasDerivAt (u j) (du j)).ofReal_comp).add
      (((line_hasDerivAt (v j) (dv j)).ofReal_comp).const_mul Complex.I)
  exact (hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hA i))).prodMk
    ((hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hB i))).prodMk
      (hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hC i))))

theorem cm_fit_line_derivative {n : ℕ} (x y u v dx dy du dv : Fin n → ℝ)
    (hx : Function.Injective x) (target : ℕ → Matrix (Fin 1) (Fin 1) ℂ) (K : ℕ) :
    HasDerivAt (fun t => markovFitLoss K target
      (cmRealization (line x dx t) (line y dy t) (line u du t) (line v dv t)).coordinates)
      (fderiv ℝ (markovFitLoss K target) (cmRealization x y u v).coordinates
        (variation x u v dx dy du dv).coordinates) 0 := by
  have hl (a da : Fin n → ℝ) : line a da 0 = a := by
    funext i
    change a i + 0 * da i = a i
    ring
  have h0 : (fun t =>
      (cmRealization (line x dx t) (line y dy t) (line u du t) (line v dv t)).coordinates) 0 =
      (cmRealization x y u v).coordinates := by simp only [hl]
  exact ((markovFitLoss_contDiff n 1 1 K target).differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (cmRealization_line_derivative x y u v dx dy du dv hx) h0.symm

abbrev Parameters (n : ℕ) :=
  (Fin n → ℝ) × ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))

noncomputable def parameterMap (n : ℕ) (θ : Parameters n) : Ambient n 1 1 :=
  (cmRealization θ.1 θ.2.1 θ.2.2.1 θ.2.2.2).coordinates

theorem parameterMap_contDiffAt {n : ℕ} (θ : Parameters n) (hx : Function.Injective θ.1) :
    ContDiffAt ℝ ⊤ (parameterMap n) θ := by
  have hX (i : Fin n) : ContDiff ℝ ⊤ (fun z : Parameters n => z.1 i) := by fun_prop
  have hY (i : Fin n) : ContDiff ℝ ⊤ (fun z : Parameters n => z.2.1 i) := by fun_prop
  have hU (i : Fin n) : ContDiff ℝ ⊤ (fun z : Parameters n => z.2.2.1 i) := by fun_prop
  have hV (i : Fin n) : ContDiff ℝ ⊤ (fun z : Parameters n => z.2.2.2 i) := by fun_prop
  have hCY (i j : Fin n) : ContDiffAt ℝ ⊤
      (fun z : Parameters n => cmY z.1 z.2.1 z.2.2.1 z.2.2.2 i j) θ := by
    by_cases hij : i = j
    · subst j
      simpa only [cmY, if_pos rfl] using (hY i).contDiffAt
    · have hgap : θ.1 i - θ.1 j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx h))
      simpa only [cmY, if_neg hij] using
        (((hV i).mul (hU j)).sub ((hU i).mul (hV j))).contDiffAt.div
          ((hX i).sub (hX j)).contDiffAt hgap
  have hCA (i j : Fin n) : ContDiffAt ℝ ⊤
      (fun z : Parameters n => (cmRealization z.1 z.2.1 z.2.2.1 z.2.2.2).A i j) θ := by
    have hdiag : ContDiffAt ℝ ⊤
        (fun z : Parameters n => (Matrix.diagonal z.1) i j) θ := by
      by_cases hij : i = j
      · subst j
        simpa using (hX i).contDiffAt
      · simpa only [Matrix.diagonal_apply, if_neg hij] using
          (contDiffAt_const (c := (0 : ℝ)) : ContDiffAt ℝ ⊤ (fun _ : Parameters n => (0 : ℝ)) θ)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp θ hdiag).add
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp θ (hCY i j)))
  have hCB (i : Fin n) (j : Fin 1) : ContDiffAt ℝ ⊤
      (fun z : Parameters n => (cmRealization z.1 z.2.1 z.2.2.1 z.2.2.2).B i j) θ :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp θ (hU i).contDiffAt).add
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp θ (hV i).contDiffAt))
  have hCC (i : Fin 1) (j : Fin n) : ContDiffAt ℝ ⊤
      (fun z : Parameters n => (cmRealization z.1 z.2.1 z.2.2.1 z.2.2.2).C i j) θ :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp θ (hU j).contDiffAt).add
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp θ (hV j).contDiffAt))
  exact (contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (hCA i))).prodMk
    ((contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (hCB i))).prodMk
      (contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (hCC i))))

theorem parameterMap_fderiv_apply {n : ℕ} (θ δ : Parameters n) (hx : Function.Injective θ.1) :
    fderiv ℝ (parameterMap n) θ δ =
      (variation θ.1 θ.2.2.1 θ.2.2.2 δ.1 δ.2.1 δ.2.2.1 δ.2.2.2).coordinates := by
  have hl : HasDerivAt (fun t : ℝ => θ + t • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add θ
  have hd := ((parameterMap_contDiffAt θ hx).differentiableAt (by simp)).hasFDerivAt
  have hc := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact hc.unique (cmRealization_line_derivative θ.1 θ.2.1 θ.2.2.1 θ.2.2.2
    δ.1 δ.2.1 δ.2.2.1 δ.2.2.2 hx)

end KempfNess.CMGradient
