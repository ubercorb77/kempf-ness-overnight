import KempfNess.CirculantSource
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix
import Mathlib.Data.Real.StarOrdered
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-! The printed Laplacian is the actual Hessian of a finite ground-and-pair spring energy; no native quotient-metric identification is assumed. -/

namespace KempfNess.Elastic

open Matrix Finset
open scoped Topology Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def shear (w : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => ∑ j, w i j)-w

noncomputable def foundation (w : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • (1+shear w)

theorem foundation_split (w : Matrix ι ι ℝ) :
    foundation w = (2 : ℝ) • (1 : Matrix ι ι ℝ)+(2 : ℝ) • shear w :=
  smul_add _ _ _

theorem shear_mulVec (w : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (shear w *ᵥ x) i = ∑ j, w i j*(x i-x j) := by
  rw [shear,sub_mulVec,Pi.sub_apply,mulVec_diagonal]
  change (∑ j, w i j)*x i-(∑ j, w i j*x j) = _
  rw [sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem foundation_mulVec (w : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (foundation w *ᵥ x) i = 2*x i+2*∑ j, w i j*(x i-x j) := by
  rw [foundation,smul_mulVec_assoc,add_mulVec,one_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,shear_mulVec]
  ring

theorem shear_pairing (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i)
    (x y : ι → ℝ) :
    x ⬝ᵥ (shear w *ᵥ y) = (1/2 : ℝ)*∑ i, ∑ j, w i j*(x i-x j)*(y i-y j) := by
  have hswap : (∑ i, ∑ j, w i j*x j*(y i-y j)) =
      -(∑ i, ∑ j, w i j*x i*(y i-y j)) := by
    rw [sum_comm,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [hw j i]
    ring
  have he : (∑ i, ∑ j, w i j*(x i-x j)*(y i-y j)) =
      2*∑ i, ∑ j, w i j*x i*(y i-y j) := by
    calc
      _ = (∑ i, ∑ j, w i j*x i*(y i-y j))-
          (∑ i, ∑ j, w i j*x j*(y i-y j)) := by
        rw [←sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [←sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hswap]; ring
  have hb : x ⬝ᵥ (shear w *ᵥ y) = ∑ i, ∑ j, w i j*x i*(y i-y j) := by
    simp only [dotProduct,shear_mulVec,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hb,he]
  ring

theorem shear_quadratic (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i) (x : ι → ℝ) :
    x ⬝ᵥ (shear w *ᵥ x) = (1/2 : ℝ)*∑ i, ∑ j, w i j*(x i-x j)^2 := by
  rw [shear_pairing w hw]
  congr 2
  ext i
  congr 1
  ext j
  ring

noncomputable def springEnergy (w : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, (x i)^2)+(1/2 : ℝ)*∑ i, ∑ j, w i j*(x i-x j)^2

theorem foundation_quadratic (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i) (x : ι → ℝ) :
    x ⬝ᵥ (foundation w *ᵥ x) = 2*springEnergy w x := by
  rw [foundation,smul_mulVec_assoc,add_mulVec,one_mulVec,dotProduct_smul,
    dotProduct_add,shear_quadratic w hw]
  simp only [smul_eq_mul,springEnergy,dotProduct,pow_two]

theorem foundation_coercive (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i)
    (hn : ∀ i j, 0 ≤ w i j) (x : ι → ℝ) :
    2*(x ⬝ᵥ x) ≤ x ⬝ᵥ (foundation w *ᵥ x) := by
  rw [foundation_quadratic w hw]
  have hs : 0 ≤ ∑ i, ∑ j, w i j*(x i-x j)^2 :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => mul_nonneg (hn i j) (sq_nonneg _)))
  simp only [springEnergy,dotProduct,←pow_two]
  nlinarith

theorem shear_symmetric (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i) :
    (shear w).IsHermitian := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [shear,conjTranspose_apply]
  · simp [shear,conjTranspose_apply,hij,Ne.symm hij,hw j i]

theorem foundation_positive (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i)
    (hn : ∀ i j, 0 ≤ w i j) : (foundation w).PosDef := by
  refine ⟨?_,?_⟩
  · change ((2 : ℝ) • (1+shear w))ᴴ = _
    rw [conjTranspose_smul,(isHermitian_one.add (shear_symmetric w hw))]
    simp only [star_trivial]
    rfl
  · intro x hx
    have hp : 0 < x ⬝ᵥ x := by simpa using (dotProduct_star_self_pos_iff.mpr hx)
    have hb := foundation_coercive w hw hn x
    simpa only [star_trivial] using (lt_of_lt_of_le (by linarith : 0 < 2*(x ⬝ᵥ x)) hb)

theorem shear_constant (w : Matrix ι ι ℝ) (c : ℝ) :
    shear w *ᵥ (fun _ => c) = 0 := by
  ext i
  simp [shear_mulVec]

noncomputable def poleWeights (poles : ι → ℂ) (sizes : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => if i=j then 0 else Real.sqrt (sizes i*sizes j)/‖poles i-poles j‖^2

omit [Fintype ι] in
theorem poleWeights_diagonal (poles : ι → ℂ) (sizes : ι → ℝ) (i : ι) :
    poleWeights poles sizes i i = 0 := by simp [poleWeights]

omit [Fintype ι] in
theorem poleWeights_nonneg (poles : ι → ℂ) (sizes : ι → ℝ) (i j : ι) :
    0 ≤ poleWeights poles sizes i j := by
  unfold poleWeights
  split_ifs <;> positivity

omit [Fintype ι] in
theorem poleWeights_symmetric (poles : ι → ℂ) (sizes : ι → ℝ) (i j : ι) :
    poleWeights poles sizes i j = poleWeights poles sizes j i := by
  by_cases hij : i=j
  · subst j
    rfl
  · simp only [poleWeights,if_neg hij,if_neg (Ne.symm hij),mul_comm (sizes i),norm_sub_rev]

omit [Fintype ι] in
theorem poleWeights_positive (poles : ι → ℂ) (sizes : ι → ℝ)
    (hp : Function.Injective poles) (hs : ∀ i, 0 < sizes i) {i j : ι} (hij : i ≠ j) :
    0 < poleWeights poles sizes i j := by
  rw [poleWeights,if_neg hij]
  exact div_pos (Real.sqrt_pos.2 (mul_pos (hs i) (hs j)))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hp h)))))

theorem source_foundation_positive (poles : ι → ℂ) (sizes : ι → ℝ) :
    (foundation (poleWeights poles sizes)).PosDef :=
  foundation_positive _ (poleWeights_symmetric poles sizes) (poleWeights_nonneg poles sizes)

theorem foundation_pairing_swap (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i)
    (x y : ι → ℝ) : x ⬝ᵥ (foundation w *ᵥ y) = y ⬝ᵥ (foundation w *ᵥ x) := by
  have h : x ⬝ᵥ (shear w *ᵥ y) = y ⬝ᵥ (shear w *ᵥ x) := by
    rw [shear_pairing w hw,shear_pairing w hw]
    congr 2
    ext i
    congr 1
    ext j
    ring
  simp only [foundation,smul_mulVec_assoc,add_mulVec,one_mulVec,dotProduct_smul,
    dotProduct_add,smul_eq_mul]
  rw [h,dotProduct_comm x y]

theorem springEnergy_half_pairing (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i)
    (x : ι → ℝ) : springEnergy w x = (1/2 : ℝ)*(x ⬝ᵥ (foundation w *ᵥ x)) := by
  rw [foundation_quadratic w hw]
  ring

noncomputable def force (w : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (Matrix.toLin' (foundation w)).toContinuousLinearMap

theorem force_apply (w : Matrix ι ι ℝ) (x : ι → ℝ) :
    force w x = foundation w *ᵥ x := rfl

noncomputable def load (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

omit [DecidableEq ι] in
theorem load_apply (x y : ι → ℝ) : load x y = x ⬝ᵥ y := by
  simp [load,dotProduct]

theorem springEnergy_hasFDerivAt (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i)
    (x : ι → ℝ) : HasFDerivAt (springEnergy w) (load (force w x)) x := by
  have hd : HasFDerivAt (fun z => z ⬝ᵥ force w z)
      (∑ i, (x i • (ContinuousLinearMap.proj i).comp (force w)+
        (force w x) i • ContinuousLinearMap.proj i)) x := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.fun_mul
      ((ContinuousLinearMap.proj i).comp (force w)).hasFDerivAt
  have he : springEnergy w = fun z => (1/2 : ℝ)*(z ⬝ᵥ force w z) := by
    ext z
    exact springEnergy_half_pairing w hw z
  rw [he]
  convert hd.const_mul (1/2 : ℝ) using 1
  ext y
  simp only [load_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    smul_eq_mul,sum_add_distrib]
  change (force w x) ⬝ᵥ y = (1/2 : ℝ)*(x ⬝ᵥ (force w y)+(force w x) ⬝ᵥ y)
  rw [force_apply,force_apply,foundation_pairing_swap w hw,dotProduct_comm y]
  ring

theorem springEnergy_fderiv_apply (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i)
    (x y : ι → ℝ) : fderiv ℝ (springEnergy w) x y = y ⬝ᵥ (foundation w *ᵥ x) := by
  rw [(springEnergy_hasFDerivAt w hw x).fderiv,load_apply,force_apply,dotProduct_comm]

theorem force_hasFDerivAt (w : Matrix ι ι ℝ) (x : ι → ℝ) :
    HasFDerivAt (force w) (force w) x := (force w).hasFDerivAt

theorem springEnergy_hessian_apply (w : Matrix ι ι ℝ) (hw : ∀ i j, w i j = w j i)
    (x y z : ι → ℝ) :
    fderiv ℝ (fun u => fderiv ℝ (springEnergy w) u y) x z =
      y ⬝ᵥ (foundation w *ᵥ z) := by
  have he : (fun u => fderiv ℝ (springEnergy w) u y) = (load y).comp (force w) := by
    ext u
    simp [springEnergy_fderiv_apply w hw,load_apply,force_apply]
  rw [he,((load y).comp (force w)).fderiv]
  simp [load_apply,force_apply]

theorem foundation_constant (w : Matrix ι ι ℝ) (c : ℝ) :
    foundation w *ᵥ (fun _ => c) = fun _ => 2*c := by
  ext i
  simp [foundation_mulVec]

theorem sourcePhi_eq_real_weights {n : ℕ} [NeZero n]
    (poles : ZMod n → ℂ) (sizes : ZMod n → ℝ) :
    Circulant.sourcePhi poles sizes = (poleWeights poles sizes).map Complex.ofReal := by
  ext i j
  by_cases hij : i=j <;> simp [Circulant.sourcePhi,poleWeights,hij]

theorem sourceLhat_eq_real_foundation {n : ℕ} [NeZero n]
    (poles : ZMod n → ℂ) (sizes : ZMod n → ℝ) :
    Circulant.sourceLhat poles sizes = (foundation (poleWeights poles sizes)).map Complex.ofReal := by
  ext i j
  rw [Circulant.sourceLhat,sourcePhi_eq_real_weights]
  by_cases hij : i=j <;>
    simp [foundation,shear,hij,Complex.ofReal_sum,
      Complex.ofReal_add,Complex.ofReal_mul,sub_eq_add_neg,add_assoc]
  ring

end KempfNess.Elastic
