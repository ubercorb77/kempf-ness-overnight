import KempfNess.MasterGram
import KempfNess.MatrixInverse

/-!
Native real derivatives and stationarity of the Hermitian quadratic forms governing the residue scalings.
-/

namespace KempfNess.Master
open Matrix Realization Shear
open scoped Matrix.Norms.Elementwise ComplexOrder

noncomputable def modalPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → ℂ) : ℂ := ∑ i, ∑ j, star (x i) * M i j * y j

noncomputable def modalQuadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin n → ℂ) : ℝ := (modalPair M t t).re

theorem modalPair_star {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (x y : Fin n → ℂ) :
    star (modalPair M x y) = modalPair M y x := by
  simp only [modalPair, star_sum, StarMul.star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hM.apply i j]
  ring

theorem modalPair_re_comm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (x y : Fin n → ℂ) :
    (modalPair M x y).re = (modalPair M y x).re := by
  simpa only [Complex.star_def, Complex.conj_re] using
    congrArg Complex.re (modalPair_star M hM x y)

theorem modalQuadratic_hasDerivAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (z : ℝ → Fin n → ℂ) (d : Fin n → ℂ) (s : ℝ)
    (hz : ∀ i, HasDerivAt (fun r => z r i) (d i) s) :
    HasDerivAt (fun r => modalQuadratic M (z r))
      (2 * (modalPair M d (z s)).re) s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      ((hz i).star.mul_const (M i j)).mul (hz j)))
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  have hr' : HasDerivAt (fun r => modalQuadratic M (z r))
      ((modalPair M d (z s)).re + (modalPair M (z s) d).re) s := by
    simpa only [modalQuadratic, modalPair, Complex.reCLM_apply, Function.comp_apply,
      Finset.sum_add_distrib, Complex.add_re, Pi.mul_apply] using hr
  simpa only [modalPair_re_comm M hM (z s) d, two_mul] using hr'

theorem modalQuadratic_contDiff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ⊤ (modalQuadratic M) := by
  have hs : ContDiff ℝ ⊤ (star : ℂ → ℂ) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
  have hq : ContDiff ℝ ⊤ (fun z : Fin n → ℂ => ∑ i, ∑ j, star (z i) * M i j * z j) := by
    fun_prop
  exact Complex.reCLM.contDiff.comp hq

noncomputable def torusQuadratic {n : ℕ} (Mb Mc : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin n → ℂ) : ℝ := modalQuadratic Mb (fun i => (t i)⁻¹) + modalQuadratic Mc t

noncomputable def torusCovector {n : ℕ} (Mb Mc : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin n → ℂ) (i : Fin n) : ℂ :=
  (∑ j, Mc i j * t j) - (star (t i))⁻¹ ^ 2 * (∑ j, Mb i j * (t j)⁻¹)

theorem torus_pairing_identity {n : ℕ} (Mb Mc : Matrix (Fin n) (Fin n) ℂ)
    (t d : Fin n → ℂ) :
    modalPair Mb (fun i => -d i / t i ^ 2) (fun i => (t i)⁻¹) +
      modalPair Mc d t = ∑ i, star (d i) * torusCovector Mb Mc t i := by
  unfold modalPair torusCovector
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_sub, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, StarMul.star_mul, star_neg, star_inv₀, star_pow, inv_pow]
  ring

theorem torusQuadratic_hasDerivAt {n : ℕ} (Mb Mc : Matrix (Fin n) (Fin n) ℂ)
    (hb : Mb.IsHermitian) (hc : Mc.IsHermitian)
    (z : ℝ → Fin n → ℂ) (d : Fin n → ℂ) (s : ℝ)
    (hz : ∀ i, HasDerivAt (fun r => z r i) (d i) s) (hn : ∀ i, z s i ≠ 0) :
    HasDerivAt (fun r => torusQuadratic Mb Mc (z r))
      (2 * (∑ i, star (d i) * torusCovector Mb Mc (z s) i).re) s := by
  have hi : ∀ i, HasDerivAt (fun r => (z r i)⁻¹) (-d i / z s i ^ 2) s := by
    intro i
    simpa only [zero_mul, zero_sub, one_mul, one_div] using
      (hasDerivAt_const s (1 : ℂ)).fun_div (hz i) (hn i)
  have h := (modalQuadratic_hasDerivAt Mb hb _ _ s hi).add
    (modalQuadratic_hasDerivAt Mc hc z d s hz)
  convert h using 1
  rw [← mul_add, ← Complex.add_re, torus_pairing_identity]

theorem torusQuadratic_contDiffAt {n : ℕ} (Mb Mc : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    ContDiffAt ℝ ⊤ (torusQuadratic Mb Mc) t := by
  have hi : ContDiffAt ℝ ⊤ (fun z : Fin n → ℂ => fun i => (z i)⁻¹) t := by
    apply contDiffAt_pi.mpr
    intro i
    exact (show ContDiffAt ℝ ⊤ (fun z : Fin n → ℂ => z i) t by fun_prop).inv (ht i)
  exact ((modalQuadratic_contDiff Mb).contDiffAt.comp t hi).add
    (modalQuadratic_contDiff Mc).contDiffAt

theorem torusQuadratic_fderiv_apply {n : ℕ} (Mb Mc : Matrix (Fin n) (Fin n) ℂ)
    (hb : Mb.IsHermitian) (hc : Mc.IsHermitian)
    (t d : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    fderiv ℝ (torusQuadratic Mb Mc) t d =
      2 * (∑ i, star (d i) * torusCovector Mb Mc t i).re := by
  have hl : HasDerivAt (fun s : ℝ => t + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add t
  have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have hd : ∀ i, HasDerivAt (fun s : ℝ => (t + s • d) i) (d i) 0 := by
    intro i
    simpa [Pi.add_apply, Pi.smul_apply, Complex.real_smul] using
      (hcast.mul_const (d i)).const_add (t i)
  have hf := ((torusQuadratic_contDiffAt Mb Mc t ht).differentiableAt (by simp)).hasFDerivAt
  have hp := hf.comp_hasDerivAt_of_eq 0 hl (by simp)
  have he := torusQuadratic_hasDerivAt Mb Mc hb hc _ d 0 hd
    (by simpa only [zero_smul, add_zero] using ht)
  simpa only [zero_smul, add_zero] using hp.unique he

theorem torusQuadratic_stationary_iff {n : ℕ} (Mb Mc : Matrix (Fin n) (Fin n) ℂ)
    (hb : Mb.IsHermitian) (hc : Mc.IsHermitian)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    fderiv ℝ (torusQuadratic Mb Mc) t = 0 ↔ torusCovector Mb Mc t = 0 := by
  constructor
  · intro h
    have he := torusQuadratic_fderiv_apply Mb Mc hb hc t (torusCovector Mb Mc t) ht
    rw [h] at he
    have hs : (∑ i, Complex.normSq (torusCovector Mb Mc t i)) = 0 := by
      simp only [ContinuousLinearMap.zero_apply, ← Complex.normSq_eq_conj_mul_self,
        Complex.re_sum, Complex.ofReal_re, Complex.star_def] at he
      linarith
    funext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp hs
        i (Finset.mem_univ i))
  · intro h
    ext d
    rw [torusQuadratic_fderiv_apply Mb Mc hb hc t d ht, h]
    simp


end KempfNess.Master
