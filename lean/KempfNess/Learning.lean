import KempfNess.GaugeCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moment conservation for gauge-invariant gradient learning

Gauge invariance concerns the actual action, and the gradient is defined by
the actual real Fréchet derivative and the source Frobenius pairing. The
orthogonality and moment-conservation conclusions are then proved.
-/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

def GaugeInvariant {n m p : ℕ} (L : Ambient n m p → ℝ) : Prop :=
  ∀ (v : KempfNess.Realization n m p) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ),
    L (gauge g v).coordinates = L v.coordinates

def IsFrobeniusGradient {n m p : ℕ} (L : Ambient n m p → ℝ)
    (v G : KempfNess.Realization n m p) : Prop :=
  DifferentiableAt ℝ L v.coordinates ∧
    ∀ w : KempfNess.Realization n m p,
      fderiv ℝ L v.coordinates w.coordinates = (G.frobenius w).re

theorem invariant_gradient_orthogonal {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : KempfNess.Realization n m p)
    (hG : IsFrobeniusGradient L v G) (X : Matrix (Fin n) (Fin n) ℂ) :
    (G.frobenius (v.orbitTangent X)).re = 0 := by
  have hc := gauge_coordinates_hasDerivAt v (gaugeLine X) (gaugeLine_zero X) X
    (gaugeLine_hasDerivAt_entry X)
  have hd := hG.1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc
    (by simp only [gaugeLine_zero, gauge_one])
  have hconst : (fun t => L (gauge (gaugeLine X t) v).coordinates) =
      (fun _ : ℝ => L v.coordinates) := funext (fun _ => hL v _)
  have hz : HasDerivAt (fun t => L (gauge (gaugeLine X t) v).coordinates) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 _
  rw [← hG.2]
  exact hd.unique hz

theorem invariant_gradient_orbitAdjoint_zero {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : KempfNess.Realization n m p)
    (hG : IsFrobeniusGradient L v G) : v.orbitAdjoint G = 0 := by
  have hz := invariant_gradient_orthogonal L hL v G hG (v.orbitAdjoint G)
  have hc := congrArg Complex.re (frobenius_star_comm G (v.orbitTangent (v.orbitAdjoint G)))
  simp only [Complex.star_def, Complex.conj_re, orbitAdjoint_pairing] at hc
  apply (KempfNess.frobenius_self_re_eq_zero_iff (v.orbitAdjoint G)).mp
  exact hc.symm.trans hz

theorem orbitAdjoint_smul {n m p : ℕ} (v w : KempfNess.Realization n m p) (a : ℂ) :
    v.orbitAdjoint (w.smul a) = a • v.orbitAdjoint w := by
  simp only [orbitAdjoint, smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]

theorem invariant_gradient_momentVariation_zero {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : KempfNess.Realization n m p)
    (hG : IsFrobeniusGradient L v G) : v.momentVariation (G.smul (-1)) = 0 := by
  simp only [momentVariation, orbitAdjoint_smul,
    invariant_gradient_orbitAdjoint_zero L hL v G hG, smul_zero,
    Matrix.conjTranspose_zero, add_zero]

theorem learning_moment_hasDerivAt_zero {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v : ℝ → KempfNess.Realization n m p)
    (G : KempfNess.Realization n m p) (t : ℝ) (hG : IsFrobeniusGradient L (v t) G)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) ((G.smul (-1)).A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) ((G.smul (-1)).B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) ((G.smul (-1)).C i j) t)
    (i j : Fin n) : HasDerivAt (fun s => (v s).moment i j) 0 t := by
  simpa only [invariant_gradient_momentVariation_zero L hL (v t) G hG, Matrix.zero_apply] using
    moment_hasDerivAt_entry v (G.smul (-1)) t hA hB hC i j

theorem learning_moment_constant {n m p : ℕ} (L : Ambient n m p → ℝ)
    (hL : GaugeInvariant L) (v G : ℝ → KempfNess.Realization n m p)
    (I : Set ℝ) (hI : Convex ℝ I)
    (hG : ∀ t ∈ I, IsFrobeniusGradient L (v t) (G t))
    (hA : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).A i j) (((G t).smul (-1)).A i j) t)
    (hB : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).B i j) (((G t).smul (-1)).B i j) t)
    (hC : ∀ t ∈ I, ∀ i j, HasDerivAt (fun s => (v s).C i j) (((G t).smul (-1)).C i j) t)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) : (v a).moment = (v b).moment := by
  ext i j
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun s => (v s).moment i j) 0 I t :=
    fun t ht => (learning_moment_hasDerivAt_zero L hL v (G t) t (hG t ht)
      (hA t ht) (hB t ht) (hC t ht) i j).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => (show ‖(0 : ℂ)‖ ≤ (0 : ℝ) by simp)) hI ha hb
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))).symm

end KempfNess.Realization
