import KempfNess.Helmke
import KempfNess.HorizontalSmoothness
import KempfNess.FrobeniusMetric
import KempfNess.MomentRegularity
import KempfNess.BalanceExistence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! The actual inverse-Gram field has exact energy, moment and Markov trajectory laws. -/

namespace KempfNess.HelmkeFlow

open Matrix Realization Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable def field {n m p : ℕ} (x : Ambient n m p) : Ambient n m p :=
  horizontalCoordinates x x-x

theorem field_eq {n m p : ℕ} (v : Realization n m p) (hv : v.Controllable) :
    field v.coordinates = (v.helmkeField hv).coordinates := by
  apply (vectorCoordinatesEquiv n m p).injective
  rw [field,map_sub]
  change (ofVector (horizontalProjectorMatrix v.coordinates *ᵥ v.vector)).vector-v.vector =
    (v.helmkeField hv).vector
  rw [vector_ofVector,horizontalProjectorMatrix_mulVec v v hv,
    horizontalProjection,vector_ofVector]
  have ht := orbitTangent_smul v ((v.orbitOperatorEquiv hv).symm v.moment) (-1)
  simp only [neg_one_smul] at ht
  simp only [helmkeField,helmkeGenerator,map_neg,ht,vector_smul,neg_one_smul,
    verticalProjection,orbitAdjoint_self]
  abel

theorem field_contDiffAt {n m p : ℕ} (v : Realization n m p) (hv : v.Controllable) :
    ContDiffAt ℝ ⊤ (@field n m p) v.coordinates := by
  unfold field
  have hd : ContDiffAt ℝ ⊤ (fun x : Ambient n m p => (x,x)) v.coordinates :=
    contDiffAt_id.prodMk contDiffAt_id
  have hh : ContDiffAt ℝ ⊤ (fun x : Ambient n m p => horizontalCoordinates x x)
      v.coordinates := (horizontalCoordinates_contDiffAt v hv v.coordinates).comp
        (f := fun x : Ambient n m p => (x,x)) v.coordinates hd
  exact hh.sub contDiffAt_id

theorem field_moment_fderiv {n m p : ℕ} (v : Realization n m p) (hv : v.Controllable) :
    fderiv ℝ momentCoordinates v.coordinates (field v.coordinates) = (-2 : ℂ) • v.moment := by
  rw [field_eq v hv,moment_fderiv_apply]
  exact helmke_momentVariation v (v.helmkeGenerator hv) (helmkeGenerator_equation v hv)

theorem orbit_energy_pairing {n m p : ℕ} (v : Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : v.orbitOperator X = -v.moment) :
    ((v.orbitTangent X).frobenius v).re = -(v.orbitTangent X).energy := by
  have h : (v.orbitTangent X).energy = -((v.orbitTangent X).frobenius v).re := by
    change ((v.orbitTangent X).frobenius (v.orbitTangent X)).re = _
    rw [orbitAdjoint_pairing]
    change (KempfNess.frobenius X (v.orbitOperator X)).re = _
    rw [hX,KempfNess.frobenius_neg_right,Complex.neg_re,
      orbitAdjoint_pairing,orbitAdjoint_self]
  linarith

def IsSolutionOn {n m p : ℕ} (v : ℝ → Realization n m p) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (v t).Controllable ∧
    HasDerivAt (fun s => (v s).coordinates) (field (v t).coordinates) t

theorem solution_native_derivative {n m p : ℕ} {v : ℝ → Realization n m p} {I : Set ℝ}
    (h : IsSolutionOn v I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => (v s).coordinates) ((v t).helmkeField (h t ht).1).coordinates t := by
  simpa only [field_eq (v t) (h t ht).1] using (h t ht).2

theorem solution_moment_derivative {n m p : ℕ} {v : ℝ → Realization n m p} {I : Set ℝ}
    (h : IsSolutionOn v I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => (v s).moment) ((-2 : ℂ) • (v t).moment) t := by
  have hd := ((momentCoordinates_contDiff n m p).differentiable (by simp)
    (v t).coordinates).hasFDerivAt.comp_hasDerivAt t (h t ht).2
  rw [field_moment_fderiv (v t) (h t ht).1] at hd
  exact hd

theorem solution_energy_derivative {n m p : ℕ} {v : ℝ → Realization n m p} {I : Set ℝ}
    (h : IsSolutionOn v I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => (v s).energy) (-2*((v t).helmkeField (h t ht).1).energy) t := by
  have hd := solution_native_derivative h ht
  have he := energy_hasDerivAt v ((v t).helmkeField (h t ht).1) t
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.fst i) j)
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.snd.fst i) j)
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.snd.snd i) j)
  rw [helmkeField,orbit_energy_pairing (v t) _ (helmkeGenerator_equation (v t) (h t ht).1)] at he
  simpa only [helmkeField,neg_mul,mul_neg] using he

theorem solution_markov_eq {n m p : ℕ} {v : ℝ → Realization n m p} {I : Set ℝ}
    (h : IsSolutionOn v I) (hI : Convex ℝ I) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I)
    (k : ℕ) : (v a).markov k = (v b).markov k := by
  classical
  let X : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
    if hc : (v t).Controllable then (v t).helmkeGenerator hc else 0
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s => (v s).coordinates)
      ((v t).orbitTangent (X t)).coordinates t := by
    simpa only [X,dif_pos (h t ht).1,helmkeField] using solution_native_derivative h ht
  exact gauge_markov_constant v X I hI
    (fun t ht i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t ht).fst i) j)
    (fun t ht i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t ht).snd.fst i) j)
    (fun t ht i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t ht).snd.snd i) j)
    k a b ha hb

theorem solution_moment_exp {n m p : ℕ} {v : ℝ → Realization n m p} {I : Set ℝ}
    (h : IsSolutionOn v I) (hI : Convex ℝ I) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
    (v b).moment = Real.exp (-2*(b-a)) • (v a).moment := by
  have hd : ∀ t ∈ I, HasDerivWithinAt
      (fun s => Real.exp (2*s) • (v s).moment) 0 I t := by
    intro t ht
    have he := ((hasDerivAt_id t).const_mul 2).exp.smul (solution_moment_derivative h ht)
    have hz : (Real.exp (2*t)*2) • (v t).moment+
        Real.exp (2*t) • ((-2 : ℂ) • (v t).moment) = 0 := by
      ext i j
      simp only [Matrix.add_apply,Matrix.zero_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
      push_cast
      ring
    simp only [id_eq,mul_one] at he
    rw [show Real.exp (2*t) • ((-2 : ℂ) • (v t).moment)+
      (Real.exp (2*t)*2) • (v t).moment = 0 by rw [add_comm]; exact hz] at he
    exact he.hasDerivWithinAt
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => (show ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ (0 : ℝ) by simp)) hI ha hb
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using he))
  have hscaled := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => Real.exp (-2*b) • M) heq
  have hab : Real.exp (-2*b)*Real.exp (2*a) = Real.exp (-2*(b-a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [smul_smul,hab,← Real.exp_add,show -2*b+2*b = 0 by ring,Real.exp_zero,one_smul]
    using hscaled

end KempfNess.HelmkeFlow
