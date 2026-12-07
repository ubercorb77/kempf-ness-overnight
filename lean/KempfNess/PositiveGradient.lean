import KempfNess.PositiveRiemannianMetric
import KempfNess.MetricDual
import KempfNess.DualBalance

/-!
# Duality of actual positive-gauge Riemannian gradient trajectories

Theorem 8.9: native metric gradients and a two-way correspondence on every stated time set. This does not assert global existence, convergence or geodesicity.
-/

namespace KempfNess.PositiveCone

open Matrix Master Realization
open scoped ComplexOrder Topology Manifold Matrix.Norms.Elementwise

attribute [local instance] hermitianNormedAddCommGroup hermitianNormedSpace
  hermitianOperatorNorm hermitianDualNorm hermitianBilinearNorm

theorem inversionVelocity_twice {n : ℕ} (P : PositiveGram n) (X : HermitianMatrix n) :
    inversionVelocity (inverse P) (inversionVelocity P X) = X := by
  rw [inversionVelocity_eq, inversionVelocity_eq, inverse_inverse]
  simp only [map_neg, neg_neg]
  exact hermitianSandwich_inverse P X

noncomputable def gradient {n : ℕ} (f : PositiveGram n → ℝ) (P : PositiveGram n) :
    TangentSpace (𝓘(ℝ, HermitianMatrix n)) P :=
  metricDualVector (E := HermitianMatrix n) (affineMetricForm P) (affineMetricForm_pos P)
    (mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ)) f P)

theorem gradient_spec {n : ℕ} (f : PositiveGram n → ℝ) (P : PositiveGram n)
    (X : TangentSpace (𝓘(ℝ, HermitianMatrix n)) P) :
    (affineRiemannianMetric n).inner P (gradient f P) X =
      mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ)) f P X :=
  metricDualVector_spec (E := HermitianMatrix n) (affineMetricForm P) (affineMetricForm_pos P) _ X

theorem gradient_inverse {n : ℕ} (f g : PositiveGram n → ℝ) (P : PositiveGram n)
    (hg : MDifferentiableAt (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ)) g (inverse P))
    (he : g ∘ inverse = f) :
    mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P
      (gradient f P) = gradient g (inverse P) := by
  apply metricDualVector_unique (E := HermitianMatrix n)
    (affineMetricForm (inverse P)) (affineMetricForm_pos (inverse P))
  intro Y
  let X := inversionVelocity (inverse P) Y
  have hY : mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P X = Y := by
    rw [inverse_mfderiv_apply]
    simpa only [inverse_inverse] using inversionVelocity_twice (inverse P) Y
  have hd := mfderiv_comp P hg ((inverse_contMDiff n).mdifferentiableAt (by simp))
  rw [he] at hd
  calc
    affineMetricForm (inverse P)
        (mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P (gradient f P)) Y =
      affineMetricForm (inverse P)
        (mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P (gradient f P))
        (mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P X) := by rw [hY]
    _ = affineMetricForm P (gradient f P) X := affineRiemannianMetric_inverse P _ _
    _ = mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ)) f P X := gradient_spec f P X
    _ = mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ)) g (inverse P) Y := by
      rw [hd]
      change mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ)) g (inverse P)
        (mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P X) = _
      rw [hY]

def IsGradientTrajectoryOn {n : ℕ} (f : PositiveGram n → ℝ)
    (γ : ℝ → PositiveGram n) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, HermitianMatrix n)) γ t ∧
    mfderiv (𝓘(ℝ)) (𝓘(ℝ, HermitianMatrix n)) γ t (1 : ℝ) = -gradient f (γ t)

theorem gradientTrajectory_inverse {n : ℕ} (f g : PositiveGram n → ℝ)
    (γ : ℝ → PositiveGram n) (s : Set ℝ)
    (hg : ∀ t ∈ s, MDifferentiableAt (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ)) g (inverse (γ t)))
    (he : g ∘ inverse = f) (hγ : IsGradientTrajectoryOn f γ s) :
    IsGradientTrajectoryOn g (inverse ∘ γ) s := by
  intro t ht
  have hi := (inverse_contMDiff n).mdifferentiableAt (x := γ t) (by simp)
  refine ⟨hi.comp t (hγ t ht).1, ?_⟩
  rw [mfderiv_comp t hi (hγ t ht).1]
  change mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse (γ t)
      (mfderiv (𝓘(ℝ)) (𝓘(ℝ, HermitianMatrix n)) γ t (1 : ℝ)) =
    -gradient g (inverse (γ t))
  rw [(hγ t ht).2,
    map_neg, gradient_inverse f g (γ t) (hg t ht) he]

theorem inverse_one (n : ℕ) : inverse (positiveGramOne n) = positiveGramOne n := by
  apply Subtype.ext
  apply Subtype.ext
  rw [inverse_coe]
  exact inv_one

noncomputable def positiveUnit {n : ℕ} (P : PositiveGram n) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ := P.property.isUnit.unit

theorem positiveUnit_coe {n : ℕ} (P : PositiveGram n) :
    (positiveUnit P : Matrix (Fin n) (Fin n) ℂ) = P.val.val := P.property.isUnit.unit_spec

theorem positiveUnit_inverse {n : ℕ} (P : PositiveGram n) :
    positiveUnit (inverse P) = (positiveUnit P)⁻¹ := by
  apply Units.ext
  rw [positiveUnit_coe, inverse_coe, Matrix.coe_units_inv, positiveUnit_coe]

noncomputable def gaugeEnergy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (P : PositiveGram n) : ℝ := (gauge (positiveUnit P) v).energy

theorem gaugeEnergy_inverse {n m p : ℕ} (v : KempfNess.Realization n m p)
    (P : PositiveGram n) : gaugeEnergy v.dual (inverse P) = gaugeEnergy v P := by
  rw [gaugeEnergy, positiveUnit_inverse, gaugeEnergy]
  apply dual_positive_energy
  rw [positiveUnit_coe]
  exact P.property

noncomputable def gaugeFormula {n m p : ℕ} (v : KempfNess.Realization n m p)
    (z : HermitianMatrix n × HermitianMatrix n) : Ambient n m p :=
  (z.1.val * v.A * z.2.val, z.1.val * v.B, v.C * z.2.val)

theorem gaugeFormula_eq {n m p : ℕ} (v : KempfNess.Realization n m p) (P : PositiveGram n) :
    gaugeFormula v (P.val, (inverse P).val) = (gauge (positiveUnit P) v).coordinates := by
  simp only [gaugeFormula, Realization.gauge, Realization.conjugate, coordinates, Matrix.coe_units_inv,
    positiveUnit_coe, inverse_coe]

theorem gaugeFormula_contDiff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ContDiff ℝ ⊤ (gaugeFormula v) := by
  have hc : ContDiff ℝ ⊤ (fun X : HermitianMatrix n => X.val) :=
    (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtypeL.contDiff
  have hf (i j : Fin n) : ContDiff ℝ ⊤
      (fun z : HermitianMatrix n × HermitianMatrix n => z.1.val i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hc i) j).comp contDiff_fst
  have hs (i j : Fin n) : ContDiff ℝ ⊤
      (fun z : HermitianMatrix n × HermitianMatrix n => z.2.val i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hc i) j).comp contDiff_snd
  have hA : ContDiff ℝ ⊤ (fun z : HermitianMatrix n × HermitianMatrix n => z.1.val * v.A * z.2.val) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum (fun k _ =>
      (ContDiff.sum (fun l _ => (hf i l).mul contDiff_const)).mul (hs k j))
  have hB : ContDiff ℝ ⊤ (fun z : HermitianMatrix n × HermitianMatrix n => z.1.val * v.B) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum (fun k _ => (hf i k).mul contDiff_const)
  have hC : ContDiff ℝ ⊤ (fun z : HermitianMatrix n × HermitianMatrix n => v.C * z.2.val) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum (fun k _ => contDiff_const.mul (hs k j))
  exact hA.prodMk (hB.prodMk hC)

theorem positiveCoordinates_contMDiff (n : ℕ) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n × HermitianMatrix n)) ⊤
      (fun P : PositiveGram n => (P.val, (inverse P).val)) := by
  have hp : ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (Subtype.val : PositiveGram n → HermitianMatrix n) :=
    contMDiff_subtype_val (U := positiveGramOpenSet n)
  have hi : ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) ⊤
      (fun P : PositiveGram n => (inverse P).val) := hp.comp (inverse_contMDiff n)
  exact hp.prodMk_space hi

theorem gaugeCoordinates_contMDiff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, Ambient n m p)) ⊤
      (fun P : PositiveGram n => gaugeFormula v (P.val, (inverse P).val)) :=
  (gaugeFormula_contDiff v).contMDiff.comp (positiveCoordinates_contMDiff n)

theorem ambientSelfPairing_contDiff (n m p : ℕ) :
    ContDiff ℝ ⊤ (fun x : Ambient n m p => ambientRealPairing n m p x x) :=
  (ambientRealPairing n m p).contDiff.clm_apply contDiff_id

theorem gaugeEnergy_contMDiff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ContMDiff (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ)) ⊤ (gaugeEnergy v) := by
  have he : gaugeEnergy v = (fun P : PositiveGram n => ambientRealPairing n m p
      (gaugeFormula v (P.val, (inverse P).val)) (gaugeFormula v (P.val, (inverse P).val))) := by
    funext P
    rw [gaugeFormula_eq, ambientRealPairing_self]
    rfl
  rw [he]
  exact (ambientSelfPairing_contDiff n m p).contMDiff.comp (gaugeCoordinates_contMDiff v)

theorem gaugeEnergy_gradient_inverse {n m p : ℕ} (v : KempfNess.Realization n m p)
    (P : PositiveGram n) :
    mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse P
      (gradient (gaugeEnergy v) P) = gradient (gaugeEnergy v.dual) (inverse P) :=
  gradient_inverse (gaugeEnergy v) (gaugeEnergy v.dual) P
    ((gaugeEnergy_contMDiff v.dual).mdifferentiableAt (by simp))
    (funext (gaugeEnergy_inverse v))

theorem gaugeEnergy_trajectory_inverse {n m p : ℕ} (v : KempfNess.Realization n m p)
    (γ : ℝ → PositiveGram n) (s : Set ℝ) (hγ : IsGradientTrajectoryOn (gaugeEnergy v) γ s) :
    IsGradientTrajectoryOn (gaugeEnergy v.dual) (inverse ∘ γ) s :=
  gradientTrajectory_inverse (gaugeEnergy v) (gaugeEnergy v.dual) γ s
    (fun _ _ => (gaugeEnergy_contMDiff v.dual).mdifferentiableAt (by simp))
    (funext (gaugeEnergy_inverse v)) hγ

theorem gaugeEnergy_trajectory_inverse_from_identity {n m p : ℕ}
    (v : KempfNess.Realization n m p) (γ : ℝ → PositiveGram n) (s : Set ℝ)
    (hγ : IsGradientTrajectoryOn (gaugeEnergy v) γ s) (h0 : γ 0 = positiveGramOne n) :
    IsGradientTrajectoryOn (gaugeEnergy v.dual) (inverse ∘ γ) s ∧
      (inverse ∘ γ) 0 = positiveGramOne n := by
  refine ⟨gaugeEnergy_trajectory_inverse v γ s hγ, ?_⟩
  rw [Function.comp_apply, h0, inverse_one]

theorem gaugeEnergy_trajectory_inverse_iff {n m p : ℕ} (v : KempfNess.Realization n m p)
    (γ : ℝ → PositiveGram n) (s : Set ℝ) :
    IsGradientTrajectoryOn (gaugeEnergy v.dual) (inverse ∘ γ) s ↔
      IsGradientTrajectoryOn (gaugeEnergy v) γ s := by
  constructor
  · intro h
    simpa only [dual_dual, Function.comp_def, inverse_inverse] using
      gaugeEnergy_trajectory_inverse v.dual (inverse ∘ γ) s h
  · exact gaugeEnergy_trajectory_inverse v γ s

end KempfNess.PositiveCone

namespace KempfNess.PositiveCone

open Matrix Master Realization
open scoped ComplexOrder Topology Manifold Matrix.Norms.Elementwise

attribute [local instance] hermitianNormedAddCommGroup hermitianNormedSpace
  hermitianOperatorNorm hermitianDualNorm hermitianBilinearNorm

theorem hermitianSandwich_one {n : ℕ} (X : HermitianMatrix n) :
    hermitianSandwich (positiveGramOne n).val X = X := by
  apply Subtype.ext
  rw [hermitianSandwich_coe]
  change (1 : Matrix (Fin n) (Fin n) ℂ) * X.val * 1 = X.val
  rw [Matrix.one_mul, Matrix.mul_one]

theorem affineMetricForm_one {n : ℕ} (X Y : HermitianMatrix n) :
    affineMetricForm (positiveGramOne n) X Y = hermitianPairing n X Y := by
  rw [affineMetricForm_apply, inverse_one, hermitianSandwich_one]

theorem inverse_mfderiv_one {n : ℕ} (X : HermitianMatrix n) :
    mfderiv (𝓘(ℝ, HermitianMatrix n)) (𝓘(ℝ, HermitianMatrix n)) inverse (positiveGramOne n) X =
      -X := by
  rw [inverse_mfderiv_apply, inversionVelocity_eq, inverse_one, hermitianSandwich_one]

theorem gaugeEnergy_gradient_dual_one {n m p : ℕ} (v : KempfNess.Realization n m p) :
    gradient (gaugeEnergy v.dual) (positiveGramOne n) =
      -gradient (gaugeEnergy v) (positiveGramOne n) := by
  have h := gaugeEnergy_gradient_inverse v (positiveGramOne n)
  rw [inverse_mfderiv_one, inverse_one] at h
  exact h.symm

end KempfNess.PositiveCone
