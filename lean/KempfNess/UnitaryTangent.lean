import KempfNess.GaugeEnergy
import KempfNess.GaugeCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Actual velocities of unitary gauge orbits

Skew-Hermitian generators exponentiate to unitary curves through the identity.
Conversely, differentiating the unitary identity forces a curve's generator
to be skew-Hermitian. Combining these facts with the actual gauge derivative
identifies the orbit velocities with the image of the skew-Hermitian matrices.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology

theorem exponentialGauge_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    exponentialGauge X 0 = 1 := by
  apply Units.ext
  simp [exponentialGauge_val]

theorem exponentialGauge_unitary {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = -X) (t : ℝ) :
    (exponentialGauge X t : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      ↑((exponentialGauge X t)⁻¹) := by
  rw [Matrix.coe_units_inv, exponentialGauge_val, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hX]
  rw [show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t, smul_neg]
  exact Matrix.exp_neg ℂ _

open scoped Matrix.Norms.Operator in
theorem exponentialGauge_hasDerivAt_entry {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun t => (exponentialGauge X t : Matrix (Fin n) (Fin n) ℂ) i j)
      (X i j) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have hl : HasDerivAt (fun t : ℝ => (t : ℂ) • X) X 0 := by
    simpa only [one_smul] using hc.smul_const X
  have he : HasFDerivAt (NormedSpace.exp ℂ : Matrix (Fin n) (Fin n) ℂ → _)
      ((1 : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ).restrictScalars ℝ)
      ((0 : ℂ) • X) := by
    simpa only [zero_smul] using
      (hasFDerivAt_exp_zero (𝕂 := ℂ)
        (𝔸 := Matrix (Fin n) (Fin n) ℂ)).restrictScalars ℝ
  let e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (he.comp_hasDerivAt 0 hl)
  change HasDerivAt (fun t : ℝ => (NormedSpace.exp ℂ ((t : ℂ) • X)) i j) (X i j) 0 at hd
  simpa only [exponentialGauge_val] using hd

open scoped Matrix.Norms.Elementwise

theorem unitary_curve_generator_skew {n : ℕ}
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (hu : ∀ t, (g t : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑((g t)⁻¹))
    (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, HasDerivAt (fun t => (g t : Matrix (Fin n) (Fin n) ℂ) i j)
      (X i j) 0) : Xᴴ = -X := by
  have hs : ∀ i j, HasDerivAt (fun t => (g t : Matrix (Fin n) (Fin n) ℂ)ᴴ i j)
      (Xᴴ i j) 0 := fun i j => (hX j i).star
  have hp : ∀ t, (g t : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (g t : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    intro t
    rw [hu, Units.inv_mul]
  have hz : Xᴴ + X = 0 := by
    ext i j
    have hd := KempfNess.hasDerivAt_matrix_mul
      (fun t => (g t : Matrix (Fin n) (Fin n) ℂ)ᴴ)
      (fun t => (g t : Matrix (Fin n) (Fin n) ℂ)) Xᴴ X 0 hs hX i j
    simp only [hp, hg, Units.val_one, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.one_mul] at hd
    exact hd.unique (hasDerivAt_const _ _)
  exact eq_neg_of_add_eq_zero_left hz

def IsUnitaryOrbitVelocity {n m p : ℕ} (v w : KempfNess.Realization n m p) : Prop :=
  ∃ g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ,
    g 0 = 1 ∧
    (∀ t, (g t : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑((g t)⁻¹)) ∧
    (∀ i j, DifferentiableAt ℝ (fun t => (g t : Matrix (Fin n) (Fin n) ℂ) i j) 0) ∧
    HasDerivAt (fun t => (gauge (g t) v).coordinates) w.coordinates 0

theorem unitaryOrbitVelocity_iff {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.IsUnitaryOrbitVelocity w ↔
      ∃ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X ∧ v.orbitTangent X = w := by
  constructor
  · rintro ⟨g, hg, hu, hd, hw⟩
    let X : Matrix (Fin n) (Fin n) ℂ :=
      fun i j => deriv (fun t => (g t : Matrix (Fin n) (Fin n) ℂ) i j) 0
    have hX : ∀ i j, HasDerivAt (fun t => (g t : Matrix (Fin n) (Fin n) ℂ) i j)
        (X i j) 0 := fun i j => (hd i j).hasDerivAt
    refine ⟨X, unitary_curve_generator_skew g hg hu X hX, ?_⟩
    exact (coordinateEquiv n m p).injective
      ((gauge_coordinates_hasDerivAt v g hg X hX).unique hw)
  · rintro ⟨X, hX, rfl⟩
    refine ⟨exponentialGauge X, exponentialGauge_zero X, exponentialGauge_unitary X hX,
      fun i j => (exponentialGauge_hasDerivAt_entry X i j).differentiableAt, ?_⟩
    exact gauge_coordinates_hasDerivAt v (exponentialGauge X) (exponentialGauge_zero X) X
      (exponentialGauge_hasDerivAt_entry X)

end KempfNess.Realization
