import KempfNess.BalanceUniqueness

/-!
# Criticality in the positive gauge chart

Criticality here quantifies actual differentiable curves of positive definite
matrices through the chosen gauge. A positive congruence curve supplies a
detecting direction, proving its equivalence with zero moment. Thus restriction
to the positive cone does not hide an extra critical-point assumption.
-/

namespace KempfNess

open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise Topology

theorem frobenius_add_left {n m : ℕ} (M N P : Matrix (Fin n) (Fin m) ℂ) :
    frobenius (M + N) P = frobenius M P + frobenius N P := by
  simp [frobenius, add_mul, Finset.sum_add_distrib]

theorem posDef_weight_frobenius_zero {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosDef) (hz : (frobenius (P * M) M).re = 0) : M = 0 := by
  let s := hP.posDef_sqrt.isUnit.unit
  have hs : (s : Matrix (Fin n) (Fin n) ℂ) = hP.posSemidef.sqrt :=
    hP.posDef_sqrt.isUnit.unit_spec
  have he : frobenius (P * M) M =
      frobenius ((s : Matrix (Fin n) (Fin n) ℂ) * M)
        ((s : Matrix (Fin n) (Fin n) ℂ) * M) := by
    rw [frobenius_mul_left, frobenius_mul_left, hP.isHermitian.eq, hs,
      hP.posDef_sqrt.isHermitian.eq, ← Matrix.mul_assoc, hP.posSemidef.sqrt_mul_self]
  rw [he] at hz
  have hprod := (frobenius_self_re_eq_zero_iff _).mp hz
  have h := congrArg (fun N => (↑s⁻¹ : Matrix (Fin n) (Fin n) ℂ) * N) hprod
  simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_zero] using h

namespace Realization

def PositiveGaugeCritical {n m p : ℕ} (v : KempfNess.Realization n m p)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Prop :=
  ∀ q : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ, q 0 = P →
    (∀ t : ℝ, (q t : Matrix (Fin n) (Fin n) ℂ).PosDef) →
    (∀ i j, DifferentiableAt ℝ (fun t => (q t : Matrix (Fin n) (Fin n) ℂ) i j) 0) →
    HasDerivAt (fun t => (gauge (q t) v).energy) 0 0

theorem gauge_energy_hasDerivAt_base {n m p : ℕ} (v : KempfNess.Realization n m p)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (q : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hq : q 0 = P)
    (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, HasDerivAt (fun t => (q t : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0) :
    HasDerivAt (fun t => (gauge (q t) v).energy)
      (2 * (KempfNess.frobenius (X * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ))
        (gauge P v).moment).re) 0 := by
  have hd : ∀ i j, HasDerivAt
      (fun t => (↑(q t * P⁻¹) : Matrix (Fin n) (Fin n) ℂ) i j)
      ((X * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)) i j) 0 := by
    intro i j
    simpa only [Units.val_mul, Matrix.mul_zero, add_zero] using
      KempfNess.hasDerivAt_matrix_mul (fun t => (q t : Matrix (Fin n) (Fin n) ℂ))
        (fun _ => (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)) X 0 0 hX
        (fun i j => hasDerivAt_const 0 ((↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) i j)) i j
  have he := gauge_energy_hasDerivAt (gauge P v) (fun t => q t * P⁻¹)
    (by change q 0 * P⁻¹ = 1; rw [hq, mul_inv_cancel]) _ hd
  simpa only [← gauge_mul, mul_assoc, inv_mul_cancel, mul_one] using he

noncomputable def positiveCongruenceLine {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  star (gaugeLine X t) * P * gaugeLine X t

theorem positiveCongruenceLine_zero {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : Matrix (Fin n) (Fin n) ℂ) : positiveCongruenceLine P X 0 = P := by
  simp [positiveCongruenceLine, gaugeLine_zero]

theorem positiveCongruenceLine_posDef {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (positiveCongruenceLine P X t : Matrix (Fin n) (Fin n) ℂ).PosDef := by
  apply hP.conjTranspose_mul_mul_same
  intro x y h
  have hi := congrArg (fun z =>
    (↑(gaugeLine X t)⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using hi

theorem positiveCongruenceLine_hasDerivAt_entry {n : ℕ}
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    HasDerivAt (fun t => (positiveCongruenceLine P X t : Matrix (Fin n) (Fin n) ℂ) i j)
      ((Xᴴ * (P : Matrix (Fin n) (Fin n) ℂ) + (P : Matrix (Fin n) (Fin n) ℂ) * X) i j) 0 := by
  have hs : ∀ i j, HasDerivAt
      (fun t => (↑(gaugeLine X t) : Matrix (Fin n) (Fin n) ℂ)ᴴ i j) (Xᴴ i j) 0 := by
    intro i j
    exact (gaugeLine_hasDerivAt_entry X j i).star
  have hl := KempfNess.hasDerivAt_matrix_mul
    (fun t => (↑(gaugeLine X t) : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    (fun _ => (P : Matrix (Fin n) (Fin n) ℂ)) Xᴴ 0 0 hs
    (fun i j => hasDerivAt_const 0 ((P : Matrix (Fin n) (Fin n) ℂ) i j))
  have hl' : ∀ i j, HasDerivAt
      (fun t => ((↑(gaugeLine X t) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (P : Matrix (Fin n) (Fin n) ℂ)) i j)
      ((Xᴴ * (P : Matrix (Fin n) (Fin n) ℂ)) i j) 0 := by
    intro i j
    simpa only [Matrix.mul_zero, add_zero] using hl i j
  simpa only [positiveCongruenceLine, Units.val_mul, Units.coe_star,
    gaugeLine_zero, Units.val_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] using
    KempfNess.hasDerivAt_matrix_mul
      (fun t => (↑(gaugeLine X t) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (P : Matrix (Fin n) (Fin n) ℂ))
      (fun t => (↑(gaugeLine X t) : Matrix (Fin n) (Fin n) ℂ))
      (Xᴴ * (P : Matrix (Fin n) (Fin n) ℂ)) X 0 hl'
      (gaugeLine_hasDerivAt_entry X) i j

theorem positiveGaugeCritical_iff_momentZero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef) :
    v.PositiveGaugeCritical P ↔ (gauge P v).MomentZero := by
  constructor
  · intro hc
    let M := (gauge P v).moment
    let X := M * (P : Matrix (Fin n) (Fin n) ℂ)
    have hd := positiveCongruenceLine_hasDerivAt_entry P X
    have henergy := gauge_energy_hasDerivAt_base v P (positiveCongruenceLine P X)
      (positiveCongruenceLine_zero P X) _ hd
    have hz := hc (positiveCongruenceLine P X) (positiveCongruenceLine_zero P X)
      (positiveCongruenceLine_posDef P hP X) (fun i j => (hd i j).differentiableAt)
    have he := henergy.unique hz
    have hX : (Xᴴ * (P : Matrix (Fin n) (Fin n) ℂ) +
        (P : Matrix (Fin n) (Fin n) ℂ) * X) *
        (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
        (P : Matrix (Fin n) (Fin n) ℂ) * M + (P : Matrix (Fin n) (Fin n) ℂ) * M := by
      simp only [X, M, Matrix.conjTranspose_mul, hP.isHermitian.eq, moment_hermitian,
        Matrix.add_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [hX, KempfNess.frobenius_add_left, Complex.add_re] at he
    exact posDef_weight_frobenius_zero (P : Matrix (Fin n) (Fin n) ℂ) M hP (by linarith)
  · intro hmu q hq _ hd
    let X : Matrix (Fin n) (Fin n) ℂ :=
      fun i j => deriv (fun t => (q t : Matrix (Fin n) (Fin n) ℂ) i j) 0
    have he := gauge_energy_hasDerivAt_base v P q hq X (fun i j => (hd i j).hasDerivAt)
    simpa only [show (gauge P v).moment = 0 from hmu, KempfNess.frobenius,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re] using he

theorem existsUnique_positive_chart_critical_gauge {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃! P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (P : Matrix (Fin n) (Fin n) ℂ).PosDef ∧ v.PositiveGaugeCritical P := by
  obtain ⟨P, ⟨hP, hmu⟩, huniq⟩ := existsUnique_positive_balanced_gauge v hv
  refine ⟨P, ⟨hP, (positiveGaugeCritical_iff_momentZero v P hP).mpr hmu⟩, ?_⟩
  intro q hq
  exact huniq q ⟨hq.1, (positiveGaugeCritical_iff_momentZero v q hq.1).mp hq.2⟩

theorem positiveGaugeCritical_of_positive_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hmin : ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (q : Matrix (Fin n) (Fin n) ℂ).PosDef → (gauge P v).energy ≤ (gauge q v).energy) :
    v.PositiveGaugeCritical P := by
  intro q hq hpos hd
  let X : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => deriv (fun t => (q t : Matrix (Fin n) (Fin n) ℂ) i j) 0
  have he := gauge_energy_hasDerivAt_base v P q hq X (fun i j => (hd i j).hasDerivAt)
  have hlocal : IsLocalMin (fun t : ℝ => (gauge (q t) v).energy) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [hq] using hmin (q t) (hpos t)
  have hz := hlocal.hasDerivAt_eq_zero he
  simpa only [hz] using he

theorem positiveGaugeCritical_iff_positive_minimum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : (P : Matrix (Fin n) (Fin n) ℂ).PosDef) :
    v.PositiveGaugeCritical P ↔ ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (q : Matrix (Fin n) (Fin n) ℂ).PosDef → (gauge P v).energy ≤ (gauge q v).energy := by
  constructor
  · intro hc q _
    exact minimal_balanced_fiber_minimum (gauge P v) (minimal_gauge v hv P)
      ((positiveGaugeCritical_iff_momentZero v P hP).mp hc) (gauge q v)
      (by rw [rationalTransfer_gauge, rationalTransfer_gauge])
  · exact positiveGaugeCritical_of_positive_minimum v P

theorem existsUnique_positive_chart_minimizer {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    ∃! P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (P : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
      ∀ q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        (q : Matrix (Fin n) (Fin n) ℂ).PosDef → (gauge P v).energy ≤ (gauge q v).energy := by
  obtain ⟨P, ⟨hP, hc⟩, huniq⟩ := existsUnique_positive_chart_critical_gauge v hv
  refine ⟨P, ⟨hP, (positiveGaugeCritical_iff_positive_minimum v hv P hP).mp hc⟩, ?_⟩
  intro q hq
  exact huniq q ⟨hq.1, (positiveGaugeCritical_iff_positive_minimum v hv q hq.1).mpr hq.2⟩

end Realization
end KempfNess
