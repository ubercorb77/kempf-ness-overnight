import KempfNess.MatrixInverse
import KempfNess.Criticality

/-!
# The actual gauge-action derivative and energy criticality

Gauge velocities are derived by differentiating matrix multiplication and
inversion. Curves realizing every matrix velocity are constructed locally
through the identity. This links the algebraic moment to the critical-point
condition instead of defining criticality by moment vanishing.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Matrix.Norms.Elementwise

theorem gauge_curve_derivative {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, HasDerivAt (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0) :
    (∀ i j, HasDerivAt (fun t => (gauge (g t) v).A i j) ((v.orbitTangent X).A i j) 0) ∧
    (∀ i j, HasDerivAt (fun t => (gauge (g t) v).B i j) ((v.orbitTangent X).B i j) 0) ∧
    (∀ i j, HasDerivAt (fun t => (gauge (g t) v).C i j) ((v.orbitTangent X).C i j) 0) := by
  have hdet : (↑(g 0) : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by simp [hg]
  have hi : ∀ i j, HasDerivAt (fun t => (↑((g t)⁻¹) : Matrix (Fin n) (Fin n) ℂ) i j)
      ((-X) i j) 0 := by
    intro i j
    simpa only [Matrix.coe_units_inv, hg, Units.val_one, inv_one,
      Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one] using
      KempfNess.hasDerivAt_matrix_inv_entry (fun t => ↑(g t)) X 0 hX hdet i j
  have hA := KempfNess.hasDerivAt_matrix_mul (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ))
    (fun _ => v.A) X 0 0 hX (fun i j => hasDerivAt_const 0 (v.A i j))
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simpa only [gauge, conjugate, orbitTangent, hg, Units.val_one, inv_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_neg,
      sub_eq_add_neg] using
      KempfNess.hasDerivAt_matrix_mul
        (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) * v.A)
        (fun t => (↑((g t)⁻¹) : Matrix (Fin n) (Fin n) ℂ)) _ (-X) 0 hA hi i j
  · intro i j
    simpa only [gauge, orbitTangent, Matrix.mul_zero, add_zero] using
      KempfNess.hasDerivAt_matrix_mul (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ))
        (fun _ => v.B) X 0 0 hX (fun i j => hasDerivAt_const 0 (v.B i j)) i j
  · intro i j
    simpa only [gauge, orbitTangent, Matrix.zero_mul, zero_add, Matrix.mul_neg] using
      KempfNess.hasDerivAt_matrix_mul (fun _ => v.C)
        (fun t => (↑((g t)⁻¹) : Matrix (Fin n) (Fin n) ℂ)) 0 (-X) 0
        (fun i j => hasDerivAt_const 0 (v.C i j)) hi i j

theorem gauge_coordinates_hasDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, HasDerivAt (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0) :
    HasDerivAt (fun t => (gauge (g t) v).coordinates) (v.orbitTangent X).coordinates 0 := by
  obtain ⟨hA, hB, hC⟩ := gauge_curve_derivative v g hg X hX
  have ha := hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hA i))
  have hb := hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hB i))
  have hc := hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hC i))
  exact ha.prodMk (hb.prodMk hc)

theorem gauge_energy_hasDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, HasDerivAt (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0) :
    HasDerivAt (fun t => (gauge (g t) v).energy)
      (2 * (KempfNess.frobenius X v.moment).re) 0 := by
  obtain ⟨hA, hB, hC⟩ := gauge_curve_derivative v g hg X hX
  simpa only [hg, gauge_one, orbitAdjoint_pairing, orbitAdjoint_self] using
    energy_hasDerivAt (fun t => gauge (g t) v) (v.orbitTangent X) 0 hA hB hC

theorem hermitian_gauge_energy_hasDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : g 0 = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hH : Xᴴ = X)
    (hX : ∀ i j, HasDerivAt (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0) :
    HasDerivAt (fun t => (gauge (g t) v).energy)
      (2 * (Matrix.trace (X * v.moment)).re) 0 := by
  simpa only [KempfNess.frobenius_eq_trace, hH] using gauge_energy_hasDerivAt v g hg X hX

noncomputable def gaugeLine {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ := by
  classical
  exact if h : IsUnit (1 + (t : ℂ) • X) then h.unit else 1

theorem gaugeLine_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : gaugeLine X 0 = 1 := by
  classical
  apply Units.ext
  simp [gaugeLine]

theorem gaugeLine_hasDerivAt_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun t => (↑(gaugeLine X t) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0 := by
  classical
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have hl : ∀ a b, HasDerivAt (fun t : ℝ => (1 + (t : ℂ) • X) a b) (X a b) 0 := by
    intro a b
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      (hc.mul_const (X a b)).const_add ((1 : Matrix (Fin n) (Fin n) ℂ) a b)
  have he : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (1 + (t : ℂ) • X) := by
    have hdet := (KempfNess.matrix_det_differentiableAt
      (fun t : ℝ => 1 + (t : ℂ) • X) 0 (fun a b => (hl a b).differentiableAt)).continuousAt
    filter_upwards [hdet.eventually_ne (by simp : (1 + (0 : ℂ) • X).det ≠ 0)] with t ht
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
  apply (hl i j).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  rw [gaugeLine, dif_pos ht, IsUnit.unit_spec]

theorem momentZero_iff_orbitEnergyCritical {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.MomentZero ↔ v.OrbitEnergyCritical := by
  constructor
  · intro hmu g hg hd
    let X : Matrix (Fin n) (Fin n) ℂ :=
      fun i j => deriv (fun t => (↑(g t) : Matrix (Fin n) (Fin n) ℂ) i j) 0
    have h := gauge_energy_hasDerivAt v g hg X (fun i j => (hd i j).hasDerivAt)
    simpa only [show v.moment = 0 from hmu, KempfNess.frobenius, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, Complex.zero_re] using h
  · intro hc
    have hd := gauge_energy_hasDerivAt v (gaugeLine v.moment) (gaugeLine_zero v.moment)
      v.moment (gaugeLine_hasDerivAt_entry v.moment)
    have hz := hc (gaugeLine v.moment) (gaugeLine_zero v.moment)
      (fun i j => (gaugeLine_hasDerivAt_entry v.moment i j).differentiableAt)
    have he := hd.unique hz
    have hnorm : (KempfNess.frobenius v.moment v.moment).re = 0 := by linarith
    exact (KempfNess.frobenius_self_re_eq_zero_iff v.moment).mp hnorm

end KempfNess.Realization
