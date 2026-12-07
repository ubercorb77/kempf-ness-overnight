import KempfNess.EntropyChart

/-! An open real skew domain parametrizes every positive complex-orthogonal Gram matrix with smooth inverse. -/

namespace KempfNess.EntropyChart

open Matrix EntropyTwo Realization ReducedEnergy
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

def domain (n : ℕ) : Set (realSkewSpace n) := {X | (1-parameter X).PosDef}

theorem domain_isOpen (n : ℕ) : IsOpen (domain n) := by
  have hc : Continuous (fun X : realSkewSpace n => hermitianProjection n (1-parameter X)) :=
    (hermitianProjection n).continuous.comp
      (continuous_const.sub (parameterLinear n).toContinuousLinearMap.continuous)
  have he : domain n = (fun X : realSkewSpace n => hermitianProjection n (1-parameter X)) ⁻¹'
      {H : HermitianMatrix n | (H : Matrix (Fin n) (Fin n) ℂ).PosDef} := by
    ext X
    change (1-parameter X).PosDef ↔
      (hermitianProjection n (1-parameter X) : Matrix (Fin n) (Fin n) ℂ).PosDef
    rw [hermitianProjection_coe _ ((Matrix.isHermitian_one).sub (parameter_hermitian X)).eq]
  rw [he]
  exact (Master.positiveGram_isOpen n).preimage hc

theorem zero_mem_domain (n : ℕ) : (0 : realSkewSpace n) ∈ domain n := by
  change (1-parameter (0 : realSkewSpace n)).PosDef
  simpa [parameter] using (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef)

theorem congruence_posDef {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : E.PosDef) : (congruence g E).PosDef :=
  hE.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit)

theorem orthogonal_inverse {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) : (g⁻¹).valᵀ*(g⁻¹).val = 1 := by
  have ht : g.valᵀ = (g⁻¹).val := by
    rw [Matrix.coe_units_inv]
    exact (Matrix.inv_eq_left_inv hg).symm
  calc
    _ = g.val*g.valᵀ := by rw [← ht, Matrix.transpose_transpose]
    _ = 1 := by rw [ht, Units.mul_inv]

theorem congruence_orthogonal {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (E : Matrix (Fin n) (Fin n) ℂ) (hE : E*Eᵀ = 1) :
    congruence g E * (congruence g E)ᵀ = 1 := by
  have ht : g.valᵀ = (g⁻¹).val := by
    rw [Matrix.coe_units_inv]
    exact (Matrix.inv_eq_left_inv hg).symm
  have hgg : g.val*g.valᵀ = 1 := by rw [ht, Units.mul_inv]
  have hstar : g.valᴴ*(g.valᴴ)ᵀ = 1 := by
    have h := congrArg Matrix.conjTranspose hg
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose] using h
  calc
    _ = g.valᴴ * E * (g.val*g.valᵀ) * Eᵀ * (g.valᴴ)ᵀ := by
      simp only [congruence, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = g.valᴴ*(E*Eᵀ)*(g.valᴴ)ᵀ := by rw [hgg]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [hE, Matrix.mul_one, hstar]

theorem positive_orthogonal_special {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.PosDef) (ho : E*Eᵀ = 1) : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ := by
  have hd : E.det*E.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det ho
  have hone : E.det = 1 := by
    rcases mul_self_eq_one_iff.mp hd with h | h
    · exact h
    · have hp := hE.det_pos
      rw [h] at hp
      norm_num [Complex.lt_def] at hp
  exact Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mpr ho, hone⟩

theorem chart_posDef {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : realSkewSpace n) (hX : X ∈ domain n) : (chart g X).PosDef :=
  congruence_posDef g _ (Cayley.forward_posDef_of_denominator_posDef _ (parameter_transpose X) hX)

theorem chart_orthogonal {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (X : realSkewSpace n) (hX : X ∈ domain n) :
    chart g X * (chart g X)ᵀ = 1 :=
  congruence_orthogonal g hg _ (Cayley.forward_orthogonal _ (parameter_transpose X)
    ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit))

theorem chart_inverseChart {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.PosDef) (ho : E*Eᵀ = 1) : chart g (inverseChart g E) = E := by
  have hp := congruence_posDef g⁻¹ E hE
  have hu : IsUnit (congruence g⁻¹ E+1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hp.add Matrix.PosDef.one).isUnit
  have hs := positive_orthogonal_special _ hp
    (congruence_orthogonal g⁻¹ (orthogonal_inverse g hg) E ho)
  rw [chart, inverseChart, parameter_decode _ (Cayley.backward_hermitian _ hp.isHermitian hu)
    (Cayley.backward_skew _ hs hu), Cayley.forward_backward _ hu]
  simpa only [inv_inv] using congruence_inverse g⁻¹ E

theorem inverseChart_mem_domain {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E.PosDef) (ho : E*Eᵀ = 1) : inverseChart g E ∈ domain n := by
  have hp := congruence_posDef g⁻¹ E hE
  have hu : IsUnit (congruence g⁻¹ E+1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hp.add Matrix.PosDef.one).isUnit
  have hs := positive_orthogonal_special _ hp
    (congruence_orthogonal g⁻¹ (orthogonal_inverse g hg) E ho)
  change (1-parameter (decode n (Cayley.backward (congruence g⁻¹ E)))).PosDef
  rw [parameter_decode _ (Cayley.backward_hermitian _ hp.isHermitian hu)
    (Cayley.backward_skew _ hs hu)]
  exact Cayley.backward_positive_denominator _ hp

theorem positive_orthogonal_chart_bijective {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) : Set.BijOn (chart g) (domain n) {E | E.PosDef ∧ E*Eᵀ = 1} := by
  refine ⟨fun X hX => ⟨chart_posDef g X hX, chart_orthogonal g hg X hX⟩, ?_, ?_⟩
  · intro X hX Y hY he
    have hh := congrArg (inverseChart g) he
    simpa only [inverseChart_chart g X ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit),
      inverseChart_chart g Y ((Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit)] using hh
  · intro E hE
    exact ⟨inverseChart g E, inverseChart_mem_domain g hg E hE.1 hE.2,
      chart_inverseChart g hg E hE.1 hE.2⟩

theorem inverseChart_positive_contDiffAt {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (E : Matrix (Fin n) (Fin n) ℂ) (hE : E.PosDef) :
    ContDiffAt ℝ ⊤ (inverseChart g) E :=
  inverseChart_contDiffAt g E ((Matrix.isUnit_iff_isUnit_det _).mp
    ((congruence_posDef g⁻¹ E hE).add Matrix.PosDef.one).isUnit)

end KempfNess.EntropyChart
