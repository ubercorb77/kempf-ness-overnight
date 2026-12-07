import KempfNess.EntropyChartSource

/-! Literal source-coordinate bridges, the unique Hessian operator and its determinant, positivity and full balanced SISO coverage. -/

namespace KempfNess.EntropyChart

open Matrix EntropyTwo Realization EntropyHessian GramNormal NormedSpace
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

theorem value_eq_source_log {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l psi : Fin n → ℂ)
    (X : realSkewSpace n) (hX : X ∈ domain n) :
    value g l psi X = ReducedEnergy.value l psi (logParameter (chart g X)) := by
  rw [ReducedEnergy.value, exp_logParameter _ (chart_posDef g X hX) (chart_orthogonal g hg X hX)]
  rfl

theorem source_value_eq_chart {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l psi : Fin n → ℂ)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    ReducedEnergy.value l psi K =
      value g l psi (inverseChart g (exp ℂ (SkewExponential.generator K))) := by
  rw [value, chart_inverseChart g hg _ (SkewExponential.exp_generator_posDef K hK)
    (SkewExponential.exp_generator_orthogonal K hK)]
  rfl

theorem source_parameter_chart_zero {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = -K) :
    inverseChart (SkewExponential.halfGauge (SkewExponential.generator K))
      (exp ℂ (SkewExponential.generator K)) = 0 := by
  rw [← SkewExponential.halfGauge_gram _ (SkewExponential.generator_hermitian K hK), inverseChart_gram]

theorem value_native_hessian_operator {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (hmu : (symmetricSpectralFamily g l psi).MomentZero) (X Y : realSkewSpace n) :
    fderiv ℝ (fderiv ℝ (value g l psi)) 0 Y X =
      (KempfNess.frobenius X.val
        ((EntropySplit.realSkewOperator (symmetricSpectralFamily g l psi)
          (symmetricSpectralFamily_transpose g (by
            rw [Matrix.coe_units_inv]
            exact (Matrix.inv_eq_left_inv hg).symm) l psi) hmu) Y).val).re :=
  value_native_hessian g hg l r psi hp hroot hmu X Y

theorem hessian_operator_unique {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (hs : (symmetricSpectralFamily g l psi).transpose = symmetricSpectralFamily g l psi)
    (hmu : (symmetricSpectralFamily g l psi).MomentZero)
    (L : realSkewSpace n →ₗ[ℝ] realSkewSpace n)
    (hL : ∀ X Y : realSkewSpace n, (KempfNess.frobenius X.val (L Y).val).re =
      fderiv ℝ (fderiv ℝ (value g l psi)) 0 Y X) :
    L = EntropySplit.realSkewOperator (symmetricSpectralFamily g l psi) hs hmu := by
  apply LinearMap.ext
  intro Y
  let D := L Y - EntropySplit.realSkewOperator (symmetricSpectralFamily g l psi) hs hmu Y
  have he := hL D Y
  rw [value_native_hessian g hg l r psi hp hroot hmu] at he
  have hz : (KempfNess.frobenius D.val D.val).re = 0 := by
    change (KempfNess.frobenius D.val
      ((L Y).val - (symmetricSpectralFamily g l psi).orbitOperator Y.val)).re = 0
    rw [KempfNess.frobenius_sub_right, Complex.sub_re]
    exact sub_eq_zero.mpr he
  have hd : D = 0 := Subtype.ext ((KempfNess.frobenius_self_re_eq_zero_iff D.val).mp hz)
  exact sub_eq_zero.mp hd

theorem hessian_operator_determinant {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (hs : (symmetricSpectralFamily g l psi).transpose = symmetricSpectralFamily g l psi)
    (hmu : (symmetricSpectralFamily g l psi).MomentZero)
    (L : realSkewSpace n →ₗ[ℝ] realSkewSpace n)
    (hL : ∀ X Y : realSkewSpace n, (KempfNess.frobenius X.val (L Y).val).re =
      fderiv ℝ (fderiv ℝ (value g l psi)) 0 Y X) :
    LinearMap.det L = LinearMap.det
      (EntropySplit.realSkewOperator (symmetricSpectralFamily g l psi) hs hmu) := by
  rw [hessian_operator_unique g hg l r psi hp hroot hs hmu L hL]

theorem value_native_hessian_positive {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : g.valᵀ*g.val = 1) (l r psi : Fin n → ℂ)
    (hl : Function.Injective l) (hp : ∀ i, psi i ≠ 0) (hroot : ∀ i, psi i^2 = r i)
    (hmu : (symmetricSpectralFamily g l psi).MomentZero)
    (X : realSkewSpace n) (hX : X ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (value g l psi)) 0 X X := by
  rw [value_native_hessian g hg l r psi hp hroot hmu, orbitOperator, ← orbitAdjoint_pairing]
  apply gram_self_re_pos _ (symmetricSpectralFamily_minimal g l psi hl hp).1
  intro he
  exact hX (Subtype.ext he)

theorem source_symmetric_hessian_chart {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hs : v.transpose = v) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i))) :
    ∃ psi : Fin n → ℂ, (∀ i, psi i ≠ 0) ∧ (∀ i, psi i^2 = r i) ∧
      ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, g.valᵀ*g.val = 1 ∧
        symmetricSpectralFamily g l psi = v ∧
        ∀ X Y : realSkewSpace n, fderiv ℝ (fderiv ℝ (value g l psi)) 0 Y X =
          (KempfNess.frobenius X.val (v.orbitOperator Y.val)).re := by
  classical
  choose psi hpsi using (fun i : Fin n => IsAlgClosed.exists_pow_nat_eq (r i) (n := 2) (by decide))
  have hp (i : Fin n) : psi i ≠ 0 := by
    intro hi
    apply hr i
    rw [← hpsi i, hi, zero_pow (by decide)]
  have hdiag : (SymmetricFrame.diagonalSystem l psi).rationalTransfer = v.rationalTransfer := by
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst a
    subst b
    rw [SymmetricFrame.diagonalSystem_transfer, hT]
    simp only [hpsi]
  obtain ⟨g, hg, hgv⟩ := SymmetricFrame.symmetric_spectral_coverage v hs l psi hl hp hdiag
  have hgo : g.valᵀ*g.val = 1 := by rw [hg, Units.inv_mul]
  refine ⟨psi, hp, hpsi, g, hgo, hgv, ?_⟩
  intro X Y
  have hm : (symmetricSpectralFamily g l psi).MomentZero := by rw [hgv]; exact hmu
  simpa only [hgv] using value_native_hessian g hgo l r psi hp hpsi hm X Y

theorem source_balanced_hessian_chart {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.Minimal) (hmu : v.MomentZero) (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i))) :
    ∃ q : (Matrix (Fin n) (Fin n) ℂ)ˣ, q.valᴴ = (q⁻¹).val ∧
      ∃ psi : Fin n → ℂ, (∀ i, psi i ≠ 0) ∧ (∀ i, psi i^2 = r i) ∧
        ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, g.valᵀ*g.val = 1 ∧
          symmetricSpectralFamily g l psi = gauge q v ∧
          ∀ X Y : realSkewSpace n, fderiv ℝ (fderiv ℝ (value g l psi)) 0 Y X =
            (KempfNess.frobenius X.val ((gauge q v).orbitOperator Y.val)).re := by
  obtain ⟨q, hq, hs, hb⟩ := reciprocal_balanced_exists_symmetric_unitary_gauge
    v hv hmu (siso_rationalReciprocal v)
  have hqT : (gauge q v).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i)) := by
    rw [rationalTransfer_gauge]
    exact hT
  exact ⟨q, hq, source_symmetric_hessian_chart (gauge q v) hs hb l r hl hr hqT⟩

end KempfNess.EntropyChart
