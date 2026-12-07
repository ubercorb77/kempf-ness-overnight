import KempfNess.CayleyChart
import KempfNess.EntropySplit
import KempfNess.SmoothMatrixInverse
import KempfNess.PositiveGram

/-! The normalized real skew Cayley chart, its explicit inverse and the literal reduced expression. -/

namespace KempfNess.EntropyChart

open Matrix EntropyTwo Realization ReducedEnergy
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

noncomputable def parameter {n : ℕ} (X : realSkewSpace n) :
    Matrix (Fin n) (Fin n) ℂ := (Complex.I / 2) • X.val

noncomputable def parameterLinear (n : ℕ) :
    realSkewSpace n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := parameter
  map_add' X Y := smul_add _ _ _
  map_smul' a X := by
    change (Complex.I / 2) • (a • X.val) = a • ((Complex.I / 2) • X.val)
    exact smul_comm _ _ _

theorem parameter_transpose {n : ℕ} (X : realSkewSpace n) :
    (parameter X)ᵀ = -parameter X := by
  rw [parameter, Matrix.transpose_smul, X.property.1, smul_neg]

theorem parameter_hermitian {n : ℕ} (X : realSkewSpace n) :
    (parameter X).IsHermitian := by
  change ((Complex.I / 2) • X.val)ᴴ = (Complex.I / 2) • X.val
  rw [Matrix.conjTranspose_smul, X.property.2]
  simp [neg_div, neg_smul]

noncomputable def decode (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] realSkewSpace n where
  toFun M := ⟨fun i j => ((M i j).im - (M j i).im : ℝ), by
    constructor
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Complex.ofReal_sub]
      ring
    · ext i j
      change star (((M j i).im - (M i j).im : ℝ) : ℂ) =
        -(((M i j).im - (M j i).im : ℝ) : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring⟩
  map_add' M N := by
    apply Subtype.ext
    ext i j
    change (((M+N) i j).im - ((M+N) j i).im : ℝ) =
      (((M i j).im - (M j i).im : ℝ) : ℂ) + (((N i j).im - (N j i).im : ℝ) : ℂ)
    simp only [Matrix.add_apply, Complex.add_im, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  map_smul' a M := by
    apply Subtype.ext
    ext i j
    change (((a • M) i j).im - ((a • M) j i).im : ℝ) =
      a • (((M i j).im - (M j i).im : ℝ) : ℂ)
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.ofReal_mul, Complex.ofReal_sub, RingHom.id_apply]
    ring

theorem decode_parameter {n : ℕ} (X : realSkewSpace n) : decode n (parameter X) = X := by
  apply Subtype.ext
  ext i j
  have ht : X.val j i = -X.val i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) X.property.1
  apply Complex.ext
  · simp [decode, parameter, Matrix.smul_apply, smul_eq_mul, ht, Complex.mul_im]
    ring
  · simp [decode, realSkew_entry_im_zero]

theorem parameter_decode {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (ht : Mᵀ = -M) : parameter (decode n M) = M := by
  have he := OrthogonalLog.hermitian_skew_eq_i_imaginaryPart M hM ht
  ext i j
  have hij : M j i = -M i j := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) ht
  have hre : (M i j).re = 0 :=
    OrthogonalLog.hermitian_skew_entries_pure_imaginary M hM ht i j
  apply Complex.ext <;>
    simp [parameter, decode, hij, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, hre] <;> ring

theorem forward_contDiffAt {n : ℕ} (X : realSkewSpace n)
    (hX : IsUnit (1-parameter X).det) :
    ContDiffAt ℝ ⊤ (fun Y : realSkewSpace n => Cayley.forward (parameter Y)) X := by
  have hp : ContDiff ℝ ⊤ (@parameter n) := (parameterLinear n).toContinuousLinearMap.contDiff
  have he (i j : Fin n) : ContDiff ℝ ⊤ (fun Y : realSkewSpace n => parameter Y i j) :=
    contDiff_pi.mp (contDiff_pi.mp hp i) j
  have hi (i j : Fin n) : ContDiffAt ℝ ⊤
      (fun Y : realSkewSpace n => (1-parameter Y)⁻¹ i j) X :=
    real_contDiffAt_matrix_inv_entry (fun Y : realSkewSpace n => 1-parameter Y)
      (fun a b => contDiff_const.sub (he a b)) X (isUnit_iff_ne_zero.mp hX) i j
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Cayley.forward, Matrix.mul_apply, Matrix.add_apply]
  apply ContDiffAt.sum
  intro k hk
  exact (contDiffAt_const.add (he i k).contDiffAt).mul (hi k j)

theorem backward_contDiffAt {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : IsUnit (E+1).det) : ContDiffAt ℝ ⊤ (@Cayley.backward n) E := by
  have hi (i j : Fin n) : ContDiffAt ℝ ⊤
      (fun M : Matrix (Fin n) (Fin n) ℂ => (M+1)⁻¹ i j) E :=
    real_contDiffAt_matrix_inv_entry (fun M : Matrix (Fin n) (Fin n) ℂ => M+1)
      (fun a b => by fun_prop) E (isUnit_iff_ne_zero.mp hE) i j
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Cayley.backward, Matrix.mul_apply, Matrix.sub_apply]
  apply ContDiffAt.sum
  intro k hk
  exact ((by fun_prop : ContDiffAt ℝ ⊤
    (fun M : Matrix (Fin n) (Fin n) ℂ => M i k) E).sub contDiffAt_const).mul (hi k j)

noncomputable def congruence {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (E : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := g.valᴴ * E * g.val

theorem congruence_contDiff {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ContDiff ℝ ⊤ (congruence g) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [congruence, Matrix.mul_apply]
  fun_prop

theorem congruence_inverse {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (E : Matrix (Fin n) (Fin n) ℂ) : congruence g⁻¹ (congruence g E) = E := by
  simp only [congruence, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    Units.mul_inv, Matrix.conjTranspose_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

noncomputable def chart {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : realSkewSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  congruence g (Cayley.forward (parameter X))

noncomputable def inverseChart {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (E : Matrix (Fin n) (Fin n) ℂ) : realSkewSpace n :=
  decode n (Cayley.backward (congruence g⁻¹ E))

theorem inverseChart_chart {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : realSkewSpace n) (hX : IsUnit (1-parameter X).det) :
    inverseChart g (chart g X) = X := by
  rw [inverseChart, chart, congruence_inverse, Cayley.backward_forward _ hX, decode_parameter]

theorem chart_contDiffAt {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X : realSkewSpace n) (hX : IsUnit (1-parameter X).det) :
    ContDiffAt ℝ ⊤ (chart g) X :=
  (congruence_contDiff g).contDiffAt.comp X (forward_contDiffAt X hX)

theorem inverseChart_contDiffAt {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : IsUnit (congruence g⁻¹ E+1).det) :
    ContDiffAt ℝ ⊤ (inverseChart g) E :=
  (decode n).toContinuousLinearMap.contDiff.contDiffAt.comp E
    ((backward_contDiffAt _ hE).comp E (congruence_contDiff g⁻¹).contDiffAt)

theorem chart_zero {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    chart g 0 = GramNormal.frameGram g := by
  simp [chart, parameter, Cayley.forward, congruence, GramNormal.frameGram]

theorem inverseChart_gram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    inverseChart g (GramNormal.frameGram g) = 0 := by
  rw [← chart_zero, inverseChart_chart]
  simp [parameter]

theorem expression_contDiff {n : ℕ} (l psi : Fin n → ℂ) :
    ContDiff ℝ ⊤ (fun E : Matrix (Fin n) (Fin n) ℂ => (expression l psi E).re) := by
  have he : ContDiff ℝ ⊤ (fun E : Matrix (Fin n) (Fin n) ℂ => expression l psi E) := by
    simp only [expression, Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.sub_apply]
    fun_prop
  exact Complex.reCLM.contDiff.comp he

noncomputable def value {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l psi : Fin n → ℂ) (X : realSkewSpace n) : ℝ := (expression l psi (chart g X)).re

theorem value_contDiffAt {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l psi : Fin n → ℂ) (X : realSkewSpace n) (hX : IsUnit (1-parameter X).det) :
    ContDiffAt ℝ ⊤ (value g l psi) X :=
  (expression_contDiff l psi).contDiffAt.comp X (chart_contDiffAt g X hX)

end KempfNess.EntropyChart
