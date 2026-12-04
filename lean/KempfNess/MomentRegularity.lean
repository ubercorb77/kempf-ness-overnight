import KempfNess.HorizontalProjection
import KempfNess.Calculus

/-!
# The full moment derivative and the regular-level linear decomposition

The moment map is smooth on the actual ambient product of matrices. Its real
Fréchet derivative has image exactly the Hermitian matrices at every
controllable point. At a balanced point, its kernel splits into the horizontal
kernel of `T*` and the tangent image of skew-Hermitian generators.

Construction of smooth level-set and quotient charts remains separate from
these analytic and linear statements.
-/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable def momentCoordinates {n m p : ℕ} (x : Ambient n m p) :
    Matrix (Fin n) (Fin n) ℂ := ((coordinateEquiv n m p).symm x).moment

theorem momentCoordinates_contDiff (n m p : ℕ) :
    ContDiff ℝ ⊤ (@momentCoordinates n m p) := by
  change ContDiff ℝ ⊤ (fun x : Ambient n m p =>
    x.1 * x.1ᴴ - x.1ᴴ * x.1 + x.2.1 * x.2.1ᴴ - x.2.2ᴴ * x.2.2)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.conjTranspose_apply]
  have hs : ContDiff ℝ ⊤ (star : ℂ → ℂ) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
  fun_prop

theorem moment_line_derivative {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    HasDerivAt (fun t : ℝ => momentCoordinates (v.coordinates + t • w.coordinates))
      (v.momentVariation w) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have h := moment_hasDerivAt_entry
    (fun t : ℝ => (coordinateEquiv n m p).symm (v.coordinates + t • w.coordinates)) w 0
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.A i j)).const_add (v.A i j))
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.B i j)).const_add (v.B i j))
    (fun i j => by simpa [coordinateEquiv, coordinates, Complex.real_smul] using
      (hc.mul_const (w.C i j)).const_add (v.C i j))
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [momentCoordinates, zero_smul, add_zero, Equiv.symm_apply_apply] using h i j

theorem moment_fderiv_apply {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    fderiv ℝ momentCoordinates v.coordinates w.coordinates = v.momentVariation w := by
  have hl : HasDerivAt (fun t : ℝ => v.coordinates + t • w.coordinates) w.coordinates 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w.coordinates).const_add v.coordinates
  have hd := ((momentCoordinates_contDiff n m p).differentiable (by simp) v.coordinates).hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h.unique (moment_line_derivative v w)

theorem momentVariation_hermitian {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    (v.momentVariation w)ᴴ = v.momentVariation w := by
  simp only [momentVariation, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]

theorem momentVariation_surjective_hermitian {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ = H) :
    ∃ w : KempfNess.Realization n m p, v.momentVariation w = H := by
  refine ⟨v.orbitTangent ((v.orbitOperatorEquiv hv).symm ((1 / 2 : ℂ) • H)), ?_⟩
  change v.orbitOperator _ + (v.orbitOperator _)ᴴ = H
  have hL : v.orbitOperator ((v.orbitOperatorEquiv hv).symm ((1 / 2 : ℂ) • H)) =
      (1 / 2 : ℂ) • H := (v.orbitOperatorEquiv hv).apply_symm_apply _
  rw [hL, Matrix.conjTranspose_smul, hH]
  simp only [star_div₀, star_one, star_ofNat, ← add_smul]
  norm_num

theorem moment_fderiv_range {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) :
    Set.range (fderiv ℝ momentCoordinates v.coordinates) =
      {H : Matrix (Fin n) (Fin n) ℂ | Hᴴ = H} := by
  ext H
  constructor
  · rintro ⟨x, rfl⟩
    let w := (coordinateEquiv n m p).symm x
    have hx : x = w.coordinates := (Equiv.apply_symm_apply (coordinateEquiv n m p) x).symm
    rw [hx, moment_fderiv_apply]
    exact momentVariation_hermitian v w
  · intro hH
    obtain ⟨w, hw⟩ := momentVariation_surjective_hermitian v hv H hH
    exact ⟨w.coordinates, (moment_fderiv_apply v w).trans hw⟩

theorem orbitOperator_inverse_conjTranspose {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) (hmu : v.MomentZero)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    ((v.orbitOperatorEquiv hv).symm Y)ᴴ = (v.orbitOperatorEquiv hv).symm Yᴴ := by
  apply orbitOperator_injective v hv
  rw [← orbitOperator_conjTranspose v hmu]
  have hY : v.orbitOperator ((v.orbitOperatorEquiv hv).symm Y) = Y :=
    (v.orbitOperatorEquiv hv).apply_symm_apply Y
  have hYH : v.orbitOperator ((v.orbitOperatorEquiv hv).symm Yᴴ) = Yᴴ :=
    (v.orbitOperatorEquiv hv).apply_symm_apply Yᴴ
  rw [hY, hYH]

theorem momentVariation_tangent_zero_iff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) (hmu : v.MomentZero)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    v.momentVariation (v.orbitTangent X) = 0 ↔ Xᴴ = -X := by
  have hform : v.momentVariation (v.orbitTangent X) = v.orbitOperator (X + Xᴴ) := by
    change v.orbitOperator X + (v.orbitOperator X)ᴴ = v.orbitOperatorLinearMap (X + Xᴴ)
    rw [map_add, orbitOperator_conjTranspose v hmu]
    rfl
  rw [hform]
  constructor
  · intro h
    exact eq_neg_of_add_eq_zero_right (orbitOperator_kernel_zero v hv _ h)
  · intro h
    rw [h, add_neg_cancel]
    exact v.orbitOperatorLinearMap.map_zero

theorem horizontalProjection_momentVariation_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (w : KempfNess.Realization n m p) :
    v.momentVariation (v.horizontalProjection hv w) = 0 := by
  rw [momentVariation, horizontalProjection_adjoint_zero, Matrix.conjTranspose_zero, zero_add]

theorem adjoint_zero_iff_level_kernel_orthogonal_skew {n m p : ℕ}
    (v w : KempfNess.Realization n m p) :
    v.orbitAdjoint w = 0 ↔
      fderiv ℝ momentCoordinates v.coordinates w.coordinates = 0 ∧
      ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X →
        ((v.orbitTangent X).frobenius w).re = 0 := by
  rw [moment_fderiv_apply]
  constructor
  · intro hw
    constructor
    · simp only [momentVariation, hw, Matrix.conjTranspose_zero, zero_add]
    · intro X _
      rw [orbitAdjoint_pairing, hw]
      simp [KempfNess.frobenius]
  · rintro ⟨hw, ho⟩
    have hs : (v.orbitAdjoint w)ᴴ = -(v.orbitAdjoint w) :=
      eq_neg_of_add_eq_zero_right hw
    have hnorm := ho (v.orbitAdjoint w) hs
    rw [orbitAdjoint_pairing] at hnorm
    exact (KempfNess.frobenius_self_re_eq_zero_iff _).mp hnorm

theorem level_kernel_generator_skewHermitian {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) (hmu : v.MomentZero)
    (w : KempfNess.Realization n m p) (hw : v.momentVariation w = 0) :
    ((v.orbitOperatorEquiv hv).symm (v.orbitAdjoint w))ᴴ =
      -((v.orbitOperatorEquiv hv).symm (v.orbitAdjoint w)) := by
  have hs : (v.orbitAdjoint w)ᴴ = -(v.orbitAdjoint w) :=
    eq_neg_of_add_eq_zero_right hw
  rw [orbitOperator_inverse_conjTranspose v hv hmu, hs, map_neg]

theorem moment_fderiv_kernel_decomposition {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) (hmu : v.MomentZero)
    (w : KempfNess.Realization n m p)
    (hw : fderiv ℝ momentCoordinates v.coordinates w.coordinates = 0) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X ∧
      w = (v.horizontalProjection hv w).add (v.orbitTangent X) ∧
      v.orbitAdjoint (v.horizontalProjection hv w) = 0 := by
  refine ⟨(v.orbitOperatorEquiv hv).symm (v.orbitAdjoint w), ?_, ?_,
    horizontalProjection_adjoint_zero v hv w⟩
  · exact level_kernel_generator_skewHermitian v hv hmu w ((moment_fderiv_apply v w) ▸ hw)
  · exact (horizontalProjection_decomposition v hv w).symm

end KempfNess.Realization
