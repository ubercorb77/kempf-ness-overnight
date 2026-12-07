import KempfNess.ProfileGauge
import KempfNess.PositiveGram
import Mathlib.Topology.ContinuousMap.Basic

/-!
The free residual torus action and its actual topological quotient in effective Gram coordinates.
-/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

abbrev PositiveGram (n : ℕ) :=
  {G : HermitianMatrix n // (G : Matrix (Fin n) (Fin n) ℂ).PosDef}

abbrev ComplexTorus (n : ℕ) := {t : Fin n → ℂ // ∀ i, t i ≠ 0}

abbrev ProfilePoint (n : ℕ) := PositiveGram n × ComplexTorus n

noncomputable def torusOne (n : ℕ) : ComplexTorus n := ⟨fun _ => 1, fun _ => one_ne_zero⟩

noncomputable def torusMul {n : ℕ} (t d : ComplexTorus n) : ComplexTorus n :=
  ⟨fun i => t.val i * d.val i, fun i => mul_ne_zero (t.property i) (d.property i)⟩

noncomputable def torusInv {n : ℕ} (t : ComplexTorus n) : ComplexTorus n :=
  ⟨fun i => (t.val i)⁻¹, fun i => inv_ne_zero (t.property i)⟩

theorem torusMul_assoc {n : ℕ} (s t d : ComplexTorus n) :
    torusMul (torusMul s t) d = torusMul s (torusMul t d) := by
  apply Subtype.ext
  funext i
  exact mul_assoc _ _ _

theorem torusMul_one {n : ℕ} (t : ComplexTorus n) : torusMul t (torusOne n) = t := by
  apply Subtype.ext
  funext i
  exact mul_one _

theorem torusOne_mul {n : ℕ} (t : ComplexTorus n) : torusMul (torusOne n) t = t := by
  apply Subtype.ext
  funext i
  exact one_mul _

theorem torusMul_inv {n : ℕ} (t : ComplexTorus n) : torusMul t (torusInv t) = torusOne n := by
  apply Subtype.ext
  funext i
  exact mul_inv_cancel₀ (t.property i)

theorem torusInv_mul {n : ℕ} (t : ComplexTorus n) : torusMul (torusInv t) t = torusOne n := by
  apply Subtype.ext
  funext i
  exact inv_mul_cancel₀ (t.property i)

theorem scalingUnit_torusMul {n : ℕ} (t d : ComplexTorus n) :
    scalingUnit (torusMul t d).val (torusMul t d).property =
      scalingUnit t.val t.property * scalingUnit d.val d.property := by
  apply Units.ext
  exact (Matrix.diagonal_mul_diagonal _ _).symm

theorem scalingUnit_torusOne (n : ℕ) :
    scalingUnit (torusOne n).val (torusOne n).property = 1 := by
  apply Units.ext
  exact Matrix.diagonal_one

theorem scalingUnit_torusInv {n : ℕ} (t : ComplexTorus n) :
    scalingUnit (torusInv t).val (torusInv t).property = (scalingUnit t.val t.property)⁻¹ := by
  apply Units.ext
  rfl

noncomputable def positiveCongruence {n : ℕ} (G : PositiveGram n)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : PositiveGram n :=
  let M := (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (G.val : Matrix (Fin n) (Fin n) ℂ) *
    (g : Matrix (Fin n) (Fin n) ℂ)
  let hM : M.PosDef := G.property.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit)
  ⟨⟨M, hM.isHermitian⟩, hM⟩

theorem positiveCongruence_one {n : ℕ} (G : PositiveGram n) :
    positiveCongruence G 1 = G := by
  apply Subtype.ext
  apply Subtype.ext
  simp [positiveCongruence]

theorem positiveCongruence_comp {n : ℕ} (G : PositiveGram n)
    (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    positiveCongruence (positiveCongruence G g) h = positiveCongruence G (g * h) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [positiveCongruence, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

noncomputable def residualAction {n : ℕ} (d : ComplexTorus n) (x : ProfilePoint n) : ProfilePoint n :=
  (positiveCongruence x.1 (scalingUnit d.val d.property), torusMul x.2 d)

theorem residualAction_one {n : ℕ} (x : ProfilePoint n) : residualAction (torusOne n) x = x := by
  simp only [residualAction, scalingUnit_torusOne, positiveCongruence_one, torusMul_one]

theorem residualAction_comp {n : ℕ} (d e : ComplexTorus n) (x : ProfilePoint n) :
    residualAction e (residualAction d x) = residualAction (torusMul d e) x := by
  simp only [residualAction, positiveCongruence_comp, scalingUnit_torusMul, torusMul_assoc]

theorem residualAction_free {n : ℕ} (d : ComplexTorus n) (x : ProfilePoint n)
    (h : residualAction d x = x) : d = torusOne n := by
  have ht := congrArg (fun y : ProfilePoint n => y.2.val) h
  apply Subtype.ext
  funext i
  have hi := congrFun ht i
  change x.2.val i * d.val i = x.2.val i at hi
  exact (mul_left_cancel₀ (x.2.property i) (hi.trans (mul_one _).symm))

noncomputable def effectiveGram {n : ℕ} (x : ProfilePoint n) : PositiveGram n :=
  positiveCongruence x.1 (scalingUnit x.2.val x.2.property)⁻¹

noncomputable def profileSection {n : ℕ} (G : PositiveGram n) : ProfilePoint n := (G, torusOne n)

theorem effectiveGram_section {n : ℕ} (G : PositiveGram n) : effectiveGram (profileSection G) = G := by
  simp only [effectiveGram, profileSection, scalingUnit_torusOne, inv_one, positiveCongruence_one]

theorem residualAction_normal_form {n : ℕ} (x : ProfilePoint n) :
    residualAction x.2 (profileSection (effectiveGram x)) = x := by
  simp only [residualAction, profileSection, effectiveGram, positiveCongruence_comp,
    inv_mul_cancel, positiveCongruence_one, torusOne_mul]

theorem effectiveGram_residualAction {n : ℕ} (d : ComplexTorus n) (x : ProfilePoint n) :
    effectiveGram (residualAction d x) = effectiveGram x := by
  simp only [effectiveGram, residualAction, positiveCongruence_comp,
    scalingUnit_torusMul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

theorem effectiveGram_eq_iff_orbit {n : ℕ} (x y : ProfilePoint n) :
    effectiveGram x = effectiveGram y ↔ ∃ d : ComplexTorus n, residualAction d x = y := by
  constructor
  · intro h
    refine ⟨torusMul (torusInv x.2) y.2, ?_⟩
    calc
      residualAction (torusMul (torusInv x.2) y.2) x =
          residualAction y.2 (residualAction (torusInv x.2) x) :=
        (residualAction_comp _ _ _).symm
      _ = residualAction y.2 (profileSection (effectiveGram x)) := by
        congr 1
        apply Prod.ext
        · simp only [residualAction, effectiveGram, profileSection, scalingUnit_torusInv]
        · exact torusMul_inv x.2
      _ = y := by rw [h, residualAction_normal_form]
  · rintro ⟨d, rfl⟩
    exact (effectiveGram_residualAction d x).symm

def residualSetoid (n : ℕ) : Setoid (ProfilePoint n) := Setoid.ker (@effectiveGram n)

theorem residualSetoid_iff {n : ℕ} (x y : ProfilePoint n) :
    (residualSetoid n).r x y ↔ ∃ d : ComplexTorus n, residualAction d x = y :=
  effectiveGram_eq_iff_orbit x y




open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

theorem effectiveGram_continuous (n : ℕ) : Continuous (@effectiveGram n) := by
  have ht : Continuous (fun x : ProfilePoint n => fun i => (x.2.val i)⁻¹) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).inv₀
      (fun x => x.2.property i)
  have hd := ht.matrix_diagonal
  have hG : Continuous (fun x : ProfilePoint n =>
      (x.1.val : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (hd.matrix_conjTranspose.matrix_mul hG).matrix_mul hd

theorem profileSection_continuous (n : ℕ) : Continuous (@profileSection n) :=
  continuous_id.prodMk continuous_const

noncomputable def profileTrivialization (n : ℕ) : ProfilePoint n ≃ₜ ProfilePoint n where
  toFun x := (effectiveGram x, x.2)
  invFun x := (positiveCongruence x.1 (scalingUnit x.2.val x.2.property), x.2)
  left_inv x := by
    apply Prod.ext
    · simp only [effectiveGram, positiveCongruence_comp, inv_mul_cancel, positiveCongruence_one]
    · rfl
  right_inv x := by
    apply Prod.ext
    · simp only [effectiveGram, positiveCongruence_comp, mul_inv_cancel, positiveCongruence_one]
    · rfl
  continuous_toFun := (effectiveGram_continuous n).prodMk continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk _ continuous_snd
    have hd : Continuous (fun x : ProfilePoint n => Matrix.diagonal x.2.val) :=
      (continuous_subtype_val.comp continuous_snd).matrix_diagonal
    have hG : Continuous (fun x : ProfilePoint n =>
        (x.1.val : Matrix (Fin n) (Fin n) ℂ)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (hd.matrix_conjTranspose.matrix_mul hG).matrix_mul hd

noncomputable def residualQuotientHomeomorph (n : ℕ) :
    Quotient (residualSetoid n) ≃ₜ PositiveGram n :=
  Function.RightInverse.homeomorph
    (f := ⟨effectiveGram, effectiveGram_continuous n⟩)
    (f' := ⟨profileSection, profileSection_continuous n⟩) effectiveGram_section

theorem residualQuotientHomeomorph_mk {n : ℕ} (x : ProfilePoint n) :
    residualQuotientHomeomorph n (Quotient.mk (residualSetoid n) x) = effectiveGram x := rfl

end KempfNess.Master
