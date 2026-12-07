import KempfNess.SISOGramExponential
import KempfNess.GramTorus
import KempfNess.ProfileStationarity
import KempfNess.GeneralBalance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! An exact global torus minimum that fails the balanced Gram determinant identity. -/

namespace KempfNess.TorusDeterminant
open Matrix Realization GramNormal Master
open scoped Topology ComplexOrder

noncomputable def residues : Fin 2 → ℂ := fun _ => 8/5

noncomputable def system : Realization 2 1 1 := SISOGram.canonical ![1,2] residues

noncomputable def portSystem : Realization 2 1 1 := SISOGram.canonical (fun _ => 0) residues

noncomputable def gram : Matrix (Fin 2) (Fin 2) ℂ := frameGram GramTorus.eigenframe

theorem gram_entries : gram = !![1,3/5;3/5,1] := GramTorus.eigenframe_gram

theorem gram_posDef : gram.PosDef := gauge_gram_posDef GramTorus.eigenframe

theorem gram_normalized (i : Fin 2) : gram i i = 1 := by
  rw [gram_entries]
  fin_cases i <;> norm_num

theorem gram_inverse : gram⁻¹ = (!![25/16,-15/16;-15/16,25/16] : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [gram_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem residues_nonzero (i : Fin 2) : residues i ≠ 0 := by norm_num [residues]

theorem system_minimal : system.Minimal :=
  SISOGram.canonical_minimal _ _ GramTorus.witness_poles_distinct residues_nonzero

theorem system_transfer : system.rationalTransfer 0 0 =
    RatFunc.C (8/5) / (RatFunc.X - RatFunc.C 1) +
    RatFunc.C (8/5) / (RatFunc.X - RatFunc.C 2) := by
  rw [system, SISOGram.canonical_transfer]
  simp only [Fin.sum_univ_two, residues, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem gram_determinant : gram.det = (16/25 : ℂ) := by
  rw [gram_entries]
  norm_num [Matrix.det_fin_two]

theorem residue_norm_product : ((∏ i, ‖residues i‖ : ℝ) : ℂ) = 64/25 := by
  norm_num [residues, Fin.prod_univ_two, norm_div]

theorem determinant_ne_residue_product : gram.det ≠ ((∏ i, ‖residues i‖ : ℝ) : ℂ) := by
  rw [gram_determinant, residue_norm_product]
  norm_num

theorem source_torus_equations : torusBalance gram (system.B * system.Bᴴ)
    (system.Cᴴ * system.C) (fun _ => 1) := by
  unfold torusBalance
  rw [gram_inverse]
  intro i
  fin_cases i <;>
    norm_num [gram_entries, system, SISOGram.canonical,
      residues, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, map_ofNat]

theorem native_profile_stationary : fderiv ℝ (profileEnergy system gram) (fun _ => 1) = 0 :=
  (profileEnergy_stationary_iff_torus system gram gram_posDef.isHermitian
    (fun _ => 1) (fun _ => one_ne_zero)).mpr source_torus_equations

theorem port_gauge_balanced : (gauge GramTorus.eigenframe portSystem).MomentZero := by
  have ha : (gauge GramTorus.eigenframe portSystem).A = 0 := by
    change (GramTorus.eigenframe : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun _ => 0) * (↑GramTorus.eigenframe⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp
  have hb : (gauge GramTorus.eigenframe portSystem).B = (!![8/5;4/5] : Matrix (Fin 2) (Fin 1) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Realization.gauge, portSystem, SISOGram.canonical, GramTorus.eigenframe,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have hc : (gauge GramTorus.eigenframe portSystem).C = (!![8/5,4/5] : Matrix (Fin 1) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Realization.gauge, portSystem, SISOGram.canonical, residues, GramTorus.eigenframe,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  change (gauge GramTorus.eigenframe portSystem).moment = 0
  rw [Realization.moment, ha, hb, hc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, map_ofNat]

noncomputable def portTorusEnergy {n : ℕ} (r : Fin n → ℂ)
    (G : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) : ℝ :=
  Shear.gramEnergy (SISOGram.canonical (fun _ => 0) r) (GramTorus.diagonalCongruence G t)

theorem portTorusEnergy_formula {n : ℕ} (r : Fin n → ℂ)
    (G : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) :
    let H := GramTorus.diagonalCongruence G t
    portTorusEnergy r G t = ((∑ i, ∑ j, H i j) +
      ∑ i, ∑ j, r i * H⁻¹ i j * star (r j)).re := by
  dsimp only
  unfold portTorusEnergy
  rw [Master.gramEnergy_trace_form]
  have ha : (SISOGram.canonical (fun _ => 0) r).A = 0 := by
    ext i j
    simp [SISOGram.canonical, Matrix.diagonal]
  rw [ha]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.trace_zero, zero_add]
  apply congrArg Complex.re
  congr 1
  · simp [SISOGram.canonical, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp only [SISOGram.canonical, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_one]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem portTorusEnergy_actual_gauge (t : Fin 2 → ℂ) (ht : ∀ i, t i ≠ 0) :
    portTorusEnergy residues gram t =
      (gauge (GramTorus.eigenframe * SISOGram.diagonalUnit t ht) portSystem).energy := by
  rw [Shear.gramEnergy_gauge]
  change Shear.gramEnergy portSystem (GramTorus.diagonalCongruence gram t) =
    Shear.gramEnergy portSystem (frameGram (GramTorus.eigenframe * SISOGram.diagonalUnit t ht))
  rw [SISOGram.frameGram_right_congruence]
  rfl

theorem portTorusEnergy_at_one : portTorusEnergy residues gram (fun _ => 1) =
    (gauge GramTorus.eigenframe portSystem).energy := by
  rw [Shear.gramEnergy_gauge]
  change Shear.gramEnergy portSystem (GramTorus.diagonalCongruence gram (fun _ => 1)) =
    Shear.gramEnergy portSystem gram
  simp [GramTorus.diagonalCongruence, Matrix.diagonal_one]

theorem source_torus_global_minimum (t : Fin 2 → ℂ) (ht : ∀ i, t i ≠ 0) :
    portTorusEnergy residues gram (fun _ => 1) ≤ portTorusEnergy residues gram t := by
  let q := GramTorus.eigenframe * SISOGram.diagonalUnit t ht
  have he : gauge (q * GramTorus.eigenframe⁻¹) (gauge GramTorus.eigenframe portSystem) =
      gauge q portSystem := by
    rw [← gauge_mul]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hm := balanced_global_minimum (gauge GramTorus.eigenframe portSystem)
    port_gauge_balanced (q * GramTorus.eigenframe⁻¹)
  rw [he] at hm
  rw [portTorusEnergy_at_one, portTorusEnergy_actual_gauge t ht]
  exact hm

theorem source_torus_local_minimum :
    IsLocalMin (portTorusEnergy residues gram) (fun _ => 1) := by
  have ht : ∀ᶠ t : Fin 2 → ℂ in 𝓝 (fun _ => 1), ∀ i, t i ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually_ne one_ne_zero
  filter_upwards [ht] with t ht
  exact source_torus_global_minimum t ht

theorem source_torus_stationary :
    fderiv ℝ (portTorusEnergy residues gram) (fun _ => 1) = 0 :=
  source_torus_local_minimum.fderiv_eq_zero

def TorusDeterminantClaim : Prop :=
  ∀ (n : ℕ) (l r : Fin n → ℂ), Function.Injective l → (∀ i, r i ≠ 0) →
    ∀ G : Matrix (Fin n) (Fin n) ℂ, G.PosDef →
      torusBalance G ((SISOGram.canonical l r).B * (SISOGram.canonical l r).Bᴴ)
        ((SISOGram.canonical l r).Cᴴ * (SISOGram.canonical l r).C) (fun _ => 1) →
      G.det = ((∏ i, ‖r i‖ : ℝ) : ℂ)

theorem torus_determinant_claim_false : ¬ TorusDeterminantClaim := by
  intro h
  exact determinant_ne_residue_product
    (h 2 ![1,2] residues GramTorus.witness_poles_distinct residues_nonzero
      gram gram_posDef source_torus_equations)

theorem full_system_not_balanced : ¬ (gauge GramTorus.eigenframe system).MomentZero := by
  intro h
  apply determinant_ne_residue_product
  exact SISOGram.canonical_balancedGram_determinant ![1,2] residues
    GramTorus.witness_poles_distinct residues_nonzero gram ⟨GramTorus.eigenframe,rfl,h⟩

theorem native_profile_hasFDerivAt_zero :
    HasFDerivAt (profileEnergy system gram) (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (fun _ => (1 : ℂ)) := by
  let f := torusQuadratic (inputWeight gram (system.B * system.Bᴴ))
    (outputWeight gram (system.Cᴴ * system.C))
  have hf : DifferentiableAt ℝ f (fun _ => 1) :=
    (torusQuadratic_contDiffAt _ _ (fun _ => 1) (fun _ => one_ne_zero)).differentiableAt (by simp)
  have he : profileEnergy system gram = fun t =>
      (Matrix.trace (gram⁻¹ * system.Aᴴ * gram * system.A)).re + f t :=
    funext (profileEnergy_torusQuadratic system gram)
  have hd : DifferentiableAt ℝ (profileEnergy system gram) (fun _ => 1) := by
    rw [he]
    exact hf.const_add _
  have h := hd.hasFDerivAt
  rw [native_profile_stationary] at h
  exact h

theorem torus_minimum_counterexample :
    ∃ (l r : Fin 2 → ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ),
      Function.Injective l ∧ (∀ i, r i ≠ 0) ∧ (SISOGram.canonical l r).Minimal ∧
      G.PosDef ∧ (∀ i, G i i = 1) ∧
      HasFDerivAt (profileEnergy (SISOGram.canonical l r) G)
        (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (fun _ => (1 : ℂ)) ∧
      (∀ t : Fin 2 → ℂ, (∀ i, t i ≠ 0) →
        portTorusEnergy r G (fun _ => 1) ≤ portTorusEnergy r G t) ∧
      G.det ≠ ((∏ i, ‖r i‖ : ℝ) : ℂ) :=
  ⟨![1,2],residues,gram,GramTorus.witness_poles_distinct,residues_nonzero,
    system_minimal,gram_posDef,gram_normalized,native_profile_hasFDerivAt_zero,
    source_torus_global_minimum,determinant_ne_residue_product⟩

end KempfNess.TorusDeterminant

