import KempfNess.Energy
import KempfNess.GaugeEnergy
import KempfNess.MinimalOrbit
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The order of the gauge factors in the source log-convexity claim

Reference notes, Theorem 3.9 (pp. 6–7), assert convexity of
`t ↦ log K(P₀ exp(tH))` for every positive definite `P₀` and Hermitian `H`.
The explicit two-state SISO example below refutes that factor order. The
identity-basepoint exponential assertion is a separate inventory claim.
-/

namespace KempfNess.Nonconvexity

open Matrix
open scoped ComplexOrder

def system : KempfNess.Realization 2 1 1 :=
  ⟨!![1, 0; 0, -1], !![2; -2], !![1, -1]⟩

def direction : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

noncomputable def baseUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![2, 1; 1, 2]
  inv := !![2 / 3, -1 / 3; -1 / 3, 2 / 3]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def dilationUnit (a : ℂ) (ha : a ≠ 0) :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![a, 0; 0, a⁻¹]
  inv := !![a⁻¹, 0; 0, a]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha]

noncomputable def curve (t : ℝ) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  baseUnit * dilationUnit (Real.exp t) (by exact_mod_cast Real.exp_ne_zero t)

theorem base_posDef : (baseUnit : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  have heq : (baseUnit : Matrix (Fin 2) (Fin 2) ℂ) =
      1 + (!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ *
        (!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [baseUnit, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

theorem direction_isHermitian : direction.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [direction, Matrix.conjTranspose_apply]

theorem curve_eq_exponential (t : ℝ) :
    (curve t : Matrix (Fin 2) (Fin 2) ℂ) =
      (baseUnit : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ℂ ((t : ℂ) • direction) := by
  have hd : (t : ℂ) • direction = diagonal ![(t : ℂ), -(t : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [direction]
  have he : NormedSpace.exp ℂ ((t : ℂ) • direction) =
      !![(Real.exp t : ℂ), 0; 0, (Real.exp t : ℂ)⁻¹] := by
    rw [hd, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
        ← Complex.ofReal_neg, Real.exp_neg]
  simp only [curve, Units.val_mul, dilationUnit, he]

theorem curve_nat_log_two (k : ℕ) :
    curve ((k : ℝ) * Real.log 2) =
      baseUnit * dilationUnit ((2 : ℂ) ^ k) (pow_ne_zero _ (by norm_num)) := by
  apply Units.ext
  simp [curve, dilationUnit, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem energy_one_log_two :
    (KempfNess.Realization.gauge (curve (Real.log 2)) system).energy = 2353 / 36 := by
  rw [show curve (Real.log 2) =
      baseUnit * dilationUnit ((2 : ℂ) ^ 1) (pow_ne_zero _ (by norm_num)) from
    by simpa using curve_nat_log_two 1]
  norm_num [KempfNess.Realization.energy, KempfNess.Realization.frobenius,
    KempfNess.frobenius, KempfNess.Realization.gauge, KempfNess.Realization.conjugate,
    system, baseUnit, dilationUnit, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, map_div₀]

theorem energy_two_log_two :
    (KempfNess.Realization.gauge (curve (2 * Real.log 2)) system).energy = 44377 / 144 := by
  have heq := curve_nat_log_two 2
  norm_num only [Nat.cast_ofNat] at heq
  rw [heq]
  norm_num [KempfNess.Realization.energy, KempfNess.Realization.frobenius,
    KempfNess.frobenius, KempfNess.Realization.gauge, KempfNess.Realization.conjugate,
    system, baseUnit, dilationUnit, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, map_div₀]

theorem energy_three_log_two :
    (KempfNess.Realization.gauge (curve (3 * Real.log 2)) system).energy = 745273 / 576 := by
  have heq := curve_nat_log_two 3
  norm_num only [Nat.cast_ofNat] at heq
  rw [heq]
  norm_num [KempfNess.Realization.energy, KempfNess.Realization.frobenius,
    KempfNess.frobenius, KempfNess.Realization.gauge, KempfNess.Realization.conjugate,
    system, baseUnit, dilationUnit, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, map_div₀]

theorem system_controllable : system.Controllable := by
  apply top_unique
  intro x _
  have h0 : system.reachableColumn (0, 0) ∈
      Submodule.span ℂ (Set.range system.reachableColumn) :=
    Submodule.subset_span ⟨(0, 0), rfl⟩
  have h1 : system.reachableColumn (1, 0) ∈
      Submodule.span ℂ (Set.range system.reachableColumn) :=
    Submodule.subset_span ⟨(1, 0), rfl⟩
  have h := Submodule.add_mem _
    (Submodule.smul_mem _ ((x 0 - x 1) / 4) h0)
    (Submodule.smul_mem _ ((x 0 + x 1) / 4) h1)
  convert h using 1
  ext i
  fin_cases i <;>
    simp [KempfNess.Realization.reachableColumn, system] <;> ring

theorem system_observable : system.Observable := by
  intro x hx
  have h0 := congrFun (hx 0) 0
  have h1 := congrFun (hx 1) 0
  norm_num [system, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i
  fin_cases i
  · change x 0 = 0
    linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1
  · change x 1 = 0
    linear_combination -(1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1

theorem system_minimal : system.Minimal := ⟨system_controllable, system_observable⟩

theorem log_energy_strict_midpoint_reverse :
    (Real.log (KempfNess.Realization.gauge (curve (Real.log 2)) system).energy +
      Real.log (KempfNess.Realization.gauge (curve (3 * Real.log 2)) system).energy) / 2 <
      Real.log (KempfNess.Realization.gauge (curve (2 * Real.log 2)) system).energy := by
  rw [energy_one_log_two, energy_two_log_two, energy_three_log_two]
  have h := Real.log_lt_log
    (show (0 : ℝ) < (2353 / 36) * (745273 / 576) by norm_num)
    (show (2353 / 36 : ℝ) * (745273 / 576) < (44377 / 144) ^ 2 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem log_energy_not_convex :
    ¬ ConvexOn ℝ Set.univ (fun t : ℝ =>
      Real.log (KempfNess.Realization.gauge (curve t) system).energy) := by
  intro hc
  have hconv := hc.2
  have h := hconv (x := Real.log 2) (Set.mem_univ _)
    (y := 3 * Real.log 2) (Set.mem_univ _) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * Real.log 2 + 1 / 2 * (3 * Real.log 2) = 2 * Real.log 2 by ring] at h
  linarith [log_energy_strict_midpoint_reverse]

theorem curve_energy_pos (t : ℝ) :
    0 < (KempfNess.Realization.gauge (curve t) system).energy := by
  apply (KempfNess.Realization.energy_pos_iff _).mpr
  intro h
  have hm := KempfNess.Realization.minimal_gauge system system_minimal (curve t)
  rw [h] at hm
  exact KempfNess.Realization.zeroSystem_not_minimal (by norm_num) hm

theorem source_right_exponential_counterexample :
    ∃ (v : KempfNess.Realization 2 1 1) (P H : Matrix (Fin 2) (Fin 2) ℂ),
      v.Minimal ∧ P.PosDef ∧ H.IsHermitian ∧
      (∀ t : ℝ, 0 < v.matrixEnergy (P * NormedSpace.exp ℂ ((t : ℂ) • H))) ∧
      ¬ ConvexOn ℝ Set.univ (fun t : ℝ =>
        Real.log (v.matrixEnergy (P * NormedSpace.exp ℂ ((t : ℂ) • H)))) := by
  refine ⟨system, baseUnit, direction, system_minimal, base_posDef,
    direction_isHermitian, ?_, ?_⟩
  · intro t
    rw [← curve_eq_exponential, KempfNess.Realization.matrixEnergy_unit]
    exact curve_energy_pos t
  · simpa only [← curve_eq_exponential, KempfNess.Realization.matrixEnergy_unit]
      using log_energy_not_convex

noncomputable def polarSystem : KempfNess.Realization 2 1 1 :=
  KempfNess.Realization.gauge baseUnit⁻¹ system

noncomputable def polarCurve (t : ℝ) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  curve t * baseUnit

theorem polarSystem_minimal : polarSystem.Minimal :=
  KempfNess.Realization.minimal_gauge system system_minimal baseUnit⁻¹

theorem polarCurve_eq (t : ℝ) :
    (polarCurve t : Matrix (Fin 2) (Fin 2) ℂ) =
      (baseUnit : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ℂ ((t : ℂ) • direction) *
          (baseUnit : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [polarCurve, Units.val_mul, curve_eq_exponential]

theorem polarCurve_posDef (t : ℝ) :
    (polarCurve t : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  have hd : (dilationUnit (Real.exp t)
      (by exact_mod_cast Real.exp_ne_zero t) : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![(Real.exp t : ℂ), (Real.exp t : ℂ)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dilationUnit]
  have hpos : (dilationUnit (Real.exp t)
      (by exact_mod_cast Real.exp_ne_zero t) : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
    rw [hd]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · simpa using (RCLike.ofReal_pos (K := ℂ)).mpr (Real.exp_pos t)
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, ← Complex.ofReal_inv] using
        ((RCLike.ofReal_pos (K := ℂ)).mpr (inv_pos.mpr (Real.exp_pos t)))
  have hinj : Function.Injective (baseUnit : Matrix (Fin 2) (Fin 2) ℂ).mulVec := by
    intro x y h
    have hi := congrArg (fun z => (↑baseUnit⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using hi
  have h := hpos.conjTranspose_mul_mul_same hinj
  rw [base_posDef.isHermitian] at h
  exact h

theorem polarCurve_gauge (t : ℝ) :
    KempfNess.Realization.gauge (polarCurve t) polarSystem =
      KempfNess.Realization.gauge (curve t) system := by
  simp only [polarCurve, polarSystem, ← KempfNess.Realization.gauge_mul]
  simp

theorem source_polar_congruence_counterexample :
    ∃ (v : KempfNess.Realization 2 1 1) (P H : Matrix (Fin 2) (Fin 2) ℂ),
      v.Minimal ∧ P.PosDef ∧ H.IsHermitian ∧
      (∀ t : ℝ, (P * NormedSpace.exp ℂ ((t : ℂ) • H) * P).PosDef) ∧
      (∀ t : ℝ, 0 < v.matrixEnergy (P * NormedSpace.exp ℂ ((t : ℂ) • H) * P)) ∧
      ¬ ConvexOn ℝ Set.univ (fun t : ℝ =>
        Real.log (v.matrixEnergy (P * NormedSpace.exp ℂ ((t : ℂ) • H) * P))) := by
  refine ⟨polarSystem, baseUnit, direction, polarSystem_minimal, base_posDef,
    direction_isHermitian, ?_, ?_, ?_⟩
  · intro t
    rw [← polarCurve_eq]
    exact polarCurve_posDef t
  · intro t
    rw [← polarCurve_eq, KempfNess.Realization.matrixEnergy_unit, polarCurve_gauge]
    exact curve_energy_pos t
  · simpa only [← polarCurve_eq, KempfNess.Realization.matrixEnergy_unit, polarCurve_gauge]
      using log_energy_not_convex

end KempfNess.Nonconvexity
