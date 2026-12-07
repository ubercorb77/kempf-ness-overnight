import KempfNess.MinimalFiber
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The shift on the native Hankel-column span constructs a minimal realization of the exact rank. -/

namespace KempfNess.HankelRealization

open Matrix

noncomputable def column {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (j : ℕ × Fin m) : ℕ → Fin p → ℂ := fun k a => h (k + j.1) a j.2

noncomputable def stateSpace {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    Submodule ℂ (ℕ → Fin p → ℂ) := Submodule.span ℂ (Set.range (column h))

noncomputable def columnState {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (j : ℕ × Fin m) : stateSpace h :=
  ⟨column h j, Submodule.subset_span ⟨j, rfl⟩⟩

def streamShift (p : ℕ) : Module.End ℂ (ℕ → Fin p → ℂ) where
  toFun x := fun k => x (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem streamShift_column {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (j : ℕ × Fin m) : streamShift p (column h j) = column h (j.1 + 1, j.2) := by
  funext k a
  simp only [streamShift, LinearMap.coe_mk, AddHom.coe_mk, column]
  congr 1
  omega

theorem stateSpace_shift_mem {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (x : ℕ → Fin p → ℂ) (hx : x ∈ stateSpace h) : streamShift p x ∈ stateSpace h := by
  have hs : stateSpace h ≤ (stateSpace h).comap (streamShift p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change streamShift p (column h j) ∈ stateSpace h
    rw [streamShift_column]
    exact Submodule.subset_span ⟨(j.1 + 1, j.2), rfl⟩
  exact hs hx

noncomputable def stateShift {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    Module.End ℂ (stateSpace h) where
  toFun x := ⟨streamShift p x.val, stateSpace_shift_mem h x.val x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def output {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    stateSpace h →ₗ[ℂ] (Fin p → ℂ) where
  toFun x := x.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stateSpace_span_columns {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    Submodule.span ℂ (Set.range (columnState h)) = ⊤ := by
  apply Submodule.map_injective_of_injective (stateSpace h).injective_subtype
  rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
  rfl

theorem stateShift_pow_apply {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (k : ℕ) (x : stateSpace h) (t : ℕ) :
    ((stateShift h ^ k) x).val t = x.val (t + k) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((stateShift h ^ k) x).val (t + 1) = _
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 k]

theorem stateShift_pow_column {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (k : ℕ) (j : ℕ × Fin m) :
    (stateShift h ^ k) (columnState h j) = columnState h (j.1 + k, j.2) := by
  apply Subtype.ext
  funext t a
  rw [stateShift_pow_apply]
  change h (t + k + j.1) a j.2 = h (t + (j.1 + k)) a j.2
  congr 1
  omega

noncomputable def realization {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) : Realization n m p where
  A := LinearMap.toMatrix' (e.toLinearMap.comp ((stateShift h).comp e.symm.toLinearMap))
  B := fun i b => e (columnState h (0, b)) i
  C := LinearMap.toMatrix' ((output h).comp e.symm.toLinearMap)

theorem realization_state {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) (x : stateSpace h) :
    (realization h e).A *ᵥ e x = e (stateShift h x) := by
  simp only [realization, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem realization_output {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) (x : stateSpace h) :
    (realization h e).C *ᵥ e x = x.val 0 := by
  simp only [realization, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem realization_state_power {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) (k : ℕ) (x : stateSpace h) :
    (realization h e).A ^ k *ᵥ e x = e ((stateShift h ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, realization_state,
      pow_succ', Module.End.mul_apply]

theorem realization_observation {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) (k : ℕ) (x : stateSpace h) :
    ((realization h e).C * (realization h e).A ^ k) *ᵥ e x = x.val k := by
  rw [← Matrix.mulVec_mulVec, realization_state_power, realization_output,
    stateShift_pow_apply, zero_add]

theorem realization_reachable {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) (j : ℕ × Fin m) :
    (realization h e).reachableColumn j = e (columnState h j) := by
  change (realization h e).A ^ j.1 *ᵥ e (columnState h (0, j.2)) = _
  rw [realization_state_power, stateShift_pow_column, zero_add]

theorem realization_controllable {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) : (realization h e).Controllable := by
  change Submodule.span ℂ (Set.range (realization h e).reachableColumn) = ⊤
  have he : (realization h e).reachableColumn = e.toLinearMap ∘ columnState h :=
    funext (realization_reachable h e)
  rw [he, Set.range_comp, ← Submodule.map_span, stateSpace_span_columns, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

theorem realization_observable {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) : (realization h e).Observable := by
  intro y hy
  apply e.symm.injective
  rw [map_zero]
  apply Subtype.ext
  funext k a
  have hk := realization_observation h e k (e.symm y)
  rw [e.apply_symm_apply, hy k] at hk
  exact congrFun hk.symm a

theorem realization_minimal {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) : (realization h e).Minimal :=
  ⟨realization_controllable h e, realization_observable h e⟩

theorem realization_markov {n m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ)) : (realization h e).markov = h := by
  funext k
  ext a b
  change (((realization h e).C * (realization h e).A ^ k) *ᵥ
    e (columnState h (0, b))) a = h k a b
  rw [realization_observation]
  simp only [columnState, column, add_zero]

theorem exists_minimal_of_finite_state {m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ) [FiniteDimensional ℂ (stateSpace h)] :
    ∃ v : Realization (Module.finrank ℂ (stateSpace h)) m p, v.Minimal ∧ v.markov = h := by
  let e : stateSpace h ≃ₗ[ℂ] (Fin (Module.finrank ℂ (stateSpace h)) → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
  exact ⟨realization h e, realization_minimal h e, realization_markov h e⟩

theorem stateSpace_eq_hankelRange {n m p : ℕ} (v : Realization n m p) :
    stateSpace v.markov = LinearMap.range v.hankelMap := by
  have he : Finsupp.linearCombination ℂ (column v.markov) = v.hankelMap := by
    apply Finsupp.lhom_ext
    intro j z
    ext k a
    simp only [Finsupp.linearCombination_single, Realization.hankelMap,
      LinearMap.comp_apply, Realization.reachMap_single, map_smul,
      Pi.smul_apply, smul_eq_mul, Realization.observe_reachable, Matrix.col_apply]
    rfl
  rw [← he, Finsupp.range_linearCombination]
  rfl

theorem stateSpace_finite_of_minimal {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) : FiniteDimensional ℂ (stateSpace v.markov) := by
  rw [stateSpace_eq_hankelRange, Realization.hankelMap_range_of_controllable v hv.1]
  infer_instance

theorem stateSpace_finrank_of_minimal {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) : Module.finrank ℂ (stateSpace v.markov) = n := by
  rw [stateSpace_eq_hankelRange]
  exact Realization.hankelMap_finrank_of_minimal v hv

theorem stateSpace_le_observationRange {n m p : ℕ} (v : Realization n m p) :
    stateSpace v.markov ≤ LinearMap.range v.observeMap := by
  rw [stateSpace_eq_hankelRange]
  exact LinearMap.range_comp_le_range v.reachMap v.observeMap

theorem stateSpace_finite {n m p : ℕ} (v : Realization n m p) :
    FiniteDimensional ℂ (stateSpace v.markov) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (stateSpace_le_observationRange v))
    (Submodule.inclusion_injective _)

theorem stateSpace_finrank_le {n m p : ℕ} (v : Realization n m p) :
    Module.finrank ℂ (stateSpace v.markov) ≤ n := by
  calc
    _ ≤ Module.finrank ℂ (LinearMap.range v.observeMap) :=
      Submodule.finrank_mono (stateSpace_le_observationRange v)
    _ ≤ Module.finrank ℂ (Fin n → ℂ) := LinearMap.finrank_range_le v.observeMap
    _ = n := Module.finrank_fin_fun ℂ

theorem exists_minimal_of_state_finrank {n m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ) [FiniteDimensional ℂ (stateSpace h)]
    (hn : Module.finrank ℂ (stateSpace h) = n) :
    ∃ v : Realization n m p, v.Minimal ∧ v.markov = h := by
  let e : stateSpace h ≃ₗ[ℂ] (Fin n → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hn])
  exact ⟨realization h e, realization_minimal h e, realization_markov h e⟩

theorem finite_state_iff_exists_realization {m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ) :
    FiniteDimensional ℂ (stateSpace h) ↔ ∃ n, ∃ v : Realization n m p, v.markov = h := by
  constructor
  · intro hf
    letI := hf
    obtain ⟨v, _, hv⟩ := exists_minimal_of_finite_state h
    exact ⟨_, v, hv⟩
  · rintro ⟨n, v, hv⟩
    rw [← hv]
    exact stateSpace_finite v

theorem minimal_iff_state_finrank {n m p : ℕ} (v : Realization n m p) :
    v.Minimal ↔ Module.finrank ℂ (stateSpace v.markov) = n := by
  constructor
  · exact stateSpace_finrank_of_minimal v
  · intro hn
    letI := stateSpace_finite v
    obtain ⟨w, hw, he⟩ := exists_minimal_of_state_finrank v.markov hn
    exact Realization.minimal_of_markov_eq w v hw (congrFun he)

end KempfNess.HankelRealization
