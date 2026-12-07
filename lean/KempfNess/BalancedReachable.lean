import KempfNess.BalancedInvariantProjection
import KempfNess.RealizationHankel
import KempfNess.DualMinimality
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Native reachable projection, balanced reachability duality and exact unobservable complement. -/

namespace KempfNess.Realization

open Matrix

noncomputable def subspaceProjection {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.toEuclideanLin.symm K.starProjection.toLinearMap

theorem subspaceProjection_toEuclideanLin {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    Matrix.toEuclideanLin (subspaceProjection K) = K.starProjection.toLinearMap := by
  simp only [subspaceProjection, LinearEquiv.apply_symm_apply]

theorem toEuclideanLin_matrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.toEuclideanLin (A * B) =
      (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  apply LinearMap.ext
  intro x
  change WithLp.toLp 2 ((A * B) *ᵥ WithLp.ofLp x) =
    WithLp.toLp 2 (A *ᵥ (B *ᵥ WithLp.ofLp x))
  rw [Matrix.mulVec_mulVec]

theorem subspaceProjection_hermitian {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (subspaceProjection K).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymmetric, subspaceProjection_toEuclideanLin]
  exact K.starProjection_isSymmetric

theorem subspaceProjection_idempotent {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceProjection K * subspaceProjection K = subspaceProjection K := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_matrix_mul, subspaceProjection_toEuclideanLin]
  apply LinearMap.ext
  intro x
  exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)

theorem subspaceProjection_invariant {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ x ∈ K, Matrix.toEuclideanLin A x ∈ K) :
    A * subspaceProjection K = subspaceProjection K * A * subspaceProjection K := by
  apply Matrix.toEuclideanLin.injective
  simp only [toEuclideanLin_matrix_mul, subspaceProjection_toEuclideanLin]
  apply LinearMap.ext
  intro x
  exact (K.starProjection_eq_self_iff.mpr (hA _ (K.starProjection_apply_mem x))).symm

theorem subspaceProjection_input {n m : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (B : Matrix (Fin n) (Fin m) ℂ)
    (hB : ∀ j, WithLp.toLp 2 (B.col j) ∈ K) :
    subspaceProjection K * B = B := by
  ext i j
  have h := K.starProjection_eq_self_iff.mpr (hB j)
  change K.starProjection.toLinearMap (WithLp.toLp 2 (B.col j)) = _ at h
  rw [← subspaceProjection_toEuclideanLin] at h
  exact congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i) h

noncomputable def euclideanReachable {n m p : ℕ} (v : KempfNess.Realization n m p) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  Submodule.span ℂ (Set.range (fun index => WithLp.toLp 2 (v.reachableColumn index)))

theorem reachable_mem_euclideanReachable {n m p : ℕ} (v : KempfNess.Realization n m p)
    (index : ℕ × Fin m) : WithLp.toLp 2 (v.reachableColumn index) ∈ v.euclideanReachable :=
  Submodule.subset_span ⟨index, rfl⟩

theorem euclideanReachable_invariant {n m p : ℕ} (v : KempfNess.Realization n m p)
    (x : EuclideanSpace ℂ (Fin n)) (hx : x ∈ v.euclideanReachable) :
    Matrix.toEuclideanLin v.A x ∈ v.euclideanReachable := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨index, rfl⟩ := hx
    rw [Matrix.toEuclideanLin_apply_piLp_toLp, state_reachable_succ]
    exact reachable_mem_euclideanReachable v _
  | zero => simpa only [map_zero] using v.euclideanReachable.zero_mem
  | add x y hx hy hx' hy' =>
    simpa only [map_add] using v.euclideanReachable.add_mem hx' hy'
  | smul a x hx hx' =>
    simpa only [map_smul] using v.euclideanReachable.smul_mem a hx'

theorem input_mem_euclideanReachable {n m p : ℕ} (v : KempfNess.Realization n m p)
    (j : Fin m) : WithLp.toLp 2 (v.B.col j) ∈ v.euclideanReachable := by
  simpa only [reachableColumn, pow_zero, Matrix.one_mul] using
    reachable_mem_euclideanReachable v (0, j)

theorem balanced_reachable_projection_reduces {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    subspaceProjection v.euclideanReachable * v.A = v.A * subspaceProjection v.euclideanReachable ∧
      v.C * subspaceProjection v.euclideanReachable = v.C := by
  exact balanced_orthogonal_input_projection_reduces v hv _
    (subspaceProjection_hermitian _) (subspaceProjection_idempotent _)
    (subspaceProjection_invariant _ _ (euclideanReachable_invariant v))
    (subspaceProjection_input _ _ (input_mem_euclideanReachable v))

theorem balanced_reachable_complement_normal {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    let Q := 1 - subspaceProjection v.euclideanReachable
    Q * v.B = 0 ∧ v.C * Q = 0 ∧
      (Q * v.A * Q) * (Q * v.A * Q)ᴴ = (Q * v.A * Q)ᴴ * (Q * v.A * Q) := by
  exact balanced_input_complement_normal v hv _
    (subspaceProjection_hermitian _) (subspaceProjection_idempotent _)
    (subspaceProjection_invariant _ _ (euclideanReachable_invariant v))
    (subspaceProjection_input _ _ (input_mem_euclideanReachable v))

theorem euclideanReachable_eq_map {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.euclideanReachable = (Submodule.span ℂ (Set.range v.reachableColumn)).map
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem euclideanReachable_eq_top_iff {n m p : ℕ} (v : KempfNess.Realization n m p) :
    v.euclideanReachable = ⊤ ↔ v.Controllable := by
  let e : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap
  have hr : LinearMap.range e = ⊤ := LinearMap.range_eq_top.mpr
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.surjective
  have hk : LinearMap.ker e = ⊥ := LinearMap.ker_eq_bot.mpr
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.injective
  rw [euclideanReachable_eq_map]
  change (Submodule.span ℂ (Set.range v.reachableColumn)).map e = ⊤ ↔ _
  rw [LinearMap.map_eq_top_iff (f := e) hr, hk, sup_bot_eq]
  rfl

theorem euclideanReachable_le_of_projection_fixes {n m p : ℕ}
    (v : KempfNess.Realization n m p) (K : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hA : subspaceProjection K * v.A = v.A * subspaceProjection K)
    (hB : subspaceProjection K * v.B = v.B) : v.euclideanReachable ≤ K := by
  apply Submodule.span_le.mpr
  rintro x ⟨index, rfl⟩
  apply K.starProjection_eq_self_iff.mp
  change K.starProjection.toLinearMap (WithLp.toLp 2 (v.reachableColumn index)) = _
  rw [← subspaceProjection_toEuclideanLin, Matrix.toEuclideanLin_apply_piLp_toLp,
    fixes_reachableColumn v _ hA hB]

theorem balanced_dual_reachable_le {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.dual.euclideanReachable ≤ v.euclideanReachable := by
  obtain ⟨ha, hc⟩ := balanced_reachable_projection_reduces v hv
  apply euclideanReachable_le_of_projection_fixes
  · simpa only [dual, Matrix.conjTranspose_mul, (subspaceProjection_hermitian _).eq] using
      (congrArg Matrix.conjTranspose ha).symm
  · simpa only [dual, Matrix.conjTranspose_mul, (subspaceProjection_hermitian _).eq] using
      congrArg Matrix.conjTranspose hc

theorem balanced_reachable_eq_dual_reachable {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.euclideanReachable = v.dual.euclideanReachable := by
  have hd : v.dual.MomentZero := by
    unfold MomentZero at hv ⊢
    rw [moment_dual, hv, neg_zero]
  exact le_antisymm (by simpa only [dual_dual] using balanced_dual_reachable_le v.dual hd)
    (balanced_dual_reachable_le v hv)

theorem balanced_controllable_iff_observable {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) : v.Controllable ↔ v.Observable := by
  rw [← dual_controllable_iff_observable, ← euclideanReachable_eq_top_iff,
    ← euclideanReachable_eq_top_iff, balanced_reachable_eq_dual_reachable v hv]

theorem reachable_orthogonal_iff_dual_observation_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (x : Fin n → ℂ) :
    WithLp.toLp 2 x ∈ v.euclideanReachableᗮ ↔
      ∀ k : ℕ, (v.dual.C * v.dual.A ^ k) *ᵥ x = 0 := by
  constructor
  · intro hx k
    ext j
    have h := Submodule.inner_left_of_mem_orthogonal
      (reachable_mem_euclideanReachable v (k, j)) hx
    change v.reachableColumn (k, j) ⬝ᵥ star x = 0 at h
    rw [dual_observability_pairing] at h
    exact star_eq_zero.mp h
  · intro hx
    apply (v.euclideanReachable.mem_orthogonal' _).mpr
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨index, rfl⟩ := hy
      change v.reachableColumn index ⬝ᵥ star x = 0
      rw [dual_observability_pairing, hx]
      simp
    | zero => simp
    | add y z hy hz hy' hz' => simp only [inner_add_right, hy', hz', add_zero]
    | smul a y hy hy' => simp only [inner_smul_right, hy', mul_zero]

theorem balanced_reachable_orthogonal_iff_observation_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) (x : Fin n → ℂ) :
    WithLp.toLp 2 x ∈ v.euclideanReachableᗮ ↔
      ∀ k : ℕ, (v.C * v.A ^ k) *ᵥ x = 0 := by
  rw [balanced_reachable_eq_dual_reachable v hv]
  simpa only [dual_dual] using reachable_orthogonal_iff_dual_observation_zero v.dual x

theorem balanced_observation_injective_on_reachable {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) (x : Fin n → ℂ)
    (hx : WithLp.toLp 2 x ∈ v.euclideanReachable)
    (hz : ∀ k : ℕ, (v.C * v.A ^ k) *ᵥ x = 0) : x = 0 := by
  have ho := (balanced_reachable_orthogonal_iff_observation_zero v hv x).mpr hz
  have he := Submodule.inner_right_of_mem_orthogonal hx ho
  have hx0 : WithLp.toLp 2 x = 0 := inner_self_eq_zero.mp he
  exact congrArg WithLp.ofLp hx0

end KempfNess.Realization
