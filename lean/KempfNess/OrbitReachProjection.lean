import KempfNess.BalancedReachable
import KempfNess.ReachFrameGauge

/-! Fixed finite reachable projections and invariant products on actual orbit closures. -/

namespace KempfNess.Realization

open Matrix

theorem exists_reachMap_of_mem_euclideanReachable {n m p : ℕ}
    (v : KempfNess.Realization n m p) (x : Fin n → ℂ)
    (hx : WithLp.toLp 2 x ∈ v.euclideanReachable) :
    ∃ c : (ℕ × Fin m) →₀ ℂ, v.reachMap c = x := by
  rw [euclideanReachable_eq_map] at hx
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hx
  have hxy : y = x := congrArg WithLp.ofLp he
  change x ∈ LinearMap.range v.reachMap
  rw [reachMap, Finsupp.range_linearCombination]
  simpa only [hxy] using hy

theorem subspaceProjection_col_mem {n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (j : Fin n) :
    WithLp.toLp 2 ((subspaceProjection K).col j) ∈ K := by
  have h := K.starProjection_apply_mem (WithLp.toLp 2 (Pi.single j 1))
  change K.starProjection.toLinearMap (WithLp.toLp 2 (Pi.single j 1)) ∈ K at h
  rw [← subspaceProjection_toEuclideanLin, Matrix.toEuclideanLin_apply_piLp_toLp,
    Matrix.mulVec_single_one] at h
  exact h

theorem exists_reachFrame_projection {n m p : ℕ} (v : KempfNess.Realization n m p) :
    ∃ c : Fin n → (ℕ × Fin m) →₀ ℂ,
      v.reachFrame c = subspaceProjection v.euclideanReachable := by
  classical
  choose c hc using fun j : Fin n => exists_reachMap_of_mem_euclideanReachable v _
    (subspaceProjection_col_mem v.euclideanReachable j)
  refine ⟨c, ?_⟩
  ext i j
  exact congrFun (hc j) i

theorem balanced_exists_reachFrames_projection {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    ∃ (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ),
      v.reachFrame c = subspaceProjection v.euclideanReachable ∧
      v.dual.reachFrame d = subspaceProjection v.euclideanReachable := by
  obtain ⟨c, hc⟩ := exists_reachFrame_projection v
  obtain ⟨d, hd⟩ := exists_reachFrame_projection v.dual
  refine ⟨c, d, hc, ?_⟩
  rw [hd, ← balanced_reachable_eq_dual_reachable v hv]

noncomputable def pairedReachProjection {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    Matrix (Fin n) (Fin n) ℂ := v.reachFrame c * (v.dual.reachFrame d)ᴴ

theorem pairedReachProjection_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).pairedReachProjection c d = conjugate g (v.pairedReachProjection c d) := by
  simp only [pairedReachProjection, reachFrame_gauge, dual_gauge, Matrix.conjTranspose_mul,
    contragredient, Matrix.conjTranspose_conjTranspose, conjugate, Matrix.mul_assoc]

theorem dualReachFrame_continuous {n m p : ℕ} (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    Continuous (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).dual.reachFrame d) := by
  have hd : Continuous (fun x : Ambient n m p => (x.1ᴴ, x.2.2ᴴ, x.2.1ᴴ)) :=
    continuous_fst.matrix_conjTranspose.prodMk
      (continuous_snd.snd.matrix_conjTranspose.prodMk continuous_snd.fst.matrix_conjTranspose)
  have he : ∀ x : Ambient n m p, ((coordinateEquiv n m p).symm x).dual =
      (coordinateEquiv n p m).symm (x.1ᴴ, x.2.2ᴴ, x.2.1ᴴ) := fun _ => rfl
  simp_rw [he]
  exact (continuous_reachFrame_coordinates n p m d).comp hd

theorem pairedReachProjection_continuous {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    Continuous (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).pairedReachProjection c d) := by
  unfold pairedReachProjection
  exact (continuous_reachFrame_coordinates n m p c).matrix_mul
    (dualReachFrame_continuous (n := n) (m := m) (p := p) d).matrix_conjTranspose

theorem balanced_exists_pairedReachProjection {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    ∃ (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ),
      v.pairedReachProjection c d = subspaceProjection v.euclideanReachable := by
  obtain ⟨c, d, hc, hd⟩ := balanced_exists_reachFrames_projection v hv
  refine ⟨c, d, ?_⟩
  rw [pairedReachProjection, hc, hd, (subspaceProjection_hermitian _).eq,
    subspaceProjection_idempotent]

theorem pairedReachProjection_idempotent_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (hP : v.pairedReachProjection c d * v.pairedReachProjection c d = v.pairedReachProjection c d)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    w.pairedReachProjection c d * w.pairedReachProjection c d = w.pairedReachProjection c d := by
  let s : Set (Ambient n m p) := {x | let P := ((coordinateEquiv n m p).symm x).pairedReachProjection c d
    P * P = P}
  have hs : IsClosed s := isClosed_eq
    ((pairedReachProjection_continuous c d).matrix_mul (pairedReachProjection_continuous c d))
    (pairedReachProjection_continuous c d)
  have ho : v.orbitSet ⊆ s := by
    rintro x ⟨g, rfl⟩
    change (gauge g v).pairedReachProjection c d * (gauge g v).pairedReachProjection c d =
      (gauge g v).pairedReachProjection c d
    rw [pairedReachProjection_gauge, conjugate_mul, hP]
  change w.coordinates ∈ s
  exact (closure_minimal ho hs) hw

theorem pairedReachProjection_commutes_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (hA : v.pairedReachProjection c d * v.A = v.A * v.pairedReachProjection c d)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    w.pairedReachProjection c d * w.A = w.A * w.pairedReachProjection c d := by
  let s : Set (Ambient n m p) := {x |
    ((coordinateEquiv n m p).symm x).pairedReachProjection c d * x.1 =
      x.1 * ((coordinateEquiv n m p).symm x).pairedReachProjection c d}
  have hs : IsClosed s := isClosed_eq
    ((pairedReachProjection_continuous c d).matrix_mul continuous_fst)
    (continuous_fst.matrix_mul (pairedReachProjection_continuous c d))
  have ho : v.orbitSet ⊆ s := by
    rintro x ⟨g, rfl⟩
    change (gauge g v).pairedReachProjection c d * conjugate g v.A =
      conjugate g v.A * (gauge g v).pairedReachProjection c d
    rw [pairedReachProjection_gauge, conjugate_mul, conjugate_mul, hA]
  change w.coordinates ∈ s
  exact (closure_minimal ho hs) hw

theorem pairedReachProjection_input_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (hB : v.pairedReachProjection c d * v.B = v.B)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    w.pairedReachProjection c d * w.B = w.B := by
  let s : Set (Ambient n m p) := {x |
    ((coordinateEquiv n m p).symm x).pairedReachProjection c d * x.2.1 = x.2.1}
  have hs : IsClosed s := isClosed_eq
    ((pairedReachProjection_continuous c d).matrix_mul continuous_snd.fst) continuous_snd.fst
  have ho : v.orbitSet ⊆ s := by
    rintro x ⟨g, rfl⟩
    change (gauge g v).pairedReachProjection c d * ((g : Matrix (Fin n) (Fin n) ℂ) * v.B) =
      (g : Matrix (Fin n) (Fin n) ℂ) * v.B
    rw [pairedReachProjection_gauge, conjugate_mul_rectangular, hB]
  change w.coordinates ∈ s
  exact (closure_minimal ho hs) hw

theorem pairedReachProjection_output_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (hC : v.C * v.pairedReachProjection c d = v.C)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    w.C * w.pairedReachProjection c d = w.C := by
  let s : Set (Ambient n m p) := {x |
    x.2.2 * ((coordinateEquiv n m p).symm x).pairedReachProjection c d = x.2.2}
  have hs : IsClosed s := isClosed_eq
    (continuous_snd.snd.matrix_mul (pairedReachProjection_continuous c d)) continuous_snd.snd
  have ho : v.orbitSet ⊆ s := by
    rintro x ⟨g, rfl⟩
    change (v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) * (gauge g v).pairedReachProjection c d =
      v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    rw [pairedReachProjection_gauge, rectangular_mul_conjugate, hC]
  change w.coordinates ∈ s
  exact (closure_minimal ho hs) hw

theorem balanced_finite_projection_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    ∃ (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ),
      v.pairedReachProjection c d = subspaceProjection v.euclideanReachable ∧
      ∀ w : KempfNess.Realization n m p, w.coordinates ∈ closure v.orbitSet →
        w.pairedReachProjection c d * w.pairedReachProjection c d = w.pairedReachProjection c d ∧
        w.pairedReachProjection c d * w.A = w.A * w.pairedReachProjection c d ∧
        w.pairedReachProjection c d * w.B = w.B ∧ w.C * w.pairedReachProjection c d = w.C := by
  obtain ⟨c, d, hP⟩ := balanced_exists_pairedReachProjection v hv
  refine ⟨c, d, hP, ?_⟩
  intro w hw
  refine ⟨pairedReachProjection_idempotent_on_closure v c d ?_ w hw,
    pairedReachProjection_commutes_on_closure v c d ?_ w hw,
    pairedReachProjection_input_on_closure v c d ?_ w hw,
    pairedReachProjection_output_on_closure v c d ?_ w hw⟩
  · rw [hP, subspaceProjection_idempotent]
  · rw [hP]
    exact (balanced_reachable_projection_reduces v hv).1
  · rw [hP]
    exact subspaceProjection_input _ _ (input_mem_euclideanReachable v)
  · rw [hP]
    exact (balanced_reachable_projection_reduces v hv).2

noncomputable def pairedReachAnchor {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    Matrix (Fin n) (Fin n) ℂ := (v.dual.reachFrame d)ᴴ * v.reachFrame c

theorem pairedReachAnchor_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).pairedReachAnchor c d = v.pairedReachAnchor c d := by
  simp only [pairedReachAnchor, dual_gauge, reachFrame_gauge, Matrix.conjTranspose_mul,
    contragredient, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) (↑g : Matrix (Fin n) (Fin n) ℂ),
    Units.inv_mul, Matrix.one_mul]

theorem pairedReachAnchor_continuous {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    Continuous (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).pairedReachAnchor c d) :=
  (dualReachFrame_continuous (n := n) (m := m) (p := p) d).matrix_conjTranspose.matrix_mul
    (continuous_reachFrame_coordinates n m p c)

theorem pairedReachAnchor_constant_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    w.pairedReachAnchor c d = v.pairedReachAnchor c d := by
  let s : Set (Ambient n m p) := {x |
    ((coordinateEquiv n m p).symm x).pairedReachAnchor c d = v.pairedReachAnchor c d}
  have hs : IsClosed s := isClosed_eq (pairedReachAnchor_continuous c d) continuous_const
  have ho : v.orbitSet ⊆ s := by
    rintro x ⟨g, rfl⟩
    exact pairedReachAnchor_gauge v c d g
  change w.coordinates ∈ s
  exact (closure_minimal ho hs) hw

end KempfNess.Realization
