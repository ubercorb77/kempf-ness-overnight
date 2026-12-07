import KempfNess.BrockettReduction

/-! Native velocities of complex special orthogonal curves and their complete exponential realization. -/

namespace KempfNess.Brockett

open Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator

/-- Criticality means zero native derivative along every differentiable curve
in the actual complex special orthogonal group through the given point. -/
def IsCritical {n : ℕ} (u v : Fin n → ℂ)
    (b E : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (c : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ),
    c 0 = E →
    (∀ᶠ z in 𝓝 0, c z ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) →
    (∀ i j, HasDerivAt (fun z => c z i j) (D i j) 0) →
    HasDerivAt (fun z => value u v b (c z)) 0 0

theorem complex_matrix_mul_hasDerivAt {n m p : ℕ}
    (A : ℂ → Matrix (Fin n) (Fin m) ℂ) (B : ℂ → Matrix (Fin m) (Fin p) ℂ)
    (D : Matrix (Fin n) (Fin m) ℂ) (F : Matrix (Fin m) (Fin p) ℂ) (t : ℂ)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) t)
    (hB : ∀ i j, HasDerivAt (fun z => B z i j) (F i j) t)
    (i : Fin n) (j : Fin p) :
    HasDerivAt (fun z => (A z * B z) i j) ((D * B t + A t * F) i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hA i k).mul (hB k j)))

theorem trace_transpose_mul_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : Matrix.trace (Mᵀ * Matrix.single i j 1) = M i j := by
  rw [linear_trace]
  simp [Matrix.single, ite_and]

theorem trace_symm_skew_zero {n : ℕ} (M X : Matrix (Fin n) (Fin n) ℂ)
    (hM : Mᵀ = M) (hX : Xᵀ = -X) : Matrix.trace (Mᵀ * X) = 0 := by
  rw [hM]
  have h : Matrix.trace (M * X) = -Matrix.trace (M * X) := by
    calc
      Matrix.trace (M * X) = Matrix.trace ((M * X)ᵀ) := (Matrix.trace_transpose _).symm
      _ = -Matrix.trace (M * X) := by
        rw [Matrix.transpose_mul, hM, hX, Matrix.neg_mul, Matrix.trace_neg,
          Matrix.trace_mul_comm]
  linear_combination (1 / 2 : ℂ) * h

theorem symmetric_iff_trace_skew_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Mᵀ = M ↔ ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᵀ = -X →
      Matrix.trace (Mᵀ * X) = 0 := by
  constructor
  · exact fun hM X hX => trace_symm_skew_zero M X hM hX
  · intro h
    ext i j
    have hs : (Matrix.single i j (1 : ℂ) - Matrix.single j i 1)ᵀ =
        -(Matrix.single i j 1 - Matrix.single j i 1) := by
      rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
      abel
    have hz := h _ hs
    rw [Matrix.mul_sub, Matrix.trace_sub, trace_transpose_mul_single,
      trace_transpose_mul_single] at hz
    exact (sub_eq_zero.mp hz).symm

theorem curve_generator_skew {n : ℕ}
    (c : ℂ → Matrix (Fin n) (Fin n) ℂ) (D E : Matrix (Fin n) (Fin n) ℂ)
    (h0 : c 0 = E)
    (hc : ∀ᶠ z in 𝓝 0, c z ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ)
    (hD : ∀ i j, HasDerivAt (fun z => c z i j) (D i j) 0) :
    (Eᵀ * D)ᵀ = -(Eᵀ * D) := by
  have hz : Dᵀ * E + Eᵀ * D = 0 := by
    ext i j
    have hd := complex_matrix_mul_hasDerivAt (fun z => (c z)ᵀ) c Dᵀ D 0
      (fun i j => hD j i) hD i j
    have he : (fun z => ((c z)ᵀ * c z) i j) =ᶠ[𝓝 0]
        (fun _ : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) i j) := by
      filter_upwards [hc] with z hz
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
        ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp hz).1)
    have heq := hd.unique ((hasDerivAt_const (0 : ℂ)
      ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).congr_of_eventuallyEq he)
    simpa only [h0, Matrix.zero_apply] using heq
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left hz

theorem curve_velocity_eq_generator {n : ℕ}
    (E D : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) :
    E * (Eᵀ * D) = D := by
  rw [← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℂ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hE).1, Matrix.one_mul]

theorem exp_curve_hasDerivAt_entry {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun z : ℂ => (exp ℂ (z • X)) i j) (X i j) 0 := by
  have hm : HasDerivAt (fun z : ℂ => exp ℂ (z • X)) X 0 := by
    simpa only [zero_smul, exp_zero, Matrix.one_mul] using
      (hasDerivAt_exp_smul_const X (0 : ℂ))
  let e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hm

theorem right_exp_curve_mem {n : ℕ} (E X : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (hX : Xᵀ = -X) (z : ℂ) :
    E * exp ℂ (z • X) ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ := by
  apply (Matrix.specialOrthogonalGroup (Fin n) ℂ).mul_mem hE
  apply exp_skew_mem_specialOrthogonal
  rw [Matrix.transpose_smul, hX, smul_neg]

theorem right_exp_curve_hasDerivAt_entry {n : ℕ}
    (E X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun z : ℂ => (E * exp ℂ (z • X)) i j) ((E * X) i j) 0 := by
  simpa only [Matrix.zero_mul, zero_add] using
    complex_matrix_mul_hasDerivAt (fun _ : ℂ => E) (fun z => exp ℂ (z • X)) 0 X 0
      (fun i j => hasDerivAt_const _ _) (exp_curve_hasDerivAt_entry X) i j

end KempfNess.Brockett
