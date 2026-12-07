import KempfNess.BrockettPermutation
import KempfNess.BrockettLinearization

/-! Native mixed second derivatives on actual special orthogonal curves and nondegeneracy for every actual curve velocity. -/

namespace KempfNess.Brockett
open Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator Topology

noncomputable def mixedHessian {n : ℕ} (u v : Fin n → ℂ)
    (E X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  deriv (fun t : ℂ => deriv (fun z : ℂ => value u v 0
    ((E * exp ℂ (t • X)) * exp ℂ (z • Y))) 0) 0

theorem right_exp_value_deriv {n : ℕ} (u v : Fin n → ℂ)
    (E Y : Matrix (Fin n) (Fin n) ℂ) :
    deriv (fun z : ℂ => value u v 0 (E * exp ℂ (z • Y))) 0 =
      Matrix.trace ((gradient u v 0 E)ᵀ * (E * Y)) := by
  have h := value_hasDerivAt u v 0 (fun z => E * exp ℂ (z • Y)) (E * Y) 0
    (right_exp_curve_hasDerivAt_entry E Y)
  simpa only [zero_smul, exp_zero, Matrix.mul_one] using h.deriv

theorem trace_transpose_mul_skew {n : ℕ} (M Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : Yᵀ = -Y) : Matrix.trace (Mᵀ * Y) = -Matrix.trace (M * Y) := by
  calc
    Matrix.trace (Mᵀ * Y) = Matrix.trace ((Mᵀ * Y)ᵀ) := (Matrix.trace_transpose _).symm
    _ = -Matrix.trace (M * Y) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hY, Matrix.neg_mul,
        Matrix.trace_neg, Matrix.trace_mul_comm]

theorem right_exp_value_deriv_residual {n : ℕ} (u v : Fin n → ℂ)
    (E Y : Matrix (Fin n) (Fin n) ℂ) (hY : Yᵀ = -Y) :
    deriv (fun z : ℂ => value u v 0 (E * exp ℂ (z • Y))) 0 =
      -Matrix.trace (stationaryResidual u v E * Y) := by
  have hG : (gradient u v 0 E)ᵀ * E =
      (2 : ℂ) • (Matrix.diagonal v * (Eᵀ * Matrix.diagonal u * E)) := by
    have h := congrArg Matrix.transpose
      (right_gradient_formula u v (0 : Matrix (Fin n) (Fin n) ℂ) E 0)
    simpa only [zero_smul, add_zero, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc] using h
  have ht := trace_transpose_mul_skew ((Eᵀ * Matrix.diagonal u * E) * Matrix.diagonal v) Y hY
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc] at ht
  rw [right_exp_value_deriv, ← Matrix.mul_assoc, hG, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  simp only [stationaryResidual, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  linear_combination ht

theorem mixedHessian_eq_linearization {n : ℕ}
    (u v d : Fin n → ℂ) (E X Y : Matrix (Fin n) (Fin n) ℂ)
    (hd : Eᵀ * Matrix.diagonal u * E = Matrix.diagonal d)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    mixedHessian u v E X Y = -Matrix.trace (criticalLinearization d v X * Y) := by
  have hD := criticalLinearization_hasDerivAt u v d E X hd hX
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hD i j).mul_const (Y j i)))
  have ht : HasDerivAt
      (fun t : ℂ => Matrix.trace (stationaryResidual u v (E * exp ℂ (t • X)) * Y))
      (Matrix.trace (criticalLinearization d v X * Y)) 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using hs
  have he : (fun t : ℂ => deriv (fun z : ℂ => value u v 0
      ((E * exp ℂ (t • X)) * exp ℂ (z • Y))) 0) =
      (fun t : ℂ => -Matrix.trace (stationaryResidual u v (E * exp ℂ (t • X)) * Y)) := by
    funext t
    exact right_exp_value_deriv_residual u v _ Y hY
  rw [mixedHessian,he]
  exact ht.neg.deriv

theorem criticalLinearization_skew {n : ℕ} (d v : Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = -X) :
    (criticalLinearization d v X)ᵀ = -(criticalLinearization d v X) := by
  ext i j
  have hs := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hX
  change X j i = -X i j at hs
  simp only [Matrix.transpose_apply, Matrix.neg_apply, criticalLinearization_entry]
  rw [hs]
  ring

theorem mixedHessian_kernel_zero {n : ℕ} (u v d : Fin n → ℂ)
    (E X : Matrix (Fin n) (Fin n) ℂ)
    (hd : Eᵀ * Matrix.diagonal u * E = Matrix.diagonal d)
    (hdi : Function.Injective d) (hv : Function.Injective v) (hX : Xᵀ = -X)
    (hz : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Yᵀ = -Y → mixedHessian u v E X Y = 0) :
    X = 0 := by
  have hsk := criticalLinearization_skew d v X hX
  have hsy : (criticalLinearization d v X)ᵀ = criticalLinearization d v X := by
    apply (symmetric_iff_trace_skew_zero _).mpr
    intro Y hY
    rw [hsk, Matrix.neg_mul, Matrix.trace_neg]
    rw [← mixedHessian_eq_linearization u v d E X Y hd hX hY]
    exact hz Y hY
  have hzero : criticalLinearization d v X = 0 := by
    have he := hsy.symm.trans hsk
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) he
    change criticalLinearization d v X i j = -criticalLinearization d v X i j at hij
    change criticalLinearization d v X i j = 0
    linear_combination (1 / 2 : ℂ) * hij
  exact criticalLinearization_injective_on_skew d v hdi hv X hX hzero

theorem unperturbed_critical_mixedHessian_nondegenerate {n : ℕ}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (hc : IsCritical u v 0 E) :
    ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᵀ = -X →
      (∀ Y : Matrix (Fin n) (Fin n) ℂ, Yᵀ = -Y → mixedHessian u v E X Y = 0) → X = 0 := by
  obtain ⟨sigma,s,hs,rfl⟩ := (critical_zero_iff_signedPermutation u v hu hv E hE).mp hc
  have hd : (complexSignedPermutation sigma s)ᵀ * Matrix.diagonal u *
      complexSignedPermutation sigma s = Matrix.diagonal (u ∘ sigma.symm) := by
    have ht := complexSignedPermutation_diagonal_conjugate sigma.symm (s ∘ sigma.symm) u
      (fun i => hs (sigma.symm i))
    rw [← complexSignedPermutation_transpose, Matrix.transpose_transpose] at ht
    exact ht
  intro X hX hz
  exact mixedHessian_kernel_zero u v (u ∘ sigma.symm) _ X hd
    (hu.comp sigma.symm.injective) hv hX hz

theorem mixedHessian_curves_mem_specialOrthogonal {n : ℕ}
    (E X Y : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (t z : ℂ) :
    (E * exp ℂ (t • X)) * exp ℂ (z • Y) ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ :=
  right_exp_curve_mem _ Y (right_exp_curve_mem E X hE hX t) hY z

theorem unperturbed_critical_hessian_velocity_zero {n : ℕ}
    (u v : Fin n → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (E D : Matrix (Fin n) (Fin n) ℂ)
    (hE : E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ) (hc : IsCritical u v 0 E)
    (c : ℂ → Matrix (Fin n) (Fin n) ℂ) (h0 : c 0 = E)
    (hcurve : ∀ᶠ z in 𝓝 0, c z ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ)
    (hD : ∀ i j, HasDerivAt (fun z => c z i j) (D i j) 0)
    (hz : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Yᵀ = -Y →
      mixedHessian u v E (Eᵀ * D) Y = 0) : D = 0 := by
  have hx := curve_generator_skew c D E h0 hcurve hD
  have hzero := unperturbed_critical_mixedHessian_nondegenerate u v hu hv E hE hc _ hx hz
  have he := curve_velocity_eq_generator E D hE
  rw [hzero, Matrix.mul_zero] at he
  exact he.symm

end KempfNess.Brockett

