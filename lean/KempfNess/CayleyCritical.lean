import KempfNess.CayleyChart

/-! Native complex chart derivatives and equivalence with criticality along all actual group curves. -/

namespace KempfNess.Cayley
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

theorem complex_det_differentiableAt {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) t) :
    DifferentiableAt ℂ (fun z => (M z).det) t := by
  simp only [Matrix.det_apply']
  fun_prop

theorem complex_adjugate_differentiableAt_entry {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) t) (i j : Fin n) :
    DifferentiableAt ℂ (fun z => (M z).adjugate i j) t := by
  simp only [Matrix.adjugate_apply]
  apply complex_det_differentiableAt
  intro a b
  by_cases ha : a = j
  · subst a
    simp
  · simpa [Matrix.updateRow_apply, ha] using hM a b

theorem complex_inv_differentiableAt_entry {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) t)
    (hdet : (M t).det ≠ 0) (i j : Fin n) :
    DifferentiableAt ℂ (fun z => (M z)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((complex_det_differentiableAt M t hM).inv hdet).mul
    (complex_adjugate_differentiableAt_entry M t hM i j)

theorem complex_inv_hasDerivAt_entry {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, HasDerivAt (fun z => M z i j) (D i j) t)
    (hdet : (M t).det ≠ 0) (i j : Fin n) :
    HasDerivAt (fun z => (M z)⁻¹ i j) ((-(M t)⁻¹ * D * (M t)⁻¹) i j) t := by
  let F : Matrix (Fin n) (Fin n) ℂ := fun a b => deriv (fun z => (M z)⁻¹ a b) t
  have hF : ∀ a b, HasDerivAt (fun z => (M z)⁻¹ a b) (F a b) t :=
    fun a b => (complex_inv_differentiableAt_entry M t
      (fun a b => (hM a b).differentiableAt) hdet a b).hasDerivAt
  have he : ∀ᶠ z in 𝓝 t, M z * (M z)⁻¹ = 1 := by
    filter_upwards [(complex_det_differentiableAt M t
      (fun a b => (hM a b).differentiableAt)).continuousAt.eventually_ne hdet] with z hz
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz)
  have hprod : D * (M t)⁻¹ + M t * F = 0 := by
    ext a b
    have hp := Brockett.complex_matrix_mul_hasDerivAt M (fun z => (M z)⁻¹) D F t hM hF a b
    have hz : HasDerivAt (fun z => (M z * (M z)⁻¹) a b) 0 t :=
      (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℂ) a b)).congr_of_eventuallyEq
        (he.mono (fun z hz => congrArg (fun X => X a b) hz))
    exact hp.unique hz
  have hi := Matrix.nonsing_inv_mul (M t) (isUnit_iff_ne_zero.mpr hdet)
  have hsolve : F = -(M t)⁻¹ * D * (M t)⁻¹ := by
    have h := congrArg (fun X => (M t)⁻¹ * X) hprod
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_zero] at h
    have hd := eq_neg_of_add_eq_zero_right h
    simpa only [Matrix.neg_mul] using hd
  simpa only [hsolve] using hF i j

noncomputable def forwardDerivative {n : ℕ}
    (X H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ) • ((1-X)⁻¹ * H * (1-X)⁻¹)

noncomputable def backwardDerivative {n : ℕ}
    (E D : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ) • ((E+1)⁻¹ * D * (E+1)⁻¹)

theorem forward_domain_eventually {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) t)
    (ha : IsUnit (1-M t).det) : ∀ᶠ z in 𝓝 t, IsUnit (1-M z).det := by
  have hd := complex_det_differentiableAt (fun z => 1-M z) t
    (fun i j => (differentiableAt_const _).sub (hM i j))
  filter_upwards [hd.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp ha)] with z hz
  exact isUnit_iff_ne_zero.mpr hz

theorem backward_domain_eventually {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) t)
    (hb : IsUnit (M t+1).det) : ∀ᶠ z in 𝓝 t, IsUnit (M z+1).det := by
  have hd := complex_det_differentiableAt (fun z => M z+1) t
    (fun i j => (hM i j).add (differentiableAt_const _))
  filter_upwards [hd.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hb)] with z hz
  exact isUnit_iff_ne_zero.mpr hz

theorem forward_hasDerivAt_entry {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, HasDerivAt (fun z => M z i j) (D i j) t)
    (ha : IsUnit (1-M t).det) (i j : Fin n) :
    HasDerivAt (fun z => forward (M z) i j) (forwardDerivative (M t) D i j) t := by
  have hd : ∀ i j, HasDerivAt (fun z => (1-M z) i j) ((-D) i j) t := by
    intro i j
    simpa only [Matrix.sub_apply, Matrix.neg_apply, zero_sub] using
      (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).sub (hM i j)
  have hi := complex_inv_hasDerivAt_entry (fun z => 1-M z) (-D) t hd
    (isUnit_iff_ne_zero.mp ha) i j
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg] at hi
  have hv := (hi.const_mul (2 : ℂ)).sub_const ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
  have he : (fun z => forward (M z) i j) =ᶠ[𝓝 t]
      (fun z => 2 * (1-M z)⁻¹ i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j) := by
    filter_upwards [forward_domain_eventually M t (fun a b => (hM a b).differentiableAt) ha]
      with z hz
    rw [forward_eq_twice_inverse (M z) hz]
    rfl
  exact hv.congr_of_eventuallyEq he

theorem backward_eq_one_sub_twice_inverse {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℂ) (hb : IsUnit (E+1).det) :
    backward E = 1-(2 : ℂ) • (E+1)⁻¹ := by
  rw [← one_sub_backward E hb]
  abel

theorem backward_hasDerivAt_entry {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, HasDerivAt (fun z => M z i j) (D i j) t)
    (hb : IsUnit (M t+1).det) (i j : Fin n) :
    HasDerivAt (fun z => backward (M z) i j) (backwardDerivative (M t) D i j) t := by
  have hd : ∀ i j, HasDerivAt (fun z => (M z+1) i j) (D i j) t := by
    intro i j
    simpa only [Matrix.add_apply] using
      (hM i j).add_const ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
  have hi := complex_inv_hasDerivAt_entry (fun z => M z+1) D t hd
    (isUnit_iff_ne_zero.mp hb) i j
  have hv := (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).sub
    (hi.const_mul (2 : ℂ))
  have he : (fun z => backward (M z) i j) =ᶠ[𝓝 t]
      (fun z => (1 : Matrix (Fin n) (Fin n) ℂ) i j - 2 * (M z+1)⁻¹ i j) := by
    filter_upwards [backward_domain_eventually M t (fun a b => (hM a b).differentiableAt) hb]
      with z hz
    rw [backward_eq_one_sub_twice_inverse (M z) hz]
    rfl
  have hv' : HasDerivAt
      (fun z => (1 : Matrix (Fin n) (Fin n) ℂ) i j - 2 * (M z+1)⁻¹ i j)
      (backwardDerivative (M t) D i j) t := by
    simpa only [backwardDerivative, Matrix.smul_apply, smul_eq_mul, Matrix.neg_mul,
      Matrix.neg_apply, mul_neg, zero_sub, neg_neg] using hv
  exact hv'.congr_of_eventuallyEq he

noncomputable def criticalFunctional {n : ℕ} (u v : Fin n → ℂ)
    (b X H : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace ((Brockett.gradient u v b (forward X))ᵀ * forwardDerivative X H)

theorem value_forward_hasDerivAt {n : ℕ} (u v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (M : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, HasDerivAt (fun z => M z i j) (D i j) t)
    (ha : IsUnit (1-M t).det) :
    HasDerivAt (fun z => Brockett.value u v b (forward (M z)))
      (criticalFunctional u v b (M t) D) t :=
  Brockett.value_hasDerivAt u v b (fun z => forward (M z))
    (forwardDerivative (M t) D) t (forward_hasDerivAt_entry M D t hM ha)

theorem affine_hasDerivAt_entry {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : HasDerivAt (fun z : ℂ => (X+z • H) i j) (H i j) 0 := by
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
    ((hasDerivAt_id (0 : ℂ)).mul_const (H i j)).const_add (X i j)

theorem affine_skew {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) (hH : Hᵀ = -H) (z : ℂ) : (X+z • H)ᵀ = -(X+z • H) := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, hX, hH, smul_neg]
  abel

theorem skew_curve_derivative {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hM : ∀ i j, HasDerivAt (fun z => M z i j) (D i j) t)
    (hs : ∀ᶠ z in 𝓝 t, (M z)ᵀ = -M z) : Dᵀ = -D := by
  ext i j
  have he : (fun z => M z j i) =ᶠ[𝓝 t] (fun z => -(M z i j)) := by
    filter_upwards [hs] with z hz
    exact congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) hz
  exact (hM j i).unique ((hM i j).neg.congr_of_eventuallyEq he)

theorem isCritical_forward_iff {n : ℕ} (u v : Fin n → ℂ)
    (b X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = -X) (ha : IsUnit (1-X).det) :
    Brockett.IsCritical u v b (forward X) ↔
      ∀ H : Matrix (Fin n) (Fin n) ℂ, Hᵀ = -H → criticalFunctional u v b X H = 0 := by
  constructor
  · intro hc H hH
    have hd := affine_hasDerivAt_entry X H
    have ha0 : IsUnit (1-(X+(0 : ℂ) • H)).det := by simpa using ha
    have hm : ∀ᶠ z in 𝓝 (0 : ℂ),
        forward (X+z • H) ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ := by
      filter_upwards [forward_domain_eventually (fun z => X+z • H) 0
        (fun i j => (hd i j).differentiableAt) ha0] with z hz
      exact forward_mem_specialOrthogonal _ (affine_skew X H hX hH z) hz
    have hzero := hc (fun z => forward (X+z • H))
      (forwardDerivative (X+(0 : ℂ) • H) H) (by simp) hm
      (forward_hasDerivAt_entry _ H 0 hd ha0)
    have hv := value_forward_hasDerivAt u v b (fun z => X+z • H) H 0 hd ha0
    simpa only [zero_smul, add_zero] using hv.unique hzero
  · intro hh c D hc hm hd
    have hb : IsUnit (c 0+1).det := by rw [hc]; exact forward_add_one_isUnit X ha
    have hbnear := backward_domain_eventually c 0 (fun i j => (hd i j).differentiableAt) hb
    have hback := backward_hasDerivAt_entry c D 0 hd hb
    have hsk : (backwardDerivative (c 0) D)ᵀ = -backwardDerivative (c 0) D := by
      apply skew_curve_derivative (fun z => backward (c z)) _ 0 hback
      filter_upwards [hm,hbnear] with z hz hu
      exact backward_skew _ hz hu
    have h0 : backward (c 0) = X := by rw [hc, backward_forward X ha]
    have hav : IsUnit (1-backward (c 0)).det := by rw [h0]; exact ha
    have hv := value_forward_hasDerivAt u v b (fun z => backward (c z))
      (backwardDerivative (c 0) D) 0 hback hav
    change HasDerivAt (fun z => Brockett.value u v b (forward (backward (c z))))
      (criticalFunctional u v b (backward (c 0)) (backwardDerivative (c 0) D)) 0 at hv
    rw [h0, hh _ hsk] at hv
    apply hv.congr_of_eventuallyEq
    filter_upwards [hbnear] with z hz
    rw [forward_backward (c z) hz]

end KempfNess.Cayley

