import KempfNess.BrockettCritical
import Mathlib.Data.Set.Card

/-! Native criticality of weighted quadratic objectives on the complex orthogonal group and exclusion of full two-by-two critical blocks. -/

namespace KempfNess.Weighted
open Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator

noncomputable def value {n : ℕ} (a E : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ i, ∑ j, a i j * E i j ^ 2

def IsCritical {n : ℕ} (a E : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (c : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ),
    c 0 = E → (∀ᶠ z in 𝓝 0, c z ∈ Matrix.orthogonalGroup (Fin n) ℂ) →
    (∀ i j, HasDerivAt (fun z => c z i j) (D i j) 0) →
    HasDerivAt (fun z => value a (c z)) 0 0

theorem value_hasDerivAt {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hD : ∀ i j, HasDerivAt (fun z => c z i j) (D i j) t) :
    HasDerivAt (fun z => value a (c z))
      (∑ i, ∑ j, a i j * (2 * c t i j * D i j)) t := by
  simpa [value] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ((hD i j).pow 2).const_mul (a i j)))

theorem critical_right_skew_derivative_zero {n : ℕ}
    (a E : Matrix (Fin n) (Fin n) ℂ) (hE : E ∈ Matrix.orthogonalGroup (Fin n) ℂ)
    (hc : IsCritical a E) (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = -X) :
    ∑ i, ∑ j, a i j * (2 * E i j * (E * X) i j) = 0 := by
  have h0 : E * exp ℂ ((0 : ℂ) • X) = E := by simp
  have hcurve : ∀ᶠ z in 𝓝 (0 : ℂ), E * exp ℂ (z • X) ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
    apply Filter.Eventually.of_forall
    intro z
    apply (Matrix.orthogonalGroup (Fin n) ℂ).mul_mem hE
    apply (Matrix.mem_specialOrthogonalGroup_iff.mp ?_).1
    apply Brockett.exp_skew_mem_specialOrthogonal
    rw [Matrix.transpose_smul,hX,smul_neg]
  have hz := hc (fun z => E * exp ℂ (z • X)) (E * X) h0 hcurve
    (Brockett.right_exp_curve_hasDerivAt_entry E X)
  have hd := value_hasDerivAt a (fun z => E * exp ℂ (z • X)) (E * X) 0
    (Brockett.right_exp_curve_hasDerivAt_entry E X)
  simpa only [h0] using hd.unique hz

theorem two_critical_entry_product_zero (a E : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : a 0 0 + a 1 1 - a 0 1 - a 1 0 ≠ 0)
    (hE : E ∈ Matrix.orthogonalGroup (Fin 2) ℂ) (hc : IsCritical a E) :
    E 0 0 * E 0 1 = 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]
  have hJ : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [J]
  have hcrit := critical_right_skew_derivative_zero a E hE hc J hJ
  simp only [Fin.sum_univ_two, Matrix.mul_apply, J, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, mul_neg,
    zero_add, add_zero] at hcrit
  have hcol := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1)
    ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℂ).mp hE)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    show (0 : Fin 2) ≠ 1 by decide, if_false] at hcol
  have he : (a 0 0 + a 1 1 - a 0 1 - a 1 0) * (E 0 0 * E 0 1) = 0 := by
    linear_combination (1/2 : ℂ) * hcrit - (a 1 0 - a 1 1) * hcol
  exact (mul_eq_zero.mp he).resolve_left ha

theorem two_critical_diagonal_or_antidiagonal (a E : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : a 0 0 + a 1 1 - a 0 1 - a 1 0 ≠ 0)
    (hE : E ∈ Matrix.orthogonalGroup (Fin 2) ℂ) (hc : IsCritical a E) :
    (E 0 0 = 0 ∧ E 1 1 = 0) ∨ (E 0 1 = 0 ∧ E 1 0 = 0) := by
  have hrow := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1)
    ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℂ).mp hE)
  have hnorm := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0)
    ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℂ).mp hE)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    show (0 : Fin 2) ≠ 1 by decide, if_false] at hrow
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    if_true] at hnorm
  rcases mul_eq_zero.mp (two_critical_entry_product_zero a E ha hE hc) with h | h
  · have hn : E 0 1 ≠ 0 := by intro hz; simp [h,hz] at hnorm
    refine Or.inl ⟨h,?_⟩
    rw [h,zero_mul,zero_add] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left hn
  · have hn : E 0 0 ≠ 0 := by intro hz; simp [h,hz] at hnorm
    refine Or.inr ⟨h,?_⟩
    rw [h,zero_mul,add_zero] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left hn

theorem no_full_two_critical_point (a : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : a 0 0 + a 1 1 - a 0 1 - a 1 0 ≠ 0) :
    ¬ ∃ E : Matrix (Fin 2) (Fin 2) ℂ,
      E ∈ Matrix.orthogonalGroup (Fin 2) ℂ ∧ IsCritical a E ∧ ∀ i j, E i j ≠ 0 := by
  rintro ⟨E,hE,hc,hfull⟩
  exact mul_ne_zero (hfull 0 0) (hfull 0 1) (two_critical_entry_product_zero a E ha hE hc)

theorem full_two_critical_set_empty (a : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : a 0 0 + a 1 1 - a 0 1 - a 1 0 ≠ 0) :
    {E : Matrix (Fin 2) (Fin 2) ℂ | E ∈ Matrix.orthogonalGroup (Fin 2) ℂ ∧
      IsCritical a E ∧ ∀ i j, E i j ≠ 0} = ∅ := by
  exact Set.eq_empty_iff_forall_notMem.mpr (fun E h => no_full_two_critical_point a ha ⟨E,h⟩)

theorem full_two_critical_count_zero (a : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : a 0 0 + a 1 1 - a 0 1 - a 1 0 ≠ 0) :
    {E : Matrix (Fin 2) (Fin 2) ℂ | E ∈ Matrix.orthogonalGroup (Fin 2) ℂ ∧
      IsCritical a E ∧ ∀ i j, E i j ≠ 0}.ncard = 0 := by
  rw [full_two_critical_set_empty a ha, Set.ncard_empty]

end KempfNess.Weighted
