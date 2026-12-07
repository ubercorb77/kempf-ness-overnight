import KempfNess.HankelRealization

/-! A finite uniform linear recurrence gives finite-dimensional native Hankel-column span. -/

namespace KempfNess.HankelRealization

theorem column_of_recurrence {m p : ℕ} (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (d : ℕ) (c : ℕ → ℂ)
    (hr : ∀ k, h (k + d) = ∑ i ∈ Finset.range d, c i • h (k + i))
    (j : ℕ) (b : Fin m) :
    column h (j + d, b) = ∑ i ∈ Finset.range d, c i • column h (j + i, b) := by
  funext k a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, column]
  rw [← Nat.add_assoc, hr]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Nat.add_assoc]

theorem stateSpace_finite_of_recurrence {m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ) (d : ℕ) (c : ℕ → ℂ)
    (hr : ∀ k, h (k + d) = ∑ i ∈ Finset.range d, c i • h (k + i)) :
    FiniteDimensional ℂ (stateSpace h) := by
  let s : Set (ℕ → Fin p → ℂ) :=
    Set.range (fun j : Fin d × Fin m => column h (j.1.val, j.2))
  let V := Submodule.span ℂ s
  have hcol (j : ℕ) (b : Fin m) : column h (j, b) ∈ V := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < d
      · exact Submodule.subset_span ⟨(⟨j, hj⟩, b), rfl⟩
      have hjd : j = (j - d) + d := by omega
      rw [hjd, column_of_recurrence h d c hr]
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.smul_mem
      exact ih (j - d + i) (by have := Finset.mem_range.mp hi; omega)
  have hle : stateSpace h ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, b⟩, rfl⟩
    exact hcol j b
  letI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)

end KempfNess.HankelRealization
