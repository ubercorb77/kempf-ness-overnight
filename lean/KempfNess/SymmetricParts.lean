import KempfNess.SymmetricUnitary

/-!
# Real coordinates of an actual symmetric realization

Every transpose-fixed realization is reconstructed from the entrywise real
and imaginary parts used in the source commutator equation. This connects the
concrete constructor to arbitrary symmetric representatives.
-/

namespace KempfNess.Realization

open Matrix

theorem transpose_fixed_fields {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.transpose = v) :
    v.Aᵀ = v.A ∧ v.C = v.Bᵀ := by
  exact ⟨congrArg KempfNess.Realization.A hv, (congrArg KempfNess.Realization.C hv).symm⟩

theorem symmetric_real_parts_transpose {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.transpose = v) :
    (v.A.map Complex.re)ᵀ = v.A.map Complex.re ∧
      (v.A.map Complex.im)ᵀ = v.A.map Complex.im := by
  have hA := (transpose_fixed_fields v hv).1
  exact ⟨congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map Complex.re) hA,
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map Complex.im) hA⟩

theorem symmetric_reconstruction {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.transpose = v) :
    v = KempfNess.realSymmetricSystem (v.A.map Complex.re) (v.A.map Complex.im)
      (v.B.map Complex.re) (v.B.map Complex.im) := by
  have hC := (transpose_fixed_fields v hv).2
  have hA := KempfNess.matrix_complex_parts v.A
  have hB := KempfNess.matrix_complex_parts v.B
  have hBC : v.C =
      KempfNess.complexify (v.B.map Complex.re)ᵀ +
        Complex.I • KempfNess.complexify (v.B.map Complex.im)ᵀ := by
    calc
      v.C = v.Bᵀ := hC
      _ = _ := by
        conv_lhs => rw [hB]
        simp only [Matrix.transpose_add, Matrix.transpose_smul,
          KempfNess.complexify_transpose]
  cases v
  change KempfNess.Realization.mk _ _ _ = KempfNess.Realization.mk _ _ _
  congr 1

theorem symmetric_momentZero_iff_real_commutator {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : v.transpose = v) :
    v.MomentZero ↔
      v.A.map Complex.re * v.A.map Complex.im - v.A.map Complex.im * v.A.map Complex.re =
        v.B.map Complex.im * (v.B.map Complex.re)ᵀ -
          v.B.map Complex.re * (v.B.map Complex.im)ᵀ := by
  have hparts := symmetric_real_parts_transpose v hv
  have h := KempfNess.realSymmetricSystem_momentZero_iff
    (v.A.map Complex.re) (v.A.map Complex.im) (v.B.map Complex.re) (v.B.map Complex.im)
      hparts.1 hparts.2
  rw [← symmetric_reconstruction v hv] at h
  exact h

end KempfNess.Realization
