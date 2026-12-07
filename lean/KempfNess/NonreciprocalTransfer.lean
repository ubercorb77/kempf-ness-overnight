import KempfNess.TransposeFiber

/-! Nonreciprocal rational transfer matrices have no full transpose gauge; the symmetric-unitary two-equation statement follows. -/

namespace KempfNess.Realization
open Matrix

theorem rationalReciprocal_of_transpose_gauge {n m : ℕ}
    (v : KempfNess.Realization n m m) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : gauge g v = v.transpose) : v.RationalReciprocal := by
  change v.rationalTransferᵀ = v.rationalTransfer
  rw [← rationalTransfer_transpose, ← hg, rationalTransfer_gauge]

theorem nonreciprocal_no_transpose_gauge {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : ¬ v.RationalReciprocal) :
    ¬ ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, gauge g v = v.transpose := by
  rintro ⟨g,hg⟩
  exact hv (rationalReciprocal_of_transpose_gauge v g hg)

theorem nonreciprocal_no_full_unitary_intertwiner {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : ¬ v.RationalReciprocal) :
    ¬ ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      v.Aᵀ = U * v.A * Uᴴ ∧ v.Cᵀ = U * v.B ∧ v.Bᵀ = v.C * Uᴴ := by
  rintro ⟨U,hU,hA,hB,hC⟩
  let g : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨U,Uᴴ,Matrix.mem_unitaryGroup_iff.mp hU,
      Matrix.mem_unitaryGroup_iff'.mp hU⟩
  apply nonreciprocal_no_transpose_gauge v hv
  refine ⟨g,?_⟩
  change KempfNess.Realization.mk (U * v.A * Uᴴ) (U * v.B) (v.C * Uᴴ) =
    KempfNess.Realization.mk v.Aᵀ v.Cᵀ v.Bᵀ
  rw [← hA,← hB,← hC]

theorem nonreciprocal_no_symmetric_unitary_two_equations {n m : ℕ}
    (v : KempfNess.Realization n m m) (hv : ¬ v.RationalReciprocal) :
    ¬ ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Uᵀ = U ∧
      v.Aᵀ = U * v.A * Uᴴ ∧ v.Cᵀ = U * v.B := by
  rintro ⟨U,hU,hs,hA,hB⟩
  apply nonreciprocal_no_full_unitary_intertwiner v hv
  refine ⟨U,hU,hA,hB,?_⟩
  have hC : v.C = v.Bᵀ * U := by
    simpa only [Matrix.transpose_transpose,Matrix.transpose_mul,hs] using
      congrArg Matrix.transpose hB
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [hC,Matrix.mul_assoc,hUU,Matrix.mul_one]

end KempfNess.Realization

