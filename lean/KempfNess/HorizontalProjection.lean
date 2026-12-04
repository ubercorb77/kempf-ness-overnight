import KempfNess.ProjectedEnergy

/-!
# Orthogonal projection for the actual realization tangent map

The matrix construction is identified with `T L⁻¹ T*`, with the inverse of
the native orbit operator constructed from controllability. All pairings are
the positive complex Frobenius pairings. These linear projection and energy
results do not assume or define a smooth quotient manifold.
-/

namespace KempfNess.Realization

open Matrix

theorem vector_energy {n m p : ℕ} (w : KempfNess.Realization n m p) :
    vectorEnergy w.vector = w.energy := by
  unfold vectorEnergy energy
  rw [vector_pairing]

theorem orthogonal_orbit_iff_adjoint_zero {n m p : ℕ}
    (v w : KempfNess.Realization n m p) :
    (∀ X, (v.orbitTangent X).frobenius w = 0) ↔ v.orbitAdjoint w = 0 := by
  constructor
  · intro h
    have hz := h (v.orbitAdjoint w)
    rw [orbitAdjoint_pairing] at hz
    exact (KempfNess.frobenius_self_re_eq_zero_iff _).mp
      (congrArg Complex.re hz)
  · intro h X
    rw [orbitAdjoint_pairing, h]
    simp [KempfNess.frobenius]

noncomputable def orbitFrame {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Matrix (RealizationIndex n m p) (StateIndex n) ℂ :=
  normalizedFrame v.orbitMatrix (orbitMatrix_mulVec_injective v hv)

theorem orbitFrame_gram {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : (v.orbitFrame hv)ᴴ * v.orbitFrame hv = 1 :=
  normalizedFrame_gram _ _

theorem orbitFrame_isometry {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (ofVector (v.orbitFrame hv *ᵥ stateVector X)).frobenius
      (ofVector (v.orbitFrame hv *ᵥ stateVector Y)) = KempfNess.frobenius X Y := by
  rw [← vector_pairing, vector_ofVector, vector_ofVector]
  exact (normalizedFrame_isometry _ _ _ _).trans (state_pairing X Y)

theorem orbitMatrix_inverse_mulVec {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (Y : Matrix (Fin n) (Fin n) ℂ) :
    (v.orbitMatrixᴴ * v.orbitMatrix)⁻¹ *ᵥ stateVector Y =
      stateVector ((v.orbitOperatorEquiv hv).symm Y) := by
  apply stateMatrix_injective
  apply orbitOperator_injective v hv
  have hG := (Matrix.isUnit_iff_isUnit_det _).mp (orbitMatrix_gram_posDef v hv).isUnit
  have hL : v.orbitOperator ((v.orbitOperatorEquiv hv).symm Y) = Y :=
    (v.orbitOperatorEquiv hv).apply_symm_apply Y
  rw [stateMatrix_stateVector, hL]
  have h := congrArg stateMatrix
    (orbitMatrix_gram_mulVec v ((v.orbitMatrixᴴ * v.orbitMatrix)⁻¹ *ᵥ stateVector Y))
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec,
    stateMatrix_stateVector, stateMatrix_stateVector] at h
  exact h.symm

noncomputable def verticalProjection {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    KempfNess.Realization n m p :=
  v.orbitTangent ((v.orbitOperatorEquiv hv).symm (v.orbitAdjoint w))

theorem verticalProjection_vector {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    (v.verticalProjection hv w).vector =
      frameProjector v.orbitMatrix (orbitMatrix_mulVec_injective v hv) *ᵥ w.vector := by
  rw [frameProjector_eq_inverse, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    orbitMatrix_adjoint_mulVec, orbitMatrix_inverse_mulVec v hv,
    orbitMatrix_mulVec, stateMatrix_stateVector]
  rfl

theorem verticalProjection_adjoint {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    v.orbitAdjoint (v.verticalProjection hv w) = v.orbitAdjoint w :=
  (v.orbitOperatorEquiv hv).apply_symm_apply (v.orbitAdjoint w)

theorem verticalProjection_idempotent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    v.verticalProjection hv (v.verticalProjection hv w) = v.verticalProjection hv w := by
  unfold verticalProjection
  rw [show v.orbitAdjoint (v.orbitTangent
      ((v.orbitOperatorEquiv hv).symm (v.orbitAdjoint w))) = v.orbitAdjoint w from
    verticalProjection_adjoint v hv w]

theorem verticalProjection_selfAdjoint {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w z : KempfNess.Realization n m p) :
    (v.verticalProjection hv w).frobenius z = w.frobenius (v.verticalProjection hv z) := by
  rw [← vector_pairing, ← vector_pairing, verticalProjection_vector, verticalProjection_vector]
  exact frameProjector_selfAdjoint _ _ _ _

theorem verticalProjection_fixes_tangent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (X : Matrix (Fin n) (Fin n) ℂ) :
    v.verticalProjection hv (v.orbitTangent X) = v.orbitTangent X := by
  change v.orbitTangent ((v.orbitOperatorEquiv hv).symm ((v.orbitOperatorEquiv hv) X)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem verticalProjection_range {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : Set.range (v.verticalProjection hv) = Set.range v.orbitTangent := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(v.orbitOperatorEquiv hv).symm (v.orbitAdjoint z), rfl⟩
  · rintro ⟨X, rfl⟩
    exact ⟨v.orbitTangent X, verticalProjection_fixes_tangent v hv X⟩

noncomputable def horizontalProjection {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    KempfNess.Realization n m p :=
  ofVector (w.vector - (v.verticalProjection hv w).vector)

theorem horizontalProjection_vector {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    (v.horizontalProjection hv w).vector =
      frameComplement v.orbitMatrix (orbitMatrix_mulVec_injective v hv) w.vector := by
  rw [horizontalProjection, vector_ofVector, verticalProjection_vector]
  rfl

theorem horizontalProjection_adjoint_zero {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    v.orbitAdjoint (v.horizontalProjection hv w) = 0 := by
  have h := frameProjector_complement_adjoint_zero v.orbitMatrix
    (orbitMatrix_mulVec_injective v hv) w.vector
  change v.orbitMatrixᴴ *ᵥ frameComplement _ _ w.vector = 0 at h
  rw [← horizontalProjection_vector, orbitMatrix_adjoint_mulVec] at h
  exact congrArg stateMatrix h

theorem horizontalProjection_orthogonal {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (v.orbitTangent X).frobenius (v.horizontalProjection hv w) = 0 :=
  (orthogonal_orbit_iff_adjoint_zero v _).mpr (horizontalProjection_adjoint_zero v hv w) X

theorem horizontalProjection_fixes_adjoint_kernel {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (w : KempfNess.Realization n m p) (hw : v.orbitAdjoint w = 0) :
    v.horizontalProjection hv w = w := by
  apply vector_injective
  rw [horizontalProjection_vector]
  apply frameComplement_fixes_adjoint_kernel
  rw [orbitMatrix_adjoint_mulVec, hw]
  rfl

theorem horizontalProjection_idempotent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    v.horizontalProjection hv (v.horizontalProjection hv w) = v.horizontalProjection hv w :=
  horizontalProjection_fixes_adjoint_kernel v hv _ (horizontalProjection_adjoint_zero v hv w)

theorem horizontalProjection_shift {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    v.horizontalProjection hv (w.add (v.orbitTangent X)) = v.horizontalProjection hv w := by
  apply vector_injective
  rw [horizontalProjection_vector, horizontalProjection_vector, vector_add,
    ← stateMatrix_stateVector X, ← orbitMatrix_mulVec]
  exact frameComplement_shift _ _ _ _

theorem horizontalProjection_decomposition {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    (v.horizontalProjection hv w).add (v.verticalProjection hv w) = w := by
  apply vector_injective
  rw [vector_add, horizontalProjection, vector_ofVector, sub_add_cancel]

theorem horizontalProjection_eq_add {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    v.horizontalProjection hv w = w.add ((v.verticalProjection hv w).smul (-1)) := by
  apply vector_injective
  rw [horizontalProjection, vector_ofVector, vector_add, vector_smul, neg_one_smul,
    sub_eq_add_neg]

theorem horizontalProjection_unique {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w h : KempfNess.Realization n m p)
    (hh : v.orbitAdjoint h = 0) (X : Matrix (Fin n) (Fin n) ℂ)
    (hw : w = h.add (v.orbitTangent X)) : v.horizontalProjection hv w = h := by
  rw [hw, horizontalProjection_shift, horizontalProjection_fixes_adjoint_kernel v hv h hh]

theorem horizontalProjection_energy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    (v.horizontalProjection hv w).energy =
      w.energy - vectorEnergy ((v.orbitFrame hv)ᴴ *ᵥ w.vector) := by
  rw [← vector_energy, horizontalProjection_vector, frameComplement_energy, vector_energy]
  rfl

theorem horizontalProjection_energy_inverse {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    (v.horizontalProjection hv w).energy = w.energy -
      (KempfNess.frobenius ((v.orbitOperatorEquiv hv).symm (v.orbitAdjoint w))
        (v.orbitAdjoint w)).re := by
  rw [horizontalProjection_energy]
  congr 1
  unfold vectorEnergy orbitFrame
  rw [normalizedFrame_adjoint_norm_inverse, orbitMatrix_adjoint_mulVec,
    orbitMatrix_inverse_mulVec v hv, state_pairing]

theorem horizontalProjection_minimizes {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (v.horizontalProjection hv w).energy ≤ (w.add (v.orbitTangent X)).energy := by
  rw [← vector_energy, ← vector_energy, horizontalProjection_vector, vector_add,
    ← stateMatrix_stateVector X, ← orbitMatrix_mulVec]
  exact frameComplement_minimizes _ _ _ _

theorem projectedEnergy_nonneg {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (w : KempfNess.Realization n m p) :
    0 ≤ w.energy - vectorEnergy ((v.orbitFrame hv)ᴴ *ᵥ w.vector) := by
  rw [← horizontalProjection_energy]
  exact energy_nonneg _

theorem horizontalProjection_energy_zero_iff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable)
    (w : KempfNess.Realization n m p) :
    (v.horizontalProjection hv w).energy = 0 ↔ w ∈ Set.range v.orbitTangent := by
  rw [← vector_energy, horizontalProjection, vector_ofVector, vectorEnergy_eq_zero_iff,
    sub_eq_zero]
  constructor
  · intro h
    rw [← verticalProjection_range v hv]
    exact ⟨w, vector_injective h.symm⟩
  · rintro ⟨X, rfl⟩
    rw [verticalProjection_fixes_tangent]

end KempfNess.Realization
