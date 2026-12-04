import KempfNess.CMNormalForm
import KempfNess.SignedPermutation

/-!
# Exact signed-permutation uniqueness of CM coordinates

The residual action permutes `x` and `y` and applies the same row sign to
`u` and `v`. Every sign has square one, equivalently is `1` or `-1`.
On minimal simple-spectrum CM systems this relation is equivalent to equality
of the actual rational transfer, and every such relation gives an actual gauge.
-/

namespace KempfNess

open Matrix

def CMPermutationRelated {n : ℕ} (x y u v x' y' u' v' : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∃ ε : Fin n → ℝ,
    (∀ i, ε i ^ 2 = 1) ∧ (∀ i, x' i = x (σ i)) ∧ (∀ i, y' i = y (σ i)) ∧
      (∀ i, u' i = ε i * u (σ i)) ∧ (∀ i, v' i = ε i * v (σ i))

theorem signedPermutation_diagonal_conjugate {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε x : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    signedPermutationMatrix σ ε * Matrix.diagonal x * (signedPermutationMatrix σ ε)ᵀ =
      Matrix.diagonal (x ∘ σ) := by
  ext i j
  rw [signedPermutationMatrix_conjugate_apply]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    calc
      ε i * x (σ i) * ε i = ε i ^ 2 * x (σ i) := by ring
      _ = x (σ i) := by rw [hε i, one_mul]
  · simp [hij, σ.injective.ne hij]

theorem signedPermutation_column {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε u : Fin n → ℝ) :
    signedPermutationMatrix σ ε * column u = column (fun i => ε i * u (σ i)) := by
  ext i j
  rw [signedPermutationMatrix_mul_apply]
  rfl

theorem cmY_signedPermutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε x y u v : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    signedPermutationMatrix σ ε * cmY x y u v * (signedPermutationMatrix σ ε)ᵀ =
      cmY (x ∘ σ) (y ∘ σ) (fun i => ε i * u (σ i)) (fun i => ε i * v (σ i)) := by
  ext i j
  rw [signedPermutationMatrix_conjugate_apply]
  by_cases hij : i = j
  · subst j
    simp only [cmY, Function.comp_apply]
    calc
      ε i * y (σ i) * ε i = ε i ^ 2 * y (σ i) := by ring
      _ = y (σ i) := by rw [hε i, one_mul]
  · simp only [cmY, if_neg hij, if_neg (σ.injective.ne hij), Function.comp_apply,
      div_eq_mul_inv]
    ring

theorem cm_signedPermutation_gauge {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε x y u v : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    Realization.gauge (realOrthogonalGauge (signedPermutationOrthogonal σ ε hε))
      (cmRealization x y u v) =
        cmRealization (x ∘ σ) (y ∘ σ) (fun i => ε i * u (σ i)) (fun i => ε i * v (σ i)) := by
  rw [cmRealization, realSymmetricSystem_orthogonal_gauge]
  change realSymmetricSystem
    (signedPermutationMatrix σ ε * Matrix.diagonal x * (signedPermutationMatrix σ ε)ᵀ)
    (signedPermutationMatrix σ ε * cmY x y u v * (signedPermutationMatrix σ ε)ᵀ)
    (signedPermutationMatrix σ ε * column u) (signedPermutationMatrix σ ε * column v) = _
  rw [signedPermutation_diagonal_conjugate σ ε x hε, cmY_signedPermutation σ ε x y u v hε,
    signedPermutation_column, signedPermutation_column]
  rfl

theorem cm_related_of_transfer_eq {n : ℕ} (x y u v x' y' u' v' : Fin n → ℝ)
    (hx : Function.Injective x) (hx' : Function.Injective x')
    (hmin : (cmRealization x y u v).Minimal)
    (hH : (cmRealization x y u v).rationalTransfer = (cmRealization x' y' u' v').rationalTransfer) :
    CMPermutationRelated x y u v x' y' u' v' := by
  obtain ⟨O, he, _⟩ := Realization.symmetric_balanced_unique_orthogonal
    (cmRealization x y u v) (cmRealization x' y' u' v') hmin
    (cm_momentZero x y u v hx) (cm_momentZero x' y' u' v' hx')
    (cmRealization_transpose x y u v) (cmRealization_transpose x' y' u' v') hH
  have hd : realSymmetricSystem (O.val * Matrix.diagonal x * O.valᵀ)
      (O.val * cmY x y u v * O.valᵀ) (O.val * column u) (O.val * column v) =
        realSymmetricSystem (Matrix.diagonal x') (cmY x' y' u' v') (column u') (column v') := by
    simpa only [cmRealization, realSymmetricSystem_orthogonal_gauge] using he
  obtain ⟨hX, hY, hU, hV⟩ := realSymmetricSystem_injective _ _ _ _ _ _ _ _ hd
  obtain ⟨σ, ε, hε, hO, hxmatch⟩ :=
    orthogonal_simple_diagonal_signed_permutation O x x' hx hx' hX
  refine ⟨σ, ε, hε, hxmatch, ?_, ?_, ?_⟩
  · intro i
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hY
    change (O.val * cmY x y u v * O.valᵀ) i i = (cmY x' y' u' v') i i at hi
    rw [hO, signedPermutationMatrix_conjugate_apply] at hi
    simp only [cmY] at hi
    calc
      y' i = ε i * y (σ i) * ε i := hi.symm
      _ = ε i ^ 2 * y (σ i) := by ring
      _ = y (σ i) := by rw [hε i, one_mul]
  · intro i
    have hi := congrArg (fun M : Matrix (Fin n) (Fin 1) ℝ => M i 0) hU
    simpa only [hO, signedPermutationMatrix_mul_apply, column] using hi.symm
  · intro i
    have hi := congrArg (fun M : Matrix (Fin n) (Fin 1) ℝ => M i 0) hV
    simpa only [hO, signedPermutationMatrix_mul_apply, column] using hi.symm

theorem cm_transfer_eq_of_related {n : ℕ} (x y u v x' y' u' v' : Fin n → ℝ)
    (h : CMPermutationRelated x y u v x' y' u' v') :
    (cmRealization x y u v).rationalTransfer = (cmRealization x' y' u' v').rationalTransfer := by
  obtain ⟨σ, ε, hε, hx, hy, hu, hv⟩ := h
  have he := cm_signedPermutation_gauge σ ε x y u v hε
  have hxf : x' = x ∘ σ := funext hx
  have hyf : y' = y ∘ σ := funext hy
  rw [← hxf, ← hyf, ← funext hu, ← funext hv] at he
  rw [← he, Realization.rationalTransfer_gauge]

theorem cm_transfer_eq_iff_signed_permutation {n : ℕ} (x y u v x' y' u' v' : Fin n → ℝ)
    (hx : Function.Injective x) (hx' : Function.Injective x')
    (hmin : (cmRealization x y u v).Minimal) :
    (cmRealization x y u v).rationalTransfer = (cmRealization x' y' u' v').rationalTransfer ↔
      CMPermutationRelated x y u v x' y' u' v' :=
  ⟨cm_related_of_transfer_eq x y u v x' y' u' v' hx hx' hmin,
    cm_transfer_eq_of_related x y u v x' y' u' v'⟩

namespace Realization

theorem balanced_minimal_cm_classification {n : ℕ}
    (w : KempfNess.Realization n 1 1) (hw : w.Minimal)
    (hmu : w.MomentZero) (hspec : w.SimpleHermitianSpectrum) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∃ x y u v : Fin n → ℝ,
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹ ∧ Function.Injective x ∧
        gauge g w = cmRealization x y u v ∧ (cmRealization x y u v).Minimal ∧
        ∀ x' y' u' v' : Fin n → ℝ, Function.Injective x' →
          (w.rationalTransfer = (cmRealization x' y' u' v').rationalTransfer ↔
            CMPermutationRelated x y u v x' y' u' v') := by
  obtain ⟨g, hgu, x, y, u, v, hx, he⟩ := balanced_minimal_cm_normal_form w hw hmu hspec
  have hm : (cmRealization x y u v).Minimal := by
    rw [← he]
    exact minimal_gauge w hw g
  have hH : (cmRealization x y u v).rationalTransfer = w.rationalTransfer := by
    rw [← he, rationalTransfer_gauge]
  refine ⟨g, x, y, u, v, hgu, hx, he, hm, ?_⟩
  intro x' y' u' v' hx'
  rw [← hH]
  exact cm_transfer_eq_iff_signed_permutation x y u v x' y' u' v' hx hx' hm

end Realization

end KempfNess
