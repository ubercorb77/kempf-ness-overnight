import KempfNess.MinimalDuality
import KempfNess.MinimalOrbit

/-!
# Finite reachability certificates and the open minimal locus

A controllable realization has a square frame whose columns are fixed finite
linear combinations of reachable columns. A nonzero frame determinant
certifies controllability and persists on an open neighborhood. Transpose
duality gives the corresponding result for observability.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def reachFrame {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => v.reachMap (c j) i

theorem reachFrame_mulVec {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (y : Fin n → ℂ) :
    v.reachFrame c *ᵥ y = v.reachMap (∑ j, y j • c j) := by
  ext i
  simp [reachFrame, Matrix.mulVec, dotProduct, mul_comm]

theorem controllable_exists_reachFrame_identity {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) :
    ∃ c : Fin n → (ℕ × Fin m) →₀ ℂ, v.reachFrame c = 1 := by
  classical
  have hs := (controllable_iff_reachMap_surjective v).mp hv
  choose c hc using fun j : Fin n => hs (Pi.single j 1)
  refine ⟨c, ?_⟩
  ext i j
  simp [reachFrame, hc, Matrix.one_apply, Pi.single_apply]

theorem controllable_of_reachFrame_det_ne_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p) (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (hc : (v.reachFrame c).det ≠ 0) : v.Controllable := by
  apply (controllable_iff_reachMap_surjective v).mpr
  intro y
  refine ⟨∑ j, ((v.reachFrame c)⁻¹ *ᵥ y) j • c j, ?_⟩
  rw [← reachFrame_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc), Matrix.one_mulVec]

theorem controllable_iff_exists_reachFrame {n m p : ℕ}
    (v : KempfNess.Realization n m p) :
    v.Controllable ↔ ∃ c : Fin n → (ℕ × Fin m) →₀ ℂ,
      (v.reachFrame c).det ≠ 0 := by
  constructor
  · intro hv
    obtain ⟨c, hc⟩ := controllable_exists_reachFrame_identity v hv
    exact ⟨c, by rw [hc, Matrix.det_one]; exact one_ne_zero⟩
  · rintro ⟨c, hc⟩
    exact controllable_of_reachFrame_det_ne_zero v c hc

theorem continuous_reachable_coordinates (n m p : ℕ) (index : ℕ × Fin m) :
    Continuous (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).reachableColumn index) := by
  change Continuous (fun x : Ambient n m p => (x.1 ^ index.1 * x.2.1).col index.2)
  apply continuous_pi
  intro i
  exact ((continuous_fst.pow index.1).matrix_mul continuous_snd.fst).matrix_elem i index.2

theorem continuous_reachMap_coordinates (n m p : ℕ) (c : (ℕ × Fin m) →₀ ℂ) :
    Continuous (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).reachMap c) := by
  simp only [reachMap, Finsupp.linearCombination_apply, Finsupp.sum]
  exact continuous_finset_sum _ (fun index _ =>
    (continuous_reachable_coordinates n m p index).const_smul (c index))

theorem continuous_reachFrame_coordinates (n m p : ℕ)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    Continuous (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).reachFrame c) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply i).comp (continuous_reachMap_coordinates n m p (c j))

theorem isOpen_controllable_coordinates (n m p : ℕ) :
    IsOpen {x : Ambient n m p | ((coordinateEquiv n m p).symm x).Controllable} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨c, hc⟩ := (controllable_iff_exists_reachFrame _).mp hx
  have hd := (continuous_reachFrame_coordinates n m p c).matrix_det.continuousAt (x := x)
  filter_upwards [hd.eventually_ne hc] with y hy
  exact controllable_of_reachFrame_det_ne_zero _ c hy

theorem continuous_transpose_coordinates (n m p : ℕ) :
    Continuous (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).transpose.coordinates) := by
  change Continuous (fun x : Ambient n m p => (x.1ᵀ, x.2.2ᵀ, x.2.1ᵀ))
  exact continuous_fst.matrix_transpose.prodMk
    (continuous_snd.snd.matrix_transpose.prodMk continuous_snd.fst.matrix_transpose)

theorem isOpen_observable_coordinates (n m p : ℕ) :
    IsOpen {x : Ambient n m p | ((coordinateEquiv n m p).symm x).Observable} := by
  have he : {x : Ambient n m p | ((coordinateEquiv n m p).symm x).Observable} =
      (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).transpose.coordinates) ⁻¹'
        {y : Ambient n p m | ((coordinateEquiv n p m).symm y).Controllable} := by
    ext x
    exact observable_iff_transpose_controllable _
  rw [he]
  exact (isOpen_controllable_coordinates n p m).preimage (continuous_transpose_coordinates n m p)

theorem isOpen_minimal_coordinates (n m p : ℕ) :
    IsOpen {x : Ambient n m p | ((coordinateEquiv n m p).symm x).Minimal} :=
  (isOpen_controllable_coordinates n m p).inter (isOpen_observable_coordinates n m p)

end KempfNess.Realization
