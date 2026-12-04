import KempfNess.RealizationHankel

/-!
# Minimal-realization uniqueness from Markov data

The state map is constructed by descending the reachable-state map through
its kernel. Equality of Markov data and observability prove that descent is
well-defined. No realization-uniqueness theorem is assumed.
-/

namespace KempfNess.Realization

open Matrix

noncomputable def stateTransport {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Controllable) (hw : w.Observable) (h : ∀ k, v.markov k = w.markov k) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  ((LinearMap.ker v.reachMap).liftQ w.reachMap
    (reachMap_ker_le_of_markov_eq w v hw (fun k => (h k).symm))).comp
      (v.reachMap.quotKerEquivOfSurjective
        ((controllable_iff_reachMap_surjective v).mp hv)).symm.toLinearMap

theorem stateTransport_reachMap {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Controllable) (hw : w.Observable) (h : ∀ k, v.markov k = w.markov k)
    (c : (ℕ × Fin m) →₀ ℂ) :
    stateTransport v w hv hw h (v.reachMap c) = w.reachMap c := by
  let e := v.reachMap.quotKerEquivOfSurjective ((controllable_iff_reachMap_surjective v).mp hv)
  have he : e.symm (v.reachMap c) = Submodule.Quotient.mk c := e.symm_apply_eq.mpr rfl
  change (LinearMap.ker v.reachMap).liftQ w.reachMap
    (reachMap_ker_le_of_markov_eq w v hw (fun k => (h k).symm)) (e.symm (v.reachMap c)) = _
  rw [he]
  rfl

theorem stateTransport_reachable {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Controllable) (hw : w.Observable) (h : ∀ k, v.markov k = w.markov k)
    (index : ℕ × Fin m) :
    stateTransport v w hv hw h (v.reachableColumn index) = w.reachableColumn index := by
  simpa only [reachMap_single, one_smul] using
    stateTransport_reachMap v w hv hw h (Finsupp.single index 1)

theorem stateTransport_A {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Controllable) (hw : w.Observable) (h : ∀ k, v.markov k = w.markov k) :
    (stateTransport v w hv hw h).comp v.A.mulVecLin =
      w.A.mulVecLin.comp (stateTransport v w hv hw h) := by
  apply LinearMap.ext_on_range hv
  intro index
  change stateTransport v w hv hw h (v.A *ᵥ v.reachableColumn index) =
    w.A *ᵥ stateTransport v w hv hw h (v.reachableColumn index)
  rw [state_reachable_succ, stateTransport_reachable, stateTransport_reachable,
    state_reachable_succ]

theorem stateTransport_B {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Controllable) (hw : w.Observable) (h : ∀ k, v.markov k = w.markov k)
    (j : Fin m) : stateTransport v w hv hw h (v.B.col j) = w.B.col j := by
  simpa only [reachableColumn, pow_zero, Matrix.one_mul] using
    stateTransport_reachable v w hv hw h (0, j)

theorem stateTransport_C {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Controllable) (hw : w.Observable) (h : ∀ k, v.markov k = w.markov k) :
    w.C.mulVecLin.comp (stateTransport v w hv hw h) = v.C.mulVecLin := by
  apply LinearMap.ext_on_range hv
  intro index
  change w.C *ᵥ stateTransport v w hv hw h (v.reachableColumn index) =
    v.C *ᵥ v.reachableColumn index
  rw [stateTransport_reachable]
  have hwc := observe_reachable w index 0
  have hvc := observe_reachable v index 0
  simp only [observeMap_apply, pow_zero, Matrix.mul_one, zero_add] at hwc hvc
  rw [hwc, hvc, h]

theorem stateTransport_bijective {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Minimal) (hw : w.Minimal) (h : ∀ k, v.markov k = w.markov k) :
    Function.Bijective (stateTransport v w hv.1 hw.2 h) := by
  constructor
  · intro x y hxy
    obtain ⟨c, hc⟩ := (controllable_iff_reachMap_surjective v).mp hv.1 (x - y)
    have hwc : w.reachMap c = 0 := by
      rw [← stateTransport_reachMap v w hv.1 hw.2 h, hc, map_sub, hxy, sub_self]
    have hvc : v.reachMap c = 0 := reachMap_ker_le_of_markov_eq v w hv.2 h hwc
    exact sub_eq_zero.mp (hc.symm.trans hvc)
  · intro y
    obtain ⟨c, hc⟩ := (controllable_iff_reachMap_surjective w).mp hw.1 y
    exact ⟨v.reachMap c, (stateTransport_reachMap v w hv.1 hw.2 h c).trans hc⟩

noncomputable def stateEquiv {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Minimal) (hw : w.Minimal) (h : ∀ k, v.markov k = w.markov k) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective (stateTransport v w hv.1 hw.2 h)
    (stateTransport_bijective v w hv hw h)

noncomputable def stateEquivUnit {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    exact e.apply_symm_apply _
  inv_val := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    exact e.symm_apply_apply _

theorem stateEquivUnit_mulVec {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (x : Fin n → ℂ) : (↑(stateEquivUnit e) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x = e x :=
  LinearMap.toMatrix'_mulVec e.toLinearMap x

theorem stateEquivUnit_gauge {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hA : e.toLinearMap.comp v.A.mulVecLin = w.A.mulVecLin.comp e.toLinearMap)
    (hB : ∀ j, e (v.B.col j) = w.B.col j)
    (hC : w.C.mulVecLin.comp e.toLinearMap = v.C.mulVecLin) :
    gauge (stateEquivUnit e) v = w := by
  let g := stateEquivUnit e
  have hG : ∀ x, (↑g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x = e x := stateEquivUnit_mulVec e
  have ha : (↑g : Matrix (Fin n) (Fin n) ℂ) * v.A =
      w.A * (↑g : Matrix (Fin n) (Fin n) ℂ) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, hG]
    exact LinearMap.congr_fun hA (Pi.single j 1)
  have hb : (↑g : Matrix (Fin n) (Fin n) ℂ) * v.B = w.B := by
    ext i j
    change ((↑g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v.B.col j) i = w.B.col j i
    rw [hG, hB]
  have hc : w.C * (↑g : Matrix (Fin n) (Fin n) ℂ) = v.C := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, hG]
    exact LinearMap.congr_fun hC (Pi.single j 1)
  change gauge g v = w
  calc
    gauge g v = ⟨w.A, w.B, w.C⟩ := by
      unfold gauge conjugate
      congr 1
      · rw [ha, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      · rw [← hc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = w := by cases w; rfl

theorem existsUnique_gauge_of_markov_eq {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Minimal) (hw : w.Minimal) (h : ∀ k, v.markov k = w.markov k) :
    ∃! g : (Matrix (Fin n) (Fin n) ℂ)ˣ, gauge g v = w := by
  let e := stateEquiv v w hv hw h
  let g := stateEquivUnit e
  have hg : gauge g v = w := stateEquivUnit_gauge v w e
    (stateTransport_A v w hv.1 hw.2 h) (stateTransport_B v w hv.1 hw.2 h)
    (stateTransport_C v w hv.1 hw.2 h)
  refine ⟨g, hg, ?_⟩
  intro q hq
  have hs : gauge (g⁻¹ * q) v = v := by
    rw [gauge_mul, hq, ← hg, ← gauge_mul]
    simp
  have he := minimal_gauge_stabilizer_trivial v hv (g⁻¹ * q) hs
  have hh := congrArg (fun r => g * r) he
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using hh

end KempfNess.Realization
