import KempfNess.OrbitReachProjection

/-! Finite frames intertwine state dynamics and reconstruct the input and output on orbit limits. -/

namespace KempfNess.Realization

open Matrix

theorem continuous_eq_on_orbitClosure {n m p : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (v : KempfNess.Realization n m p)
    (f h : Ambient n m p → Y) (hf : Continuous f) (hh : Continuous h)
    (he : ∀ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      f (gauge g v).coordinates = h (gauge g v).coordinates)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    f w.coordinates = h w.coordinates := by
  have ho : Set.EqOn f h v.orbitSet := by
    rintro x ⟨g, rfl⟩
    exact he g
  exact ho.closure hf hh hw

theorem dualReachFrame_adjoint_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (d : Fin n → (ℕ × Fin p) →₀ ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((gauge g v).dual.reachFrame d)ᴴ =
      (v.dual.reachFrame d)ᴴ * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [dual_gauge, reachFrame_gauge, Matrix.conjTranspose_mul, contragredient,
    Matrix.conjTranspose_conjTranspose]

theorem reachFrame_projection_right_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) (hR : v.reachFrame c = P) (hP : P * P = P)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    w.reachFrame c * P = w.reachFrame c := by
  apply continuous_eq_on_orbitClosure v
    (fun x => ((coordinateEquiv n m p).symm x).reachFrame c * P)
    (fun x => ((coordinateEquiv n m p).symm x).reachFrame c)
    ((continuous_reachFrame_coordinates n m p c).matrix_mul continuous_const)
    (continuous_reachFrame_coordinates n m p c) ?_ w hw
  intro g
  change (gauge g v).reachFrame c * P = (gauge g v).reachFrame c
  rw [reachFrame_gauge, hR, Matrix.mul_assoc, hP]

theorem dualReachFrame_projection_left_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) (hL : (v.dual.reachFrame d)ᴴ = P) (hP : P * P = P)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    P * (w.dual.reachFrame d)ᴴ = (w.dual.reachFrame d)ᴴ := by
  have hd := (dualReachFrame_continuous (n := n) (m := m) (p := p) d).matrix_conjTranspose
  apply continuous_eq_on_orbitClosure v
    (fun x => P * (((coordinateEquiv n m p).symm x).dual.reachFrame d)ᴴ)
    (fun x => (((coordinateEquiv n m p).symm x).dual.reachFrame d)ᴴ)
    (continuous_const.matrix_mul hd) hd ?_ w hw
  intro g
  change P * ((gauge g v).dual.reachFrame d)ᴴ = ((gauge g v).dual.reachFrame d)ᴴ
  rw [dualReachFrame_adjoint_gauge, hL, ← Matrix.mul_assoc, hP]

theorem reachFrame_state_intertwines_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) (hR : v.reachFrame c = P)
    (hA : P * v.A = v.A * P)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    w.A * w.reachFrame c = w.reachFrame c * v.A := by
  have hr := continuous_reachFrame_coordinates n m p c
  apply continuous_eq_on_orbitClosure v
    (fun x => x.1 * ((coordinateEquiv n m p).symm x).reachFrame c)
    (fun x => ((coordinateEquiv n m p).symm x).reachFrame c * v.A)
    (continuous_fst.matrix_mul hr) (hr.matrix_mul continuous_const) ?_ w hw
  intro g
  change conjugate g v.A * (gauge g v).reachFrame c = (gauge g v).reachFrame c * v.A
  rw [reachFrame_gauge, conjugate_mul_rectangular, hR, ← hA, ← Matrix.mul_assoc]

theorem dualReachFrame_state_intertwines_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) (hL : (v.dual.reachFrame d)ᴴ = P)
    (hA : P * v.A = v.A * P)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    (w.dual.reachFrame d)ᴴ * w.A = v.A * (w.dual.reachFrame d)ᴴ := by
  have hd := (dualReachFrame_continuous (n := n) (m := m) (p := p) d).matrix_conjTranspose
  apply continuous_eq_on_orbitClosure v
    (fun x => (((coordinateEquiv n m p).symm x).dual.reachFrame d)ᴴ * x.1)
    (fun x => v.A * (((coordinateEquiv n m p).symm x).dual.reachFrame d)ᴴ)
    (hd.matrix_mul continuous_fst) (continuous_const.matrix_mul hd) ?_ w hw
  intro g
  change ((gauge g v).dual.reachFrame d)ᴴ * conjugate g v.A =
    v.A * ((gauge g v).dual.reachFrame d)ᴴ
  rw [dualReachFrame_adjoint_gauge, rectangular_mul_conjugate, hL, hA, Matrix.mul_assoc]

theorem reachFrame_input_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) (hR : v.reachFrame c = P)
    (hB : P * v.B = v.B)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    w.reachFrame c * v.B = w.B := by
  apply continuous_eq_on_orbitClosure v
    (fun x => ((coordinateEquiv n m p).symm x).reachFrame c * v.B)
    (fun x => x.2.1)
    ((continuous_reachFrame_coordinates n m p c).matrix_mul continuous_const)
    continuous_snd.fst ?_ w hw
  intro g
  change (gauge g v).reachFrame c * v.B = (g : Matrix (Fin n) (Fin n) ℂ) * v.B
  rw [reachFrame_gauge, hR, Matrix.mul_assoc, hB]

theorem dualReachFrame_output_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) (hL : (v.dual.reachFrame d)ᴴ = P)
    (hC : v.C * P = v.C)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    v.C * (w.dual.reachFrame d)ᴴ = w.C := by
  have hd := (dualReachFrame_continuous (n := n) (m := m) (p := p) d).matrix_conjTranspose
  apply continuous_eq_on_orbitClosure v
    (fun x => v.C * (((coordinateEquiv n m p).symm x).dual.reachFrame d)ᴴ)
    (fun x => x.2.2) (continuous_const.matrix_mul hd) continuous_snd.snd ?_ w hw
  intro g
  change v.C * ((gauge g v).dual.reachFrame d)ᴴ =
    v.C * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
  rw [dualReachFrame_adjoint_gauge, hL, ← Matrix.mul_assoc, hC]

theorem balanced_finite_frames_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    ∃ (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ),
      let P := subspaceProjection v.euclideanReachable
      v.reachFrame c = P ∧ v.dual.reachFrame d = P ∧
      ∀ w : KempfNess.Realization n m p, w.coordinates ∈ closure v.orbitSet →
        (w.dual.reachFrame d)ᴴ * w.reachFrame c = P ∧
        w.reachFrame c * P = w.reachFrame c ∧
        P * (w.dual.reachFrame d)ᴴ = (w.dual.reachFrame d)ᴴ ∧
        w.A * w.reachFrame c = w.reachFrame c * v.A ∧
        (w.dual.reachFrame d)ᴴ * w.A = v.A * (w.dual.reachFrame d)ᴴ ∧
        w.reachFrame c * v.B = w.B ∧ v.C * (w.dual.reachFrame d)ᴴ = w.C := by
  obtain ⟨c, d, hc, hd⟩ := balanced_exists_reachFrames_projection v hv
  refine ⟨c, d, hc, hd, ?_⟩
  have hL : (v.dual.reachFrame d)ᴴ = subspaceProjection v.euclideanReachable := by
    rw [hd, (subspaceProjection_hermitian _).eq]
  have hP := subspaceProjection_idempotent v.euclideanReachable
  obtain ⟨hA, hC⟩ := balanced_reachable_projection_reduces v hv
  have hB := subspaceProjection_input _ _ (input_mem_euclideanReachable v)
  intro w hw
  refine ⟨?_, reachFrame_projection_right_on_closure v c _ hc hP w hw,
    dualReachFrame_projection_left_on_closure v d _ hL hP w hw,
    reachFrame_state_intertwines_on_closure v c _ hc hA w hw,
    dualReachFrame_state_intertwines_on_closure v d _ hL hA w hw,
    reachFrame_input_on_closure v c _ hc hB w hw,
    dualReachFrame_output_on_closure v d _ hL hC w hw⟩
  change w.pairedReachAnchor c d = _
  rw [pairedReachAnchor_constant_on_closure v c d w hw, pairedReachAnchor, hL, hc, hP]

end KempfNess.Realization
