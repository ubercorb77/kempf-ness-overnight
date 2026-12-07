import KempfNess.OrbitReachIntertwining
import KempfNess.MatrixOrbitClosure
import KempfNess.SpectralTransport

/-! A constructed autonomous conjugacy preserving the reachable projector at every orbit limit. -/

namespace KempfNess.Realization

open Matrix
open scoped Polynomial

noncomputable def orbitSeparatedAutonomous {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) (t : ℂ) :
    Matrix (Fin n) (Fin n) ℂ := separatedAutonomous v.A (v.pairedReachProjection c d) t

theorem orbitSeparatedAutonomous_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) (t : ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (gauge g v).orbitSeparatedAutonomous c d t = conjugate g (v.orbitSeparatedAutonomous c d t) := by
  unfold orbitSeparatedAutonomous
  rw [pairedReachProjection_gauge]
  exact separatedAutonomous_conjugate g v.A (v.pairedReachProjection c d) t

theorem orbitSeparatedAutonomous_continuous {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) (t : ℂ) :
    Continuous (fun x : Ambient n m p =>
      ((coordinateEquiv n m p).symm x).orbitSeparatedAutonomous c d t) := by
  have hp := pairedReachProjection_continuous c d
  have hq : Continuous (fun x : Ambient n m p =>
      1 - ((coordinateEquiv n m p).symm x).pairedReachProjection c d) := continuous_const.sub hp
  unfold orbitSeparatedAutonomous separatedAutonomous
  exact ((hq.matrix_mul continuous_fst).matrix_mul hq).add (continuous_const.smul hp)

theorem continuous_conjugate_map_on_orbitClosure {n m p : ℕ}
    (v : KempfNess.Realization n m p) (F : Ambient n m p → Matrix (Fin n) (Fin n) ℂ)
    (hF : Continuous F)
    (he : ∀ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      F (gauge g v).coordinates = conjugate g (F v.coordinates))
    (hc : IsClosed (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g (F v.coordinates))))
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, conjugate g (F v.coordinates) = F w.coordinates := by
  have hm : Set.MapsTo F v.orbitSet
      (Set.range (fun g : (Matrix (Fin n) (Fin n) ℂ)ˣ => conjugate g (F v.coordinates))) := by
    rintro x ⟨g, rfl⟩
    exact ⟨g, (he g).symm⟩
  exact hc.closure_subset (hm.closure hF hw)

theorem orbitSeparatedAutonomous_conjugate_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) (t : ℂ)
    (hn : v.orbitSeparatedAutonomous c d t * (v.orbitSeparatedAutonomous c d t)ᴴ =
      (v.orbitSeparatedAutonomous c d t)ᴴ * v.orbitSeparatedAutonomous c d t)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      conjugate g (v.orbitSeparatedAutonomous c d t) = w.orbitSeparatedAutonomous c d t := by
  exact continuous_conjugate_map_on_orbitClosure v
    (fun x => ((coordinateEquiv n m p).symm x).orbitSeparatedAutonomous c d t)
    (orbitSeparatedAutonomous_continuous c d t)
    (orbitSeparatedAutonomous_gauge v c d t)
    (normal_matrix_conjugacy_orbit_closed _ hn) w hw

theorem orbitSeparatedAutonomous_polynomial_on_closure {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (t : ℂ) (q : ℂ[X])
    (hq : Polynomial.aeval (v.orbitSeparatedAutonomous c d t) q = q.eval t • v.pairedReachProjection c d)
    (w : KempfNess.Realization n m p) (hw : w.coordinates ∈ closure v.orbitSet) :
    Polynomial.aeval (w.orbitSeparatedAutonomous c d t) q = q.eval t • w.pairedReachProjection c d := by
  apply continuous_eq_on_orbitClosure v
    (fun x => Polynomial.aeval (((coordinateEquiv n m p).symm x).orbitSeparatedAutonomous c d t) q)
    (fun x => q.eval t • ((coordinateEquiv n m p).symm x).pairedReachProjection c d)
    (q.continuous_aeval.comp (orbitSeparatedAutonomous_continuous c d t))
    (continuous_const.smul (pairedReachProjection_continuous c d)) ?_ w hw
  intro g
  change Polynomial.aeval ((gauge g v).orbitSeparatedAutonomous c d t) q =
    q.eval t • (gauge g v).pairedReachProjection c d
  rw [orbitSeparatedAutonomous_gauge, aeval_conjugate, hq, pairedReachProjection_gauge]
  simp only [conjugate, Matrix.mul_smul, Matrix.smul_mul]

theorem balanced_exists_separating_conjugacy {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (hP : v.pairedReachProjection c d = subspaceProjection v.euclideanReachable) :
    ∃ t : ℂ, ∀ w : KempfNess.Realization n m p, w.coordinates ∈ closure v.orbitSet →
      ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        conjugate g (subspaceProjection v.euclideanReachable) = w.pairedReachProjection c d ∧
        conjugate g (separatedAutonomous v.A (subspaceProjection v.euclideanReachable) t) =
          separatedAutonomous w.A (w.pairedReachProjection c d) t := by
  obtain ⟨q, t, hq0, hqA, hqt⟩ := exists_projection_separating_polynomial v.reachableAutonomous
  have hPP := subspaceProjection_idempotent v.euclideanReachable
  obtain ⟨hAP, hPA⟩ := projection_complement_annihilates v.A _ hPP
  have hqn : Polynomial.aeval (v.orbitSeparatedAutonomous c d t) q =
      q.eval t • subspaceProjection v.euclideanReachable := by
    rw [orbitSeparatedAutonomous, hP]
    change Polynomial.aeval (v.reachableAutonomous + t • subspaceProjection v.euclideanReachable) q = _
    rw [aeval_projection_separation v.reachableAutonomous
      (subspaceProjection v.euclideanReachable) hPP hAP hPA t q, hqA, hq0, sub_zero, zero_add]
  have hq : Polynomial.aeval (v.orbitSeparatedAutonomous c d t) q =
      q.eval t • v.pairedReachProjection c d := by rw [hqn, hP]
  have hn : v.orbitSeparatedAutonomous c d t * (v.orbitSeparatedAutonomous c d t)ᴴ =
      (v.orbitSeparatedAutonomous c d t)ᴴ * v.orbitSeparatedAutonomous c d t := by
    rw [orbitSeparatedAutonomous, hP]
    exact balanced_separatedAutonomous_normal v hv t
  refine ⟨t, ?_⟩
  intro w hw
  obtain ⟨g, hg⟩ := orbitSeparatedAutonomous_conjugate_on_closure v c d t hn w hw
  have hqw := orbitSeparatedAutonomous_polynomial_on_closure v c d t q hq w hw
  have hp : q.eval t • conjugate g (subspaceProjection v.euclideanReachable) =
      q.eval t • w.pairedReachProjection c d := by
    calc
      _ = conjugate g (q.eval t • subspaceProjection v.euclideanReachable) := by
        simp only [conjugate, Matrix.mul_smul, Matrix.smul_mul]
      _ = conjugate g (Polynomial.aeval (v.orbitSeparatedAutonomous c d t) q) := by rw [hqn]
      _ = Polynomial.aeval (conjugate g (v.orbitSeparatedAutonomous c d t)) q :=
        (aeval_conjugate g _ q).symm
      _ = _ := by rw [hg]; exact hqw
  have hp' := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => (q.eval t)⁻¹ • X) hp
  refine ⟨g, ?_, ?_⟩
  · simpa only [smul_smul, inv_mul_cancel₀ hqt, one_smul] using hp'
  · simpa only [orbitSeparatedAutonomous, hP] using hg

end KempfNess.Realization
