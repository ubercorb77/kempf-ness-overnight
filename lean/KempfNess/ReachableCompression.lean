import KempfNess.ReachableFrame

/-! An actual smaller balanced minimal realization with intertwining states and preserved Markov data. -/

namespace KempfNess.Realization

open Matrix

noncomputable def compressRealization {n r m p : ℕ} (v : KempfNess.Realization n m p)
    (E : Matrix (Fin n) (Fin r) ℂ) : KempfNess.Realization r m p where
  A := Eᴴ * v.A * E
  B := Eᴴ * v.B
  C := v.C * E

theorem compression_intertwines {n r m p : ℕ} (v : KempfNess.Realization n m p)
    (E : Matrix (Fin n) (Fin r) ℂ) (hE : Eᴴ * E = 1)
    (hA : (E * Eᴴ) * v.A = v.A * (E * Eᴴ)) :
    E * (compressRealization v E).A = v.A * E ∧
      (compressRealization v E).A * Eᴴ = Eᴴ * v.A := by
  constructor
  · change E * (Eᴴ * v.A * E) = v.A * E
    calc
      _ = (E * Eᴴ) * v.A * E := by simp only [Matrix.mul_assoc]
      _ = v.A * (E * Eᴴ) * E := by rw [hA]
      _ = v.A * E := by simp only [Matrix.mul_assoc, hE, Matrix.mul_one]
  · change (Eᴴ * v.A * E) * Eᴴ = Eᴴ * v.A
    calc
      _ = Eᴴ * (v.A * (E * Eᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * ((E * Eᴴ) * v.A) := by rw [← hA]
      _ = (Eᴴ * E) * Eᴴ * v.A := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * v.A := by rw [hE, Matrix.one_mul]

theorem compression_moment {n r m p : ℕ} (v : KempfNess.Realization n m p)
    (E : Matrix (Fin n) (Fin r) ℂ) (hE : Eᴴ * E = 1)
    (hA : (E * Eᴴ) * v.A = v.A * (E * Eᴴ)) :
    (compressRealization v E).moment = Eᴴ * v.moment * E := by
  let w := compressRealization v E
  obtain ⟨ha, ha'⟩ := compression_intertwines v E hE hA
  have hstar : E * w.Aᴴ = v.Aᴴ * E := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose ha'
  have hwstar : w.Aᴴ = Eᴴ * v.Aᴴ * E := by
    simp only [w, compressRealization, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h1 : w.A * w.Aᴴ = Eᴴ * (v.A * v.Aᴴ) * E := by
    change (Eᴴ * v.A * E) * w.Aᴴ = _
    rw [Matrix.mul_assoc (Eᴴ * v.A) E, hstar]
    simp only [Matrix.mul_assoc]
  have h2 : w.Aᴴ * w.A = Eᴴ * (v.Aᴴ * v.A) * E := by
    rw [hwstar, Matrix.mul_assoc (Eᴴ * v.Aᴴ) E, ha]
    simp only [Matrix.mul_assoc]
  have hB : w.B * w.Bᴴ = Eᴴ * (v.B * v.Bᴴ) * E := by
    simp only [w, compressRealization, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hC : w.Cᴴ * w.C = Eᴴ * (v.Cᴴ * v.C) * E := by
    simp only [w, compressRealization, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change w.moment = _
  simp only [moment, h1, h2, hB, hC, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul]

theorem compression_balanced {n r m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.MomentZero) (E : Matrix (Fin n) (Fin r) ℂ) (hE : Eᴴ * E = 1)
    (hA : (E * Eᴴ) * v.A = v.A * (E * Eᴴ)) :
    (compressRealization v E).MomentZero := by
  change (compressRealization v E).moment = 0
  rw [compression_moment v E hE hA, show v.moment = 0 from hv,
    Matrix.mul_zero, Matrix.zero_mul]

noncomputable def reachableCompression {n m p : ℕ} (v : KempfNess.Realization n m p) :
    KempfNess.Realization (Module.finrank ℂ v.euclideanReachable) m p :=
  compressRealization v (subspaceFrame v.euclideanReachable)

theorem reachableCompression_intertwines {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    subspaceFrame v.euclideanReachable * v.reachableCompression.A =
      v.A * subspaceFrame v.euclideanReachable ∧
    v.reachableCompression.A * (subspaceFrame v.euclideanReachable)ᴴ =
      (subspaceFrame v.euclideanReachable)ᴴ * v.A := by
  apply compression_intertwines v _ (subspaceFrame_leftInverse _)
  rw [subspaceFrame_projection]
  exact (balanced_reachable_projection_reduces v hv).1

theorem reachableCompression_balanced {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.reachableCompression.MomentZero := by
  apply compression_balanced v hv _ (subspaceFrame_leftInverse _)
  rw [subspaceFrame_projection]
  exact (balanced_reachable_projection_reduces v hv).1

theorem reachableCompression_input {n m p : ℕ} (v : KempfNess.Realization n m p) :
    subspaceFrame v.euclideanReachable * v.reachableCompression.B = v.B := by
  change subspaceFrame v.euclideanReachable * ((subspaceFrame v.euclideanReachable)ᴴ * v.B) = _
  rw [← Matrix.mul_assoc, subspaceFrame_projection]
  exact subspaceProjection_input _ _ (input_mem_euclideanReachable v)

theorem reachableCompression_powers {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) (k : ℕ) :
    subspaceFrame v.euclideanReachable * v.reachableCompression.A ^ k =
      v.A ^ k * subspaceFrame v.euclideanReachable := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      (reachableCompression_intertwines v hv).1, ← Matrix.mul_assoc, ← pow_succ]

theorem reachableCompression_markov {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) (k : ℕ) :
    v.reachableCompression.markov k = v.markov k := by
  change (v.C * subspaceFrame v.euclideanReachable) * v.reachableCompression.A ^ k *
    v.reachableCompression.B = (v.C * v.A ^ k) * v.B
  rw [Matrix.mul_assoc v.C, reachableCompression_powers v hv,
    ← Matrix.mul_assoc, Matrix.mul_assoc, reachableCompression_input]

theorem reachableCompression_observable {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.reachableCompression.Observable := by
  intro x hx
  have hy : subspaceFrame v.euclideanReachable *ᵥ x = 0 :=
    balanced_observation_injective_on_reachable v hv _
      (subspaceFrame_mulVec_mem _ x) (by
        intro k
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← reachableCompression_powers v hv,
          ← Matrix.mul_assoc]
        exact hx k)
  have h := congrArg (fun y => (subspaceFrame v.euclideanReachable)ᴴ *ᵥ y) hy
  dsimp only at h
  rw [Matrix.mulVec_mulVec, subspaceFrame_leftInverse, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem reachableCompression_minimal {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero) :
    v.reachableCompression.Minimal := by
  have ho := reachableCompression_observable v hv
  exact ⟨(balanced_controllable_iff_observable _ (reachableCompression_balanced v hv)).mpr ho, ho⟩

end KempfNess.Realization
