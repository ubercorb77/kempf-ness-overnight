import KempfNess.BalancedBlock
import KempfNess.GramNormal

/-! Arbitrary orthogonal projections reduce balanced realizations; their autonomous complement is normal. -/

namespace KempfNess.Realization

open Matrix

theorem hermitian_idempotent_eigenvalues {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.IsHermitian) (hid : P * P = P) (i : Fin n) :
    hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
  have hd : conjugate (eigenGauge hP)⁻¹ P =
      Matrix.diagonal (fun j => (hP.eigenvalues j : ℂ)) := by
    unfold conjugate
    rw [inv_inv, ← eigenGauge_unitary hP]
    exact hP.star_mul_self_mul_eq_diagonal
  have hh := congrArg (conjugate (eigenGauge hP)⁻¹) hid
  rw [← conjugate_mul, hd] at hh
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hh
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at he
  have hr : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by
    exact_mod_cast he
  have hz : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem hermitian_projection_unitary_coordinates {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian) (hid : P * P = P) :
    ∃ (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (S : Finset (Fin n)),
      (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑u⁻¹ ∧
        P = conjugate u (coordinateProjection S) := by
  classical
  let S := Finset.univ.filter (fun i => hP.eigenvalues i = 1)
  have hd : coordinateProjection S = Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by
    unfold coordinateProjection
    apply congrArg Matrix.diagonal
    funext i
    rcases hermitian_idempotent_eigenvalues P hP hid i with hi | hi
    · simp [S, hi]
    · simp [S, hi]
  refine ⟨eigenGauge hP, S, eigenGauge_unitary hP, ?_⟩
  rw [hd]
  exact hP.spectral_theorem

theorem conjugate_mul_rectangular {n q : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (P : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin q) ℂ) :
    conjugate u P * ((u : Matrix (Fin n) (Fin n) ℂ) * B) =
      (u : Matrix (Fin n) (Fin n) ℂ) * (P * B) := by
  simp only [conjugate, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) (↑u : Matrix (Fin n) (Fin n) ℂ),
    Units.inv_mul, Matrix.one_mul]

theorem rectangular_mul_conjugate {n q : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (P : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin q) (Fin n) ℂ) :
    (C * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)) * conjugate u P =
      (C * P) * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [conjugate, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) (↑u : Matrix (Fin n) (Fin n) ℂ),
    Units.inv_mul, Matrix.one_mul]

theorem balanced_orthogonal_input_projection_reduces {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian) (hid : P * P = P)
    (hA : v.A * P = P * v.A * P) (hB : P * v.B = v.B) :
    P * v.A = v.A * P ∧ v.C * P = v.C := by
  obtain ⟨u, S, hu, hPu⟩ := hermitian_projection_unitary_coordinates P hP hid
  let w := gauge u⁻¹ v
  have hw : w.MomentZero := momentZero_gauge_unitary v hv u⁻¹ (unitary_inverse u hu)
  have hD : conjugate u⁻¹ P = coordinateProjection S := by
    rw [hPu, GramNormal.conjugate_inverse_cancel]
  have hAw : w.A * coordinateProjection S = coordinateProjection S * w.A * coordinateProjection S := by
    have h := congrArg (conjugate u⁻¹) hA
    simpa only [← conjugate_mul, hD, w, gauge] using h
  have hBw : coordinateProjection S * w.B = w.B := by
    change coordinateProjection S * ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B) = _
    rw [← hD, conjugate_mul_rectangular, hB]
    rfl
  obtain ⟨ha, hc⟩ := balanced_coordinate_projection_reduces w hw S hAw hBw
  constructor
  · have h := congrArg (conjugate u) ha
    simpa only [← conjugate_mul, ← hPu, w, gauge, GramNormal.conjugate_cancel_inverse] using h
  · have h : v.C * P * (↑(u⁻¹)⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
        v.C * (↑(u⁻¹)⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
      simpa only [w, gauge, ← hD, rectangular_mul_conjugate] using hc
    have he := congrArg (fun M : Matrix (Fin p) (Fin n) ℂ =>
      M * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)) h
    simpa only [inv_inv, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using he

theorem balanced_orthogonal_output_projection_reduces {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian) (hid : P * P = P)
    (hA : P * v.A = P * v.A * P) (hC : v.C * P = v.C) :
    P * v.A = v.A * P ∧ P * v.B = v.B := by
  have hd : v.dual.MomentZero := by
    unfold MomentZero at hv ⊢
    rw [moment_dual, hv, neg_zero]
  have hAd : v.dual.A * P = P * v.dual.A * P := by
    simpa only [dual, Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hA
  have hBd : P * v.dual.B = v.dual.B := by
    simpa only [dual, Matrix.conjTranspose_mul, hP.eq] using congrArg Matrix.conjTranspose hC
  obtain ⟨ha, hb⟩ := balanced_orthogonal_input_projection_reduces v.dual hd P hP hid hAd hBd
  constructor
  · simpa only [dual, Matrix.conjTranspose_mul, hP.eq, Matrix.conjTranspose_conjTranspose] using
      (congrArg Matrix.conjTranspose ha).symm
  · simpa only [dual, Matrix.conjTranspose_mul, hP.eq, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hb

theorem balanced_input_complement_normal {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.MomentZero)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian) (hid : P * P = P)
    (hA : v.A * P = P * v.A * P) (hB : P * v.B = v.B) :
    let Q := 1 - P
    Q * v.B = 0 ∧ v.C * Q = 0 ∧
      (Q * v.A * Q) * (Q * v.A * Q)ᴴ = (Q * v.A * Q)ᴴ * (Q * v.A * Q) := by
  obtain ⟨ha, hc⟩ := balanced_orthogonal_input_projection_reduces v hv P hP hid hA hB
  let Q : Matrix (Fin n) (Fin n) ℂ := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hP.eq]
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    noncomm_ring [hid]
  have hQA : Q * v.A = v.A * Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ha]
  have hQB : Q * v.B = 0 := by
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, hB, sub_self]
  have hCQ : v.C * Q = 0 := by
    simp only [Q, Matrix.mul_sub, Matrix.mul_one, hc, sub_self]
  have hD : Q * v.A * Q = Q * v.A := by
    rw [Matrix.mul_assoc, ← hQA, ← Matrix.mul_assoc, hQQ]
  have hD' : Q * v.A * Q = v.A * Q := hD.trans hQA
  have hb0 : Q * (v.B * v.Bᴴ) * Q = 0 := by
    rw [← Matrix.mul_assoc Q v.B, hQB, Matrix.zero_mul, Matrix.zero_mul]
  have hc0 : Q * (v.Cᴴ * v.C) * Q = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hCQ, Matrix.mul_zero, Matrix.mul_zero]
  have hm : Q * (v.A * v.Aᴴ) * Q = Q * (v.Aᴴ * v.A) * Q := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => Q * M * Q)
      (show v.moment = 0 from hv)
    simp only [moment, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
      hb0, hc0, add_zero, sub_zero, Matrix.mul_zero, Matrix.zero_mul] at h
    exact sub_eq_zero.mp h
  refine ⟨hQB, hCQ, ?_⟩
  calc
    (Q * v.A * Q) * (Q * v.A * Q)ᴴ = Q * (v.A * v.Aᴴ) * Q := by
      rw [hD, Matrix.conjTranspose_mul, hQh]
      simp only [Matrix.mul_assoc]
    _ = Q * (v.Aᴴ * v.A) * Q := hm
    _ = (Q * v.A * Q)ᴴ * (Q * v.A * Q) := by
      rw [hD', Matrix.conjTranspose_mul, hQh]
      simp only [Matrix.mul_assoc]

end KempfNess.Realization
