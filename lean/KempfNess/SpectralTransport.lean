import KempfNess.SpectralSeparation

/-! Separated conjugacy preserving the projector intertwines the complementary dynamics. -/

namespace KempfNess.Realization

open Matrix

theorem separatedAutonomous_conjugate {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A P : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    separatedAutonomous (conjugate g A) (conjugate g P) t =
      conjugate g (separatedAutonomous A P t) := by
  have hc : 1 - conjugate g P = conjugate g (1 - P) := by
    simp only [conjugate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
  rw [separatedAutonomous, hc, conjugate_mul, conjugate_mul]
  simp only [separatedAutonomous, conjugate, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

theorem separatedAutonomous_mul_complement {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) ℂ) (hP : P * P = P)
    (hPA : P * A = A * P) (t : ℂ) :
    separatedAutonomous A P t * (1 - P) = A * (1 - P) := by
  let Q := 1 - P
  have hQ : Q * Q = Q := by dsimp only [Q]; noncomm_ring [hP]
  have hPQ : P * Q = 0 := by dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  have hQA : Q * A = A * Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPA]
  change (Q * A * Q + t • P) * Q = A * Q
  rw [Matrix.add_mul, Matrix.smul_mul, hPQ, smul_zero, add_zero,
    Matrix.mul_assoc, hQ, hQA, Matrix.mul_assoc, hQ]

theorem conjugate_eq_intertwines {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A B : Matrix (Fin n) (Fin n) ℂ) (h : conjugate g A = B) :
    (g : Matrix (Fin n) (Fin n) ℂ) * A = B * (g : Matrix (Fin n) (Fin n) ℂ) := by
  have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X * (g : Matrix (Fin n) (Fin n) ℂ)) h
  simpa only [conjugate, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] using he

theorem separated_conjugacy_complement_intertwines {n : ℕ}
    (A B P S : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P) (hS : S * S = S)
    (hPA : P * A = A * P) (hSB : S * B = B * S)
    (t : ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hgP : conjugate g P = S)
    (hgD : conjugate g (separatedAutonomous A P t) = separatedAutonomous B S t) :
    ((g : Matrix (Fin n) (Fin n) ℂ) * (1 - P)) * A =
      B * ((g : Matrix (Fin n) (Fin n) ℂ) * (1 - P)) := by
  have hGP := conjugate_eq_intertwines g P S hgP
  have hGD := conjugate_eq_intertwines g _ _ hgD
  have hGQ : (g : Matrix (Fin n) (Fin n) ℂ) * (1 - P) =
      (1 - S) * (g : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hGP]
  have hQA : (1 - P) * A = A * (1 - P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPA]
  calc
    _ = (g : Matrix (Fin n) (Fin n) ℂ) * (A * (1 - P)) := by rw [Matrix.mul_assoc, hQA]
    _ = (g : Matrix (Fin n) (Fin n) ℂ) * (separatedAutonomous A P t * (1 - P)) := by
      rw [separatedAutonomous_mul_complement A P hP hPA t]
    _ = separatedAutonomous B S t * ((g : Matrix (Fin n) (Fin n) ℂ) * (1 - P)) := by
      rw [← Matrix.mul_assoc, hGD, Matrix.mul_assoc]
    _ = separatedAutonomous B S t * ((1 - S) * (g : Matrix (Fin n) (Fin n) ℂ)) := by rw [hGQ]
    _ = B * ((1 - S) * (g : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [← Matrix.mul_assoc, separatedAutonomous_mul_complement B S hS hSB t, Matrix.mul_assoc]
    _ = _ := by rw [hGQ]

end KempfNess.Realization
