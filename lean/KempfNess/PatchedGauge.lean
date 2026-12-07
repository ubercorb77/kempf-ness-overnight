import KempfNess.Gauge

/-! An explicit invertible patched gauge and sufficient conditions for transporting the entire realization. -/

namespace KempfNess.Realization

open Matrix

theorem exists_patched_gauge {n : ℕ}
    (P R L : Matrix (Fin n) (Fin n) ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : P * P = P) (hRP : R * P = R) (hPL : P * L = L)
    (hLR : L * R = P) (hg : conjugate g P = R * L) :
    ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (u : Matrix (Fin n) (Fin n) ℂ) = R + (g : Matrix (Fin n) (Fin n) ℂ) * (1 - P) ∧
      (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) = L + (1 - P) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  let Q := 1 - P
  let G : Matrix (Fin n) (Fin n) ℂ := g
  let I : Matrix (Fin n) (Fin n) ℂ := ↑g⁻¹
  have hGI : G * I = 1 := Units.mul_inv g
  have hIG : I * G = 1 := Units.inv_mul g
  change G * P * I = R * L at hg
  have hQ : Q * Q = Q := by
    calc
      _ = 1 - P - P + P * P := by dsimp [Q]; noncomm_ring
      _ = Q := by rw [hP]; dsimp [Q]; abel
  have hRQ : R * Q = 0 := by dsimp [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hRP, sub_self]
  have hQL : Q * L = 0 := by dsimp [Q]; rw [Matrix.sub_mul, Matrix.one_mul, hPL, sub_self]
  have hLPL : L * (R * L) = L := by rw [← Matrix.mul_assoc, hLR, hPL]
  have hRPR : (R * L) * R = R := by rw [Matrix.mul_assoc, hLR, hRP]
  have hGP : G * P = (R * L) * G := by
    calc
      _ = (G * P * I) * G := by rw [Matrix.mul_assoc (G * P), hIG, Matrix.mul_one]
      _ = _ := by rw [hg]
  have hIP : I * (R * L) = P * I := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hIG, Matrix.one_mul]
  have hcross₁ : L * (G * Q) = 0 := by
    calc
      _ = L * G - L * (G * P) := by dsimp [Q]; noncomm_ring
      _ = L * G - (L * (R * L)) * G := by rw [hGP, ← Matrix.mul_assoc]
      _ = 0 := by rw [hLPL, sub_self]
  have hcross₂ : (Q * I) * R = 0 := by
    calc
      _ = I * R - (P * I) * R := by dsimp [Q]; noncomm_ring
      _ = I * R - I * ((R * L) * R) := by rw [← hIP, Matrix.mul_assoc]
      _ = 0 := by rw [hRPR, sub_self]
  have hU : (R + G * Q) * (L + Q * I) = 1 := by
    have h₁ : R * (Q * I) = 0 := by rw [← Matrix.mul_assoc, hRQ, Matrix.zero_mul]
    have h₂ : (G * Q) * L = 0 := by rw [Matrix.mul_assoc, hQL, Matrix.mul_zero]
    have h₃ : (G * Q) * (Q * I) = 1 - R * L := by
      calc
        _ = G * (Q * Q) * I := by simp only [Matrix.mul_assoc]
        _ = G * Q * I := by rw [hQ]
        _ = G * I - G * P * I := by dsimp [Q]; noncomm_ring
        _ = 1 - R * L := by rw [hGI, hg]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h₁, h₂, h₃, add_zero, zero_add]
    abel
  have hV : (L + Q * I) * (R + G * Q) = 1 := by
    have h₃ : (Q * I) * (G * Q) = Q := by
      calc
        _ = Q * (I * G) * Q := by simp only [Matrix.mul_assoc]
        _ = Q := by rw [hIG, Matrix.mul_one, hQ]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hcross₁, hcross₂, h₃,
      add_zero, zero_add, hLR]
    dsimp [Q]
    abel
  exact ⟨⟨R + G * Q, L + Q * I, hU, hV⟩, rfl, rfl⟩

end KempfNess.Realization

namespace KempfNess.Realization

open Matrix

theorem exists_gauge_of_projection_frames {n m p : ℕ}
    (v w : KempfNess.Realization n m p)
    (P R L : Matrix (Fin n) (Fin n) ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hP : P * P = P) (hRP : R * P = R) (hPL : P * L = L)
    (hLR : L * R = P) (hg : conjugate g P = R * L)
    (hAR : R * v.A = w.A * R)
    (hAQ : ((g : Matrix (Fin n) (Fin n) ℂ) * (1 - P)) * v.A =
      w.A * ((g : Matrix (Fin n) (Fin n) ℂ) * (1 - P)))
    (hPB : P * v.B = v.B) (hCP : v.C * P = v.C)
    (hRB : R * v.B = w.B) (hCL : v.C * L = w.C) :
    ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ, gauge u v = w := by
  obtain ⟨u, hu, hi⟩ := exists_patched_gauge P R L g hP hRP hPL hLR hg
  have ha : (u : Matrix (Fin n) (Fin n) ℂ) * v.A = w.A * (u : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hu, Matrix.add_mul, Matrix.mul_add, hAR, hAQ]
  have hb : (u : Matrix (Fin n) (Fin n) ℂ) * v.B = w.B := by
    have hz : (1 - P) * v.B = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPB, sub_self]
    rw [hu, Matrix.add_mul, Matrix.mul_assoc, hz, Matrix.mul_zero, add_zero, hRB]
  have hc : v.C * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) = w.C := by
    have hz : v.C * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hCP, sub_self]
    rw [hi, Matrix.mul_add, ← Matrix.mul_assoc, hz, Matrix.zero_mul, add_zero, hCL]
  refine ⟨u, ?_⟩
  calc
    gauge u v = ⟨w.A, w.B, w.C⟩ := by
      unfold gauge conjugate
      rw [ha, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, hb, hc]
    _ = w := by cases w; rfl

end KempfNess.Realization

