import KempfNess.MetricTwo

/-! Nonzero source residue coupling proves exact rank one of the actual metric correction. -/

namespace KempfNess.MetricTwo

open Matrix Realization

theorem even_zero_state_pairing {n m : ℕ}
    (u w : KempfNess.Realization n m m) (hu : u.transpose = u)
    (hw : w.transpose = w) (hA : u.A = 0) :
    u.frobenius w = 2 * KempfNess.frobenius u.B w.B := by
  have hCu : u.C = u.Bᵀ := (congrArg KempfNess.Realization.C hu).symm
  have hCw : w.C = w.Bᵀ := (congrArg KempfNess.Realization.C hw).symm
  rw [Realization.frobenius, hA, hCu, hCw, KempfNess.frobenius_transpose]
  have hz : KempfNess.frobenius (0 : Matrix (Fin n) (Fin n) ℂ) w.A = 0 := by
    simp [KempfNess.frobenius]
  rw [hz]
  ring

theorem residue_coupling (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ))
    (l psi : Fin 2 → ℂ) (i : Fin 2) :
    (spectralCoordinateLift g psi (Sum.inr i)).frobenius
      ((symmetricSpectralFamily g l psi).orbitTangent generator) =
    2 * star ((2 * psi i)⁻¹) *
      (((g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * generator *
        (g : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ psi) i := by
  rw [even_zero_state_pairing _ _ (spectralCoordinateLift_transpose g hg psi _)
    (orbitTangent_skew_even _ (symmetricSpectralFamily_transpose g hg l psi)
      generator generator_transpose)
    (by
      change (g : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun _ : Fin 2 => (0 : ℂ)) *
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = 0
      rw [Matrix.diagonal_zero, mul_zero, zero_mul])]
  change 2 * KempfNess.frobenius
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of (fun a (_ : Fin 1) =>
      Pi.single i ((2 * psi i)⁻¹) a))
    (generator * ((g : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of (fun a (_ : Fin 1) => psi a))) = _
  rw [KempfNess.frobenius_mul_left]
  have he : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
      (generator * ((g : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of (fun a (_ : Fin 1) => psi a))) =
      ((g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * generator *
        (g : Matrix (Fin 2) (Fin 2) ℂ)) * Matrix.of (fun a (_ : Fin 1) => psi a) := by
    simp only [Matrix.mul_assoc]
  rw [he]
  simp [KempfNess.frobenius, Pi.single_apply, apply_ite, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, mul_assoc]
  left
  ring

theorem residue_coupling_nonzero (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ))
    (l psi : Fin 2 → ℂ) (hpsi : ∀ i, psi i ≠ 0) :
    ∃ i : Fin 2, (spectralCoordinateLift g psi (Sum.inr i)).frobenius
      ((symmetricSpectralFamily g l psi).orbitTangent generator) ≠ 0 := by
  by_contra h
  push_neg at h
  have hM : (((g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * generator *
      (g : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ psi) = 0 := by
    funext i
    have he := h i
    rw [residue_coupling g hg l psi i] at he
    have hp : 2 * star ((2 * psi i)⁻¹) ≠ (0 : ℂ) := by
      apply mul_ne_zero (by norm_num)
      exact star_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) (hpsi i)))
    exact (mul_eq_zero.mp he).resolve_left hp
  have h0 : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ
      (generator *ᵥ ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psi)) = 0 := by
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hM
  have hJ : generator *ᵥ ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psi) = 0 := by
    have he := congrArg (fun y => (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ y) h0
    dsimp only at he
    rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, Units.mul_inv,
      Matrix.conjTranspose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at he
    exact he
  have hG : (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psi = 0 := by
    have he := congrArg (fun y => generator *ᵥ y) hJ
    dsimp only at he
    rw [Matrix.mulVec_mulVec, generator_square, Matrix.neg_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at he
    exact neg_eq_zero.mp he
  have hz : psi = 0 := by
    have he := congrArg (fun y => (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y) hG
    dsimp only at he
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at he
    exact he
  exact hpsi 0 (congrFun hz 0)

noncomputable def correction {m : ℕ} {ι : Type*}
    (v : KempfNess.Realization 2 m m) (hc : v.Controllable)
    (w : ι → KempfNess.Realization 2 m m) : Matrix ι ι ℂ := fun i j =>
  (w i).frobenius (w j) - (v.horizontalProjection hc (w i)).frobenius
    (v.horizontalProjection hc (w j))

theorem correction_outer {m : ℕ} {ι : Type*}
    (v : KempfNess.Realization 2 m m) (hc : v.Controllable) (hv : v.transpose = v)
    (w : ι → KempfNess.Realization 2 m m) (hw : ∀ i, (w i).transpose = w i) :
    correction v hc w = Matrix.vecMulVec
      (fun i => (w i).frobenius (v.orbitTangent generator) /
        (v.orbitTangent generator).frobenius (v.orbitTangent generator))
      (fun j => (v.orbitTangent generator).frobenius (w j)) := by
  ext i j
  rw [correction, horizontal_pairing_formula v (w i) (w j) hc hv (hw i) (hw j)]
  simp only [Matrix.vecMulVec_apply]
  field_simp [generator_pairing_ne_zero v hc]

theorem outer_rank_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (c : α → ℂ) (r : β → ℂ) (a : α) (b : β) (hc : c a ≠ 0) (hr : r b ≠ 0) :
    (Matrix.vecMulVec c r).rank = 1 := by
  have hle := Matrix.rank_vecMulVec_le c r
  have hne : (Matrix.vecMulVec c r).rank ≠ 0 := by
    intro hz
    have he : LinearMap.range (Matrix.vecMulVec c r).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hz
    have hm : (Matrix.vecMulVec c r).col b ∈
        LinearMap.range (Matrix.vecMulVec c r).mulVecLin :=
      ⟨Pi.single b 1, by simpa only [Matrix.mulVecLin_apply] using Matrix.mulVec_single_one _ _⟩
    rw [he, Submodule.mem_bot] at hm
    exact mul_ne_zero hc hr (congrFun hm a)
  omega

theorem correction_rank_one {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : KempfNess.Realization 2 m m) (hc : v.Controllable) (hv : v.transpose = v)
    (w : ι → KempfNess.Realization 2 m m) (hw : ∀ i, (w i).transpose = w i)
    (hne : ∃ i, (w i).frobenius (v.orbitTangent generator) ≠ 0) :
    (correction v hc w).rank = 1 := by
  obtain ⟨i, hi⟩ := hne
  rw [correction_outer v hc hv w hw]
  apply outer_rank_one _ _ i i
  · exact div_ne_zero hi (generator_pairing_ne_zero v hc)
  · intro hz
    have he := Realization.frobenius_star_comm (w i) (v.orbitTangent generator)
    rw [hz, star_eq_zero] at he
    exact hi he

theorem spectral_correction_rank_one (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ))
    (l psi : Fin 2 → ℂ) (hl : Function.Injective l) (hpsi : ∀ i, psi i ≠ 0) :
    (correction (symmetricSpectralFamily g l psi)
      (symmetricSpectralFamily_minimal g l psi hl hpsi).1 (spectralCoordinateLift g psi)).rank = 1 := by
  apply correction_rank_one _ _ (symmetricSpectralFamily_transpose g hg l psi)
    _ (spectralCoordinateLift_transpose g hg psi)
  obtain ⟨i, hi⟩ := residue_coupling_nonzero g hg l psi hpsi
  exact ⟨Sum.inr i, hi⟩

end KempfNess.MetricTwo
