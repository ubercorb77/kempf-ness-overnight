import KempfNess.MetricSpectralParity

/-! Native derivatives and the exact rational-transfer residues connect the source lifts to pole/residue variation. -/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable def symmetricSpectralFamilyLinear {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] Ambient n 1 1 where
  toFun x := (symmetricSpectralFamily g x.1 x.2).coordinates
  map_add' x y := by
    apply Prod.ext
    · change (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (x.1 + y.1) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
        (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal x.1 * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) +
        (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal y.1 * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      have hd : Matrix.diagonal (x.1 + y.1) = Matrix.diagonal x.1 + Matrix.diagonal y.1 :=
        (Matrix.diagonal_add x.1 y.1).symm
      rw [hd, Matrix.mul_add, Matrix.add_mul]
    · apply Prod.ext
      · change (g : Matrix (Fin n) (Fin n) ℂ) *
          (Matrix.of (fun i (_ : Fin 1) => x.2 i) + Matrix.of (fun i (_ : Fin 1) => y.2 i)) =
          (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.of (fun i (_ : Fin 1) => x.2 i) +
          (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.of (fun i (_ : Fin 1) => y.2 i)
        rw [Matrix.mul_add]
      · change (Matrix.of (fun (_ : Fin 1) i => x.2 i) + Matrix.of (fun (_ : Fin 1) i => y.2 i)) *
          (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
          Matrix.of (fun (_ : Fin 1) i => x.2 i) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) +
          Matrix.of (fun (_ : Fin 1) i => y.2 i) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
        rw [Matrix.add_mul]
  map_smul' c x := by
    apply Prod.ext
    · change (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (c • x.1) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
        c • ((g : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal x.1 * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
      rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    · apply Prod.ext
      · change (g : Matrix (Fin n) (Fin n) ℂ) *
          (c • Matrix.of (fun i (_ : Fin 1) => x.2 i)) =
          c • ((g : Matrix (Fin n) (Fin n) ℂ) * Matrix.of (fun i (_ : Fin 1) => x.2 i))
        rw [Matrix.mul_smul]
      · change (c • Matrix.of (fun (_ : Fin 1) i => x.2 i)) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
          c • (Matrix.of (fun (_ : Fin 1) i => x.2 i) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
        rw [Matrix.smul_mul]

set_option maxHeartbeats 800000 in
theorem symmetricSpectralFamily_line_hasDerivAt {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l psi dl dp : Fin n → ℂ) :
    HasDerivAt (fun z : ℂ => (symmetricSpectralFamily g (l + z • dl) (psi + z • dp)).coordinates)
      (symmetricSpectralFamily g dl dp).coordinates 0 := by
  let F : ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] Ambient n 1 1 :=
    (symmetricSpectralFamilyLinear g).toContinuousLinearMap
  have hd : HasDerivAt (fun z : ℂ => (l + z • dl, psi + z • dp)) (dl, dp) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).smul_const dl).const_add l).prodMk
      (((hasDerivAt_id (0 : ℂ)).smul_const dp).const_add psi)
  have he := F.hasFDerivAt.comp_hasDerivAt 0 hd
  exact he

theorem symmetricSpectralFamily_transfer {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l psi : Fin n → ℂ) :
    (symmetricSpectralFamily g l psi).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (psi i ^ 2) / (RatFunc.X - RatFunc.C (l i)) := by
  rw [symmetricSpectralFamily, rationalTransfer_gauge]
  simpa [Conformal.modalResidue, pow_two] using
    Conformal.diagonal_transfer_residues
      (KempfNess.Realization.mk (Matrix.diagonal l)
        (fun i (_ : Fin 1) => psi i) (fun (_ : Fin 1) i => psi i)) l rfl 0 0

theorem spectral_residue_line_derivative (psi dR : ℂ) (hp : psi ≠ 0) :
    HasDerivAt (fun z : ℂ => (psi + z * (dR / (2 * psi))) ^ 2) dR 0 := by
  have h : HasDerivAt (fun z : ℂ => psi + z * (dR / (2 * psi)))
      (dR / (2 * psi)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (dR / (2 * psi))).const_add psi
  convert h.pow 2 using 1
  norm_num
  field_simp [hp]

end KempfNess.Realization
