import KempfNess.SymmetricFrameDomain

/-! Complex orthogonal transport of the skew-matrix and vector image. -/

namespace KempfNess.SymmetricFrame

open Matrix Realization

theorem skewEntries_extract {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᵀ = -X) : Cayley.skewEntries (fun a : Cayley.Coordinate n => X a.val.1 a.val.2) = X := by
  ext i j
  have hs : X j i = -X i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hX
  rcases lt_trichotomy i j with h | h | h
  · simp [Cayley.skewEntries, h]
  · subst j
    have hz : X i i = 0 := by linear_combination (1/2 : ℂ) * hs
    simp [Cayley.skewEntries, hz]
  · simp [Cayley.skewEntries, h, not_lt_of_ge h.le, hs]

theorem skewEntries_add {n : ℕ} (x y : Cayley.Coordinate n → ℂ) :
    Cayley.skewEntries (x+y) = Cayley.skewEntries x + Cayley.skewEntries y := by
  ext i j
  simp only [Cayley.skewEntries, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> ring

theorem skewEntries_smul {n : ℕ} (z : ℂ) (x : Cayley.Coordinate n → ℂ) :
    Cayley.skewEntries (z • x) = z • Cayley.skewEntries x := by
  ext i j
  simp only [Cayley.skewEntries, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

def oddSkew {n : ℕ} (x : Index n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Cayley.skewEntries (fun a => x (.inl a))

def oddColumn {n : ℕ} (x : Index n → ℂ) : Fin n → ℂ := fun i => x (.inr i)

noncomputable def codomainLinear {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Index n → ℂ) →ₗ[ℂ] (Index n → ℂ) where
  toFun x a := match a with
    | .inl a => (conjugate g (oddSkew x)) a.val.1 a.val.2
    | .inr i => ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ oddColumn x) i
  map_add' x y := by
    have hk : oddSkew (x+y) = oddSkew x + oddSkew y :=
      skewEntries_add (fun a => x (.inl a)) (fun a => y (.inl a))
    funext a
    rcases a with a | i
    · simp only [hk, conjugate, Matrix.mul_add, Matrix.add_mul, Pi.add_apply, Matrix.add_apply]
    · exact congrFun (Matrix.mulVec_add _ (oddColumn x) (oddColumn y)) i
  map_smul' z x := by
    have hk : oddSkew (z • x) = z • oddSkew x :=
      skewEntries_smul z (fun a => x (.inl a))
    funext a
    rcases a with a | i
    · simp only [hk, conjugate, Matrix.mul_smul, Matrix.smul_mul,
        Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    · exact congrFun (Matrix.mulVec_smul _ z (oddColumn x)) i

noncomputable def codomainMatrix {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Index n) (Index n) ℂ := LinearMap.toMatrix' (codomainLinear g)

theorem codomainMatrix_mulVec {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (x : Index n → ℂ) :
    codomainMatrix g *ᵥ x = codomainLinear g x := LinearMap.toMatrix'_mulVec _ x

theorem oddSkew_codomainMatrix {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (x : Index n → ℂ) : oddSkew (codomainMatrix g *ᵥ x) = conjugate g (oddSkew x) := by
  rw [codomainMatrix_mulVec]
  change Cayley.skewEntries (fun a : Cayley.Coordinate n =>
    conjugate g (oddSkew x) a.val.1 a.val.2) = _
  apply skewEntries_extract
  rw [conjugate_transpose_orthogonal g hg]
  change conjugate g (Cayley.skewEntries (fun a => x (.inl a)))ᵀ = _
  rw [Cayley.skewEntries_transpose]
  simp only [conjugate, Matrix.mul_neg, Matrix.neg_mul]
  rfl

theorem oddColumn_codomainMatrix {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (x : Index n → ℂ) :
    oddColumn (codomainMatrix g *ᵥ x) = (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ oddColumn x := by
  rw [codomainMatrix_mulVec]
  rfl

theorem odd_pairing {n : ℕ} (x y : Index n → ℂ) :
    bilinearPairing (oddSkew x) (oddSkew y) + 2 * (oddColumn x ⬝ᵥ oddColumn y) =
      2 * (x ⬝ᵥ y) := by
  rw [oddSkew, oddSkew, bilinearPairing_skewEntries]
  simp only [dotProduct, oddColumn, Fintype.sum_sum_type]
  ring

theorem orthogonal_column_pairing {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (x y : Fin n → ℂ) :
    ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) ⬝ᵥ ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hg,
    Units.inv_mul, Matrix.vecMul_one]

theorem codomainMatrix_pairing {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (x y : Index n → ℂ) :
    (codomainMatrix g *ᵥ x) ⬝ᵥ (codomainMatrix g *ᵥ y) = x ⬝ᵥ y := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [← odd_pairing, ← odd_pairing, oddSkew_codomainMatrix g hg,
    oddSkew_codomainMatrix g hg, oddColumn_codomainMatrix, oddColumn_codomainMatrix,
    bilinearPairing_conjugate g hg, orthogonal_column_pairing g hg]

theorem codomainMatrix_orthogonal {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    (codomainMatrix g)ᵀ * codomainMatrix g = 1 := by
  have he := weighted_congruence_of_pairing (codomainMatrix g) 1 (by
    intro x y
    simpa only [Matrix.one_mulVec] using codomainMatrix_pairing g hg x y)
  simpa only [Matrix.mul_one] using he

theorem codomainMatrix_det_sq {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    (codomainMatrix g).det ^ 2 = 1 := by
  apply det_sq_one_of_weighted_congruence _ 1 (by simp)
  simpa only [Matrix.mul_one] using codomainMatrix_orthogonal g hg

theorem codomainMatrix_det_norm {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    ‖(codomainMatrix g).det‖ = 1 := norm_one_of_sq_one _ (codomainMatrix_det_sq g hg)

theorem oddSkew_squareLinear {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) (x : Index n → ℂ) :
    oddSkew (squareLinear v x) = (v.orbitTangent (symmetricEntries x)).A := by
  change Cayley.skewEntries (fun a : Cayley.Coordinate n =>
    (v.orbitTangent (symmetricEntries x)).A a.val.1 a.val.2) = _
  apply skewEntries_extract
  have hA : v.Aᵀ = v.A := congrArg KempfNess.Realization.A hv
  change (symmetricEntries x * v.A - v.A * symmetricEntries x)ᵀ =
    -(symmetricEntries x * v.A - v.A * symmetricEntries x)
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    symmetricEntries_transpose, hA]
  abel

theorem squareMatrix_transport {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    squareMatrix (gauge g v) * domainMatrix g = codomainMatrix g * squareMatrix v := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change (squareMatrix (gauge g v) * domainMatrix g) *ᵥ x =
    (codomainMatrix g * squareMatrix v) *ᵥ x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    squareMatrix_mulVec, squareMatrix_mulVec, codomainMatrix_mulVec]
  have hs := symmetricEntries_domainMatrix g hg x
  have ht := orbitTangent_gauge v g (symmetricEntries x)
  funext a
  rcases a with a | i
  · change ((gauge g v).orbitTangent (symmetricEntries (domainMatrix g *ᵥ x))).A a.val.1 a.val.2 =
      (conjugate g (oddSkew (squareLinear v x))) a.val.1 a.val.2
    rw [hs, ht, oddSkew_squareLinear v hv]
    rfl
  · change ((gauge g v).orbitTangent (symmetricEntries (domainMatrix g *ᵥ x))).B i 0 =
      ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ oddColumn (squareLinear v x)) i
    rw [hs, ht]
    rfl

theorem squareMatrix_det_norm_gauge {n : ℕ} (v : KempfNess.Realization n 1 1)
    (hv : v.transpose = v) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    ‖(squareMatrix (gauge g v)).det‖ = ‖(squareMatrix v).det‖ := by
  have he := congrArg (fun M : Matrix (Index n) (Index n) ℂ => ‖M.det‖)
    (squareMatrix_transport v hv g hg)
  simpa only [Matrix.det_mul, norm_mul, domainMatrix_det_norm g hg,
    codomainMatrix_det_norm g hg, mul_one, one_mul] using he

theorem squareMatrix_spectral_det_norm {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (l psi : Fin n → ℂ) :
    ‖(squareMatrix (symmetricSpectralFamily g l psi)).det‖ =
      ‖(Matrix.vandermonde l).det‖ * ∏ i, ‖psi i‖ := by
  change ‖(squareMatrix (gauge g (diagonalSystem l psi))).det‖ = _
  rw [squareMatrix_det_norm_gauge _ (diagonalSystem_transpose l psi) g hg,
    squareMatrix_diagonal_det_vandermonde, norm_mul, norm_prod]

end KempfNess.SymmetricFrame
