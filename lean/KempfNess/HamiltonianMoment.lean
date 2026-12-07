import KempfNess.HamiltonianDual

/-! The smooth equivariant continuous-dual moment map has the source formula, its zero locus and the proved Hamiltonian identity. -/

namespace KempfNess.Hamiltonian

open Matrix Realization
open scoped Topology Matrix.Norms.Elementwise

/-- The inherited operator norm, named to keep nested dual topologies explicit. -/
noncomputable def skewDualNorm (n : ℕ) :
    NormedAddCommGroup (SkewHermitianMatrix n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

attribute [local instance] skewDualNorm

noncomputable def dualIdentificationContinuous (n : ℕ) :
    HermitianMatrix n →L[ℝ] (SkewHermitianMatrix n →L[ℝ] ℝ) :=
  (((LinearMap.toContinuousLinearMap : Module.Dual ℝ (SkewHermitianMatrix n) ≃ₗ[ℝ]
    (SkewHermitianMatrix n →L[ℝ] ℝ)).toLinearMap).comp (dualIdentification n)).toContinuousLinearMap

theorem dualIdentificationContinuous_apply {n : ℕ} (H : HermitianMatrix n)
    (X : SkewHermitianMatrix n) :
    dualIdentificationContinuous n H X = dualIdentification n H X := rfl

theorem dualIdentificationContinuous_bijective (n : ℕ) :
    Function.Bijective (dualIdentificationContinuous n) := by
  exact (LinearMap.toContinuousLinearMap : Module.Dual ℝ (SkewHermitianMatrix n) ≃ₗ[ℝ]
    (SkewHermitianMatrix n →L[ℝ] ℝ)).bijective.comp (dualIdentification_bijective n)

noncomputable def dualIdentificationContinuousEquiv (n : ℕ) :
    HermitianMatrix n ≃L[ℝ] (SkewHermitianMatrix n →L[ℝ] ℝ) :=
  (LinearEquiv.ofBijective (dualIdentificationContinuous n).toLinearMap
    (dualIdentificationContinuous_bijective n)).toContinuousLinearEquiv

noncomputable def momentMap {n m p : ℕ} :
    Ambient n m p → (SkewHermitianMatrix n →L[ℝ] ℝ) :=
  dualIdentificationContinuous n ∘ momentHermitian

theorem momentMap_apply {n m p : ℕ} (x : Ambient n m p) (X : SkewHermitianMatrix n) :
    momentMap x X = component X.val x := by
  change dualMoment x X = _
  exact dualMoment_apply x X

theorem momentMap_contDiff (n m p : ℕ) : ContDiff ℝ ⊤ (@momentMap n m p) :=
  contDiff_clm_apply_iff.mpr (fun X => by
    simpa only [momentMap_apply] using (component_contDiff (m := m) (p := p) X.val))

theorem momentMap_hamiltonian {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (X : SkewHermitianMatrix n) :
    fderiv ℝ (fun x : Ambient n m p => momentMap x X) v.coordinates w.coordinates =
      symplecticForm n m p (v.orbitTangent X.val).coordinates w.coordinates := by
  simp only [momentMap_apply]
  exact component_fderiv v w X.val X.property

theorem momentMap_formula {n m p : ℕ} (v : KempfNess.Realization n m p)
    (X : SkewHermitianMatrix n) :
    momentMap v.coordinates X =
      (KempfNess.frobenius X.val
        (v.A * v.Aᴴ - v.Aᴴ * v.A + v.B * v.Bᴴ - v.Cᴴ * v.C)).im / 2 := by
  rw [momentMap_apply]
  rfl

theorem momentMap_zero_iff {n m p : ℕ} (x : Ambient n m p) :
    momentMap x = 0 ↔ ((coordinateEquiv n m p).symm x).MomentZero := by
  change dualIdentificationContinuous n (momentHermitian x) = 0 ↔ _
  rw [← (dualIdentificationContinuous n).map_zero]
  rw [(dualIdentificationContinuous_bijective n).injective.eq_iff]
  exact momentHermitian_zero_iff x

noncomputable def inverseAdjointSkew {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    SkewHermitianMatrix n →ₗ[ℝ] SkewHermitianMatrix n where
  toFun X := ⟨conjugate g⁻¹ X.val, by
    apply conjugate_skew
    · simpa only [inv_inv, Matrix.conjTranspose_conjTranspose] using
        (congrArg Matrix.conjTranspose hu).symm
    · exact X.property⟩
  map_add' X Y := by
    apply Subtype.ext
    simp only [conjugate, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by
    apply Subtype.ext
    simp only [conjugate, Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply]

noncomputable def coadjoint {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (f : SkewHermitianMatrix n →L[ℝ] ℝ) : SkewHermitianMatrix n →L[ℝ] ℝ :=
  f.comp (inverseAdjointSkew g hu).toContinuousLinearMap

theorem momentMap_equivariant {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    momentMap (gauge g v).coordinates = coadjoint g hu (momentMap v.coordinates) := by
  apply ContinuousLinearMap.ext
  intro X
  change momentMap (gauge g v).coordinates X =
    momentMap v.coordinates (inverseAdjointSkew g hu X)
  rw [momentMap_apply, momentMap_apply]
  exact component_gauge v g hu X.val

end KempfNess.Hamiltonian
