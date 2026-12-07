import KempfNess.ProfileFiberTopology

/-! The source profile quotient represents every fiber class with the exact realization energy. -/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology Manifold

noncomputable def profileFiberQuotientHomeomorph {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Quotient (residualSetoid n) ≃ₜ Quotient (fiberUnitarySetoid v hv) :=
  (residualQuotientHomeomorph n).trans (fiberUnitaryQuotientHomeomorph v hv).symm

theorem fiberGram_profileGauge {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (x : ProfilePoint n) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) =
      (x.1.val : Matrix (Fin n) (Fin n) ℂ)) :
    fiberGram v hv (fiberOfGauge v (g * (scalingUnit x.2.val x.2.property)⁻¹)) = effectiveGram x := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [fiberGram, fiberGauge_ofGauge, effectiveGram, positiveCongruence,
    Units.val_mul, Matrix.conjTranspose_mul]
  calc
    _ = (↑(scalingUnit x.2.val x.2.property)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) *
        (↑(scalingUnit x.2.val x.2.property)⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg]

theorem profileFiberQuotientHomeomorph_representative {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (x : ProfilePoint n) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) =
      (x.1.val : Matrix (Fin n) (Fin n) ℂ)) :
    profileFiberQuotientHomeomorph v hv (Quotient.mk (residualSetoid n) x) =
      Quotient.mk (fiberUnitarySetoid v hv)
        (fiberOfGauge v (g * (scalingUnit x.2.val x.2.property)⁻¹)) := by
  apply (fiberUnitaryQuotientHomeomorph v hv).injective
  change fiberUnitaryQuotientHomeomorph v hv
    ((fiberUnitaryQuotientHomeomorph v hv).symm
      (residualQuotientHomeomorph n (Quotient.mk (residualSetoid n) x))) = _
  rw [(fiberUnitaryQuotientHomeomorph v hv).apply_symm_apply,
    residualQuotientHomeomorph_mk, fiberUnitaryQuotientHomeomorph_mk]
  exact (fiberGram_profileGauge v hv x g hg).symm

theorem profileGauge_realization {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (x : ProfilePoint n) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    fiberRealization (fiberOfGauge v (g * (scalingUnit x.2.val x.2.property)⁻¹)) =
      gauge g (rescalePorts v x.2.val) := by
  rw [rescalePorts_eq_gauge v l hA x.2.val x.2.property]
  exact gauge_mul _ _ _

theorem fiber_energy_gram {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (w : FixedTransferFiber v) : (fiberRealization w).energy =
      Shear.gramEnergy v ((fiberGram v hv w).val : Matrix (Fin n) (Fin n) ℂ) := by
  rw [← fiberGauge_spec v hv w, Shear.gramEnergy_gauge]
  rfl

theorem profileFiberQuotient_covers_fiber {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    profileFiberQuotientHomeomorph v hv
      (Quotient.mk (residualSetoid n) (profileSection (fiberGram v hv w))) =
        Quotient.mk (fiberUnitarySetoid v hv) w := by
  apply (fiberUnitaryQuotientHomeomorph v hv).injective
  change fiberUnitaryQuotientHomeomorph v hv
    ((fiberUnitaryQuotientHomeomorph v hv).symm
      (residualQuotientHomeomorph n
        (Quotient.mk (residualSetoid n) (profileSection (fiberGram v hv w))))) = _
  rw [(fiberUnitaryQuotientHomeomorph v hv).apply_symm_apply,
    residualQuotientHomeomorph_mk, effectiveGram_section, fiberUnitaryQuotientHomeomorph_mk]

theorem profileFiberQuotient_realized {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (x : ProfilePoint n) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) =
        (x.1.val : Matrix (Fin n) (Fin n) ℂ) ∧
      profileFiberQuotientHomeomorph v hv (Quotient.mk (residualSetoid n) x) =
        Quotient.mk (fiberUnitarySetoid v hv)
          (fiberOfGauge v (g * (scalingUnit x.2.val x.2.property)⁻¹)) ∧
      fiberRealization (fiberOfGauge v (g * (scalingUnit x.2.val x.2.property)⁻¹)) =
        gauge g (rescalePorts v x.2.val) ∧
      (gauge g (rescalePorts v x.2.val)).energy =
        profileEnergy v (x.1.val : Matrix (Fin n) (Fin n) ℂ) x.2.val := by
  obtain ⟨g, hg, he⟩ := exists_gauge_with_gram (x.1.val : Matrix (Fin n) (Fin n) ℂ) x.1.property
  refine ⟨g, hg, he, profileFiberQuotientHomeomorph_representative v hv x g he,
    profileGauge_realization v l hA x g, ?_⟩
  rw [profileEnergy_gauge, he]

end KempfNess.Master
