import KempfNess.ProfileFiberDifferential
import KempfNess.UnitaryTangent

/-! The native fiber inclusion identifies vertical quotient tangents with actual unitary-orbit velocities. -/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology Manifold

theorem fixedFiber_inclusion_mfderiv {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    letI := fixedFiberChartedSpace v hv
    mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Ambient n m p))
      (Subtype.val : FixedTransferFiber v → Ambient n m p) w =
        fderiv ℝ (fiberAmbientFormula v) (fixedFiberCoordinates v hv w) := by
  letI := fixedFiberChartedSpace v hv
  have hd := (fiberAmbientFormula_contDiffAt v (fixedFiberCoordinates v hv w)
    (fiberGauge v hv w).isUnit).contMDiffAt.mdifferentiableAt (by simp)
  have hc := (fixedFiberCoordinates_contMDiff v hv).mdifferentiableAt (x := w) (by simp)
  have h := mfderiv_comp w hd hc
  have he : fiberAmbientFormula v ∘ fixedFiberCoordinates v hv =
      (Subtype.val : FixedTransferFiber v → Ambient n m p) :=
    funext (fiberAmbientFormula_coordinates v hv)
  rw [he, embeddingCoordinate_mfderiv (fixedFiberCoordinates v hv)
    (fixedFiberCoordinates_openEmbedding v hv), mfderiv_eq_fderiv] at h
  exact h.trans (by ext H; rfl)

theorem fiberAmbientFormula_fderiv_mul {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℝ (fiberAmbientFormula v) (g : Matrix (Fin n) (Fin n) ℂ)
      (X * (g : Matrix (Fin n) (Fin n) ℂ)) = ((gauge g v).orbitTangent X).coordinates := by
  have hm : HasDerivAt
      (fun t : ℝ => (gaugeLine X t : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ))
      (X * (g : Matrix (Fin n) (Fin n) ℂ)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [Matrix.mul_zero, add_zero] using
      KempfNess.hasDerivAt_matrix_mul
        (fun t => (gaugeLine X t : Matrix (Fin n) (Fin n) ℂ))
        (fun _ => (g : Matrix (Fin n) (Fin n) ℂ)) X 0 0
        (gaugeLine_hasDerivAt_entry X) (fun a b => hasDerivAt_const 0 ((g : Matrix (Fin n) (Fin n) ℂ) a b)) i j
  have hf : HasFDerivAt (fiberAmbientFormula v)
      (fderiv ℝ (fiberAmbientFormula v) (g : Matrix (Fin n) (Fin n) ℂ))
      ((gaugeLine X 0 : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ)) := by
    simpa only [gaugeLine_zero, Units.val_one, Matrix.one_mul] using
      ((fiberAmbientFormula_contDiffAt v (g : Matrix (Fin n) (Fin n) ℂ) g.isUnit).differentiableAt
        (by simp)).hasFDerivAt
  have h := hf.comp_hasDerivAt 0 hm
  have he : (fun t : ℝ => fiberAmbientFormula v
      ((gaugeLine X t : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ))) =
      (fun t => (gauge (gaugeLine X t) (gauge g v)).coordinates) := by
    funext t
    rw [← gauge_mul]
    change fiberAmbientFormula v (↑(gaugeLine X t * g) : Matrix (Fin n) (Fin n) ℂ) =
      (gauge (gaugeLine X t * g) v).coordinates
    simp only [fiberAmbientFormula, ← Matrix.coe_units_inv]
    rfl
  change HasDerivAt (fun t : ℝ => fiberAmbientFormula v
    ((gaugeLine X t : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ))) _ 0 at h
  rw [he] at h
  exact h.unique (gauge_coordinates_hasDerivAt (gauge g v) (gaugeLine X)
    (gaugeLine_zero X) X (gaugeLine_hasDerivAt_entry X))

theorem fixedFiber_inclusion_derivative_generator {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    letI := fixedFiberChartedSpace v hv
    mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Ambient n m p))
      (Subtype.val : FixedTransferFiber v → Ambient n m p) w
      (X * (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ)) =
        ((fiberRealization w).orbitTangent X).coordinates := by
  letI := fixedFiberChartedSpace v hv
  rw [fixedFiber_inclusion_mfderiv]
  change fderiv ℝ (fiberAmbientFormula v) (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ)
    (X * (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ)) = _
  rw [fiberAmbientFormula_fderiv_mul, fiberGauge_spec]

theorem fiberUnitaryQuotientMk_kernel_iff_unitaryOrbitVelocity {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v)
    (H : Matrix (Fin n) (Fin n) ℂ) :
    letI := fixedFiberChartedSpace v hv
    letI := fiberUnitaryQuotientChartedSpace v hv
    mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, HermitianMatrix n))
      (Quotient.mk (fiberUnitarySetoid v hv)) w H = 0 ↔
        (fiberRealization w).IsUnitaryOrbitVelocity ((coordinateEquiv n m p).symm
          ((mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Ambient n m p))
            (Subtype.val : FixedTransferFiber v → Ambient n m p) w) H)) := by
  letI := fixedFiberChartedSpace v hv
  letI := fiberUnitaryQuotientChartedSpace v hv
  rw [fiberUnitaryQuotientMk_kernel_iff_unitaryGenerator, unitaryOrbitVelocity_iff]
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨X, X.property, ?_⟩
    apply (coordinateEquiv n m p).injective
    change ((fiberRealization w).orbitTangent (X : Matrix (Fin n) (Fin n) ℂ)).coordinates = _
    exact (fixedFiber_inclusion_derivative_generator v hv w X).symm
  · rintro ⟨X, hX, he⟩
    refine ⟨⟨X, hX⟩, ?_⟩
    apply fixedFiber_inclusion_derivative_injective v hv w
    rw [fixedFiber_inclusion_derivative_generator]
    exact (congrArg coordinates he).symm

end KempfNess.Master
