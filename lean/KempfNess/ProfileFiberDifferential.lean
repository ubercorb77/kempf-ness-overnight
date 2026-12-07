import KempfNess.ProfileFiberSmooth

/-! Smooth ambient inclusion and the native quotient differential; no dimensions are assumed. -/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology Manifold

theorem gramHermitian_derivative_zero_iff_skew {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (H : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℝ (@gramHermitian n) (g : Matrix (Fin n) (Fin n) ℂ) H = 0 ↔
      (H * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ))ᴴ =
        -(H * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := by
  let S := Hᴴ * (g : Matrix (Fin n) (Fin n) ℂ) + (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * H
  have hS : S.IsHermitian := by
    change Sᴴ = S
    simp only [S, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, add_comm]
  have hp : hermitianProjection n S = 0 ↔ S = 0 := by
    constructor
    · intro h
      have he := congrArg (fun K : HermitianMatrix n => (K : Matrix (Fin n) (Fin n) ℂ)) h
      change (hermitianProjection n S : Matrix (Fin n) (Fin n) ℂ) = 0 at he
      rw [hermitianProjection_coe S hS] at he
      exact he
    · intro h
      rw [h, map_zero]
  rw [gramHermitian_fderiv_apply]
  change hermitianProjection n S = 0 ↔ _
  rw [hp]
  let X := H * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
  have hh : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  have hc : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * S *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) = Xᴴ + X := by
    simp only [S, X, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
      ← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ (g : Matrix (Fin n) (Fin n) ℂ)ᴴ,
      hh, Matrix.one_mul]
  have hrec : H = X * (g : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [X, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  constructor
  · intro h
    have hz : Xᴴ + X = 0 := by
      rw [← hc, h, Matrix.mul_zero, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_left hz
  · intro h
    change Xᴴ = -X at h
    change Hᴴ * (g : Matrix (Fin n) (Fin n) ℂ) + (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * H = 0
    rw [hrec, Matrix.conjTranspose_mul, h]
    simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel]

theorem gramHermitian_derivative_zero_iff_unitaryGenerator {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (H : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℝ (@gramHermitian n) (g : Matrix (Fin n) (Fin n) ℂ) H = 0 ↔
      ∃ X : SkewHermitianMatrix n, H = (X : Matrix (Fin n) (Fin n) ℂ) *
        (g : Matrix (Fin n) (Fin n) ℂ) := by
  rw [gramHermitian_derivative_zero_iff_skew]
  constructor
  · intro h
    refine ⟨⟨H * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ), h⟩, ?_⟩
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · rintro ⟨X, h⟩
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact X.property

noncomputable def fiberAmbientFormula {n m p : ℕ} (v : KempfNess.Realization n m p)
    (M : Matrix (Fin n) (Fin n) ℂ) : Ambient n m p :=
  (M * v.A * M⁻¹, M * v.B, v.C * M⁻¹)

theorem fiberAmbientFormula_contDiffAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M) :
    ContDiffAt ℝ ⊤ (fiberAmbientFormula v) M := by
  have hd : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have he : ∀ i j, ContDiff ℝ ⊤ (fun N : Matrix (Fin n) (Fin n) ℂ => N i j) :=
    fun i j => by fun_prop
  have hi : ∀ i j, ContDiffAt ℝ ⊤ (fun N : Matrix (Fin n) (Fin n) ℂ => N⁻¹ i j) M :=
    real_contDiffAt_matrix_inv_entry (fun N : Matrix (Fin n) (Fin n) ℂ => N) he M hd
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    change ContDiffAt ℝ ⊤ (fun N : Matrix (Fin n) (Fin n) ℂ => (N * v.A * N⁻¹) i j) M
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum (fun k _ =>
      (ContDiffAt.sum (fun q _ => (he i q).contDiffAt.mul contDiffAt_const)).mul (hi k j))
  · apply ContDiffAt.prodMk
    · apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro j
      change ContDiffAt ℝ ⊤ (fun N : Matrix (Fin n) (Fin n) ℂ => (N * v.B) i j) M
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum (fun k _ => (he i k).contDiffAt.mul contDiffAt_const)
    · apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro j
      change ContDiffAt ℝ ⊤ (fun N : Matrix (Fin n) (Fin n) ℂ => (v.C * N⁻¹) i j) M
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum (fun k _ => contDiffAt_const.mul (hi k j))

theorem fiberAmbientFormula_coordinates {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    fiberAmbientFormula v (fixedFiberCoordinates v hv w) = w.val := by
  simp only [fiberAmbientFormula, fixedFiberCoordinates, Function.comp_apply, ← Matrix.coe_units_inv]
  exact congrArg coordinates (fiberGauge_spec v hv w)

theorem fixedFiber_inclusion_contMDiff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    letI := fixedFiberChartedSpace v hv
    ContMDiff (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Ambient n m p)) ⊤
      (Subtype.val : FixedTransferFiber v → Ambient n m p) := by
  letI := fixedFiberChartedSpace v hv
  have he : (Subtype.val : FixedTransferFiber v → Ambient n m p) =
      fun w => fiberAmbientFormula v (fixedFiberCoordinates v hv w) :=
    funext (fun w => (fiberAmbientFormula_coordinates v hv w).symm)
  rw [he]
  intro w
  exact (fiberAmbientFormula_contDiffAt v (fixedFiberCoordinates v hv w)
    (fiberGauge v hv w).isUnit).contMDiffAt.comp w (fixedFiberCoordinates_contMDiff v hv w)

theorem fixedFiberCoordinates_reachFrame {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    fixedFiberCoordinates v hv =
      (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).reachFrame c) ∘ Subtype.val :=
  funext (fiberGauge_val_reachFrame v hv c hc)

theorem fixedFiber_chartAt_apply {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w z : FixedTransferFiber v) :
    letI := fixedFiberChartedSpace v hv
    chartAt (Matrix (Fin n) (Fin n) ℂ) w z = fixedFiberCoordinates v hv z := rfl

theorem fiberUnitaryQuotient_chartAt_apply {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (q r : Quotient (fiberUnitarySetoid v hv)) :
    letI := fiberUnitaryQuotientChartedSpace v hv
    chartAt (HermitianMatrix n) q r = fiberUnitaryQuotientCoordinates v hv r := rfl

theorem fiberUnitaryQuotientMk_mfderiv {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    letI := fixedFiberChartedSpace v hv
    letI := fiberUnitaryQuotientChartedSpace v hv
    mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, HermitianMatrix n))
      (Quotient.mk (fiberUnitarySetoid v hv)) w =
        fderiv ℝ (@gramHermitian n) (fixedFiberCoordinates v hv w) := by
  letI := fixedFiberChartedSpace v hv
  letI := fiberUnitaryQuotientChartedSpace v hv
  have hd := (fiberUnitaryQuotientMk_contMDiff v hv).mdifferentiableAt (x := w) (by simp)
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  have hopen := fixedFiberCoordinates_openEmbedding v hv
  filter_upwards [hopen.isOpen_range.mem_nhds (Set.mem_range_self w)] with M hM
  have hi : fixedFiberCoordinates v hv ((chartAt (Matrix (Fin n) (Fin n) ℂ) w).symm M) = M :=
    hopen.toPartialHomeomorph_right_inv (fixedFiberCoordinates v hv) hM
  change (fiberGram v hv ((chartAt (Matrix (Fin n) (Fin n) ℂ) w).symm M)).val = gramHermitian M
  calc
    _ = gramHermitian (fixedFiberCoordinates v hv
        ((chartAt (Matrix (Fin n) (Fin n) ℂ) w).symm M)) := by
      apply Subtype.ext
      exact (gramHermitian_coe _).symm
    _ = _ := by rw [hi]

theorem fiberUnitaryQuotientMk_derivative_surjective {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    letI := fixedFiberChartedSpace v hv
    letI := fiberUnitaryQuotientChartedSpace v hv
    Function.Surjective (mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, HermitianMatrix n))
      (Quotient.mk (fiberUnitarySetoid v hv)) w) := by
  letI := fixedFiberChartedSpace v hv
  letI := fiberUnitaryQuotientChartedSpace v hv
  rw [fiberUnitaryQuotientMk_mfderiv]
  exact gramHermitian_derivative_surjective (fiberGauge v hv w)

theorem fiberUnitaryQuotientMk_kernel_finrank {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    letI := fixedFiberChartedSpace v hv
    letI := fiberUnitaryQuotientChartedSpace v hv
    Module.finrank ℝ (LinearMap.ker
      (mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, HermitianMatrix n))
        (Quotient.mk (fiberUnitarySetoid v hv)) w).toLinearMap) = n * n := by
  letI := fixedFiberChartedSpace v hv
  letI := fiberUnitaryQuotientChartedSpace v hv
  let D := mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, HermitianMatrix n))
    (Quotient.mk (fiberUnitarySetoid v hv)) w
  letI : FiniteDimensional ℝ (TangentSpace (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) w) :=
    inferInstanceAs (FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ))
  have h := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  have hr : LinearMap.range D.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (fiberUnitaryQuotientMk_derivative_surjective v hv w)
  rw [hr, finrank_top, fiberUnitaryQuotient_tangentSpace_finrank v hv,
    fixedFiber_tangentSpace_finrank v hv] at h
  change Module.finrank ℝ (LinearMap.ker D.toLinearMap) = _
  nlinarith

theorem embeddingCoordinate_mfderiv {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [Nonempty M]
    (f : M → E) (h : Topology.IsOpenEmbedding f) (x : M) :
    letI := h.singletonChartedSpace
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) f x = ContinuousLinearMap.id ℝ E := by
  letI := h.singletonChartedSpace
  have hd := (contMDiff_isOpenEmbedding h (I := 𝓘(ℝ, E)) (n := ⊤)).mdifferentiableAt
    (x := x) (by simp)
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  have he : (fun y : E => f ((chartAt E x).symm y)) =ᶠ[𝓝 (f x)] id := by
    filter_upwards [h.isOpen_range.mem_nhds (Set.mem_range_self x)] with y hy
    exact h.toPartialHomeomorph_right_inv f hy
  exact he.fderiv_eq.trans fderiv_id

theorem fixedFiber_inclusion_derivative_injective {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    letI := fixedFiberChartedSpace v hv
    Function.Injective (mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Ambient n m p))
      (Subtype.val : FixedTransferFiber v → Ambient n m p) w) := by
  letI := fixedFiberChartedSpace v hv
  obtain ⟨c, hc⟩ := controllable_exists_reachFrame_identity v hv.1
  let F : Ambient n m p → Matrix (Fin n) (Fin n) ℂ :=
    fun x => ((coordinateEquiv n m p).symm x).reachFrame c
  have hF : ContDiff ℝ ⊤ F := (complex_contDiff_reachFrame_coordinates n m p c).restrict_scalars ℝ
  have hchain := mfderiv_comp w (hF.contMDiff.mdifferentiableAt (x := w.val) (by simp))
    ((fixedFiber_inclusion_contMDiff v hv).mdifferentiableAt (x := w) (by simp))
  change mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ))
    (F ∘ Subtype.val) w = _ at hchain
  rw [← fixedFiberCoordinates_reachFrame v hv c hc] at hchain
  have hid := embeddingCoordinate_mfderiv (fixedFiberCoordinates v hv)
    (fixedFiberCoordinates_openEmbedding v hv) w
  rw [hid] at hchain
  intro X Y hXY
  calc
    X = (mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) F w.val)
        ((mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Ambient n m p))
          (Subtype.val : FixedTransferFiber v → Ambient n m p) w) X) :=
      congrArg (fun L => L X) hchain
    _ = (mfderiv (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) F w.val)
        ((mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, Ambient n m p))
          (Subtype.val : FixedTransferFiber v → Ambient n m p) w) Y) := congrArg _ hXY
    _ = Y := (congrArg (fun L => L Y) hchain).symm

theorem fiberUnitaryQuotientMk_kernel_iff_unitaryGenerator {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v)
    (H : Matrix (Fin n) (Fin n) ℂ) :
    letI := fixedFiberChartedSpace v hv
    letI := fiberUnitaryQuotientChartedSpace v hv
    mfderiv (𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (𝓘(ℝ, HermitianMatrix n))
      (Quotient.mk (fiberUnitarySetoid v hv)) w H = 0 ↔
        ∃ X : SkewHermitianMatrix n,
          H = (X : Matrix (Fin n) (Fin n) ℂ) * (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ) := by
  letI := fixedFiberChartedSpace v hv
  letI := fiberUnitaryQuotientChartedSpace v hv
  rw [fiberUnitaryQuotientMk_mfderiv]
  exact gramHermitian_derivative_zero_iff_unitaryGenerator (fiberGauge v hv w) H

end KempfNess.Master
