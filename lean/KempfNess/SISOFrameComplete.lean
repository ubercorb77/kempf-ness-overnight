import KempfNess.SISOFrameMetric

/-! The actual pole/residue chart, native derivative and intrinsic quotient metric satisfy the Vandermonde determinant identity at balanced gauges, which exist. -/

namespace KempfNess.SISOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

/-- The intrinsic quotient metric evaluated on the actual derivative of a coordinate chart. -/
noncomputable def chartMetric {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hb : (gauge g (SISOGram.canonical l r)).MomentZero)
    (e : PartialHomeomorph ((Fin n ⊕ Fin n) → ℂ) (TransferQuotient n 1 1)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fun i j =>
  FrameDeterminant.quotientHermitianPairing (balancedProjection (balancedPoint g l r hl hr hb))
    (fderiv ℂ (fun z => chartAt (TransferModel n 1 1)
      (transferQuotientMk (sourcePoint g l r hl hr)) (e z)) (point l r) (Pi.single i 1))
    (fderiv ℂ (fun z => chartAt (TransferModel n 1 1)
      (transferQuotientMk (sourcePoint g l r hl hr)) (e z)) (point l r) (Pi.single j 1))

theorem chartMetric_eq_metricGram {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hb : (gauge g (SISOGram.canonical l r)).MomentZero)
    (e : PartialHomeomorph ((Fin n ⊕ Fin n) → ℂ) (TransferQuotient n 1 1))
    (hd : HasFDerivAt (fun z => chartAt (TransferModel n 1 1)
      (transferQuotientMk (sourcePoint g l r hl hr)) (e z))
      (parameterMap g l r hl hr).toContinuousLinearMap (point l r)) :
    chartMetric g l r hl hr hb e = metricGram g l r hl hr := by
  funext i j
  change FrameDeterminant.quotientHermitianPairing _
    (fderiv ℂ _ _ (Pi.single i 1)) (fderiv ℂ _ _ (Pi.single j 1)) = _
  rw [hd.fderiv]
  exact native_quotient_metric g l r hl hr hb i j

theorem balanced_coordinate_determinant {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hb : (gauge g (SISOGram.canonical l r)).MomentZero) :
    ∃ e : PartialHomeomorph ((Fin n ⊕ Fin n) → ℂ) (TransferQuotient n 1 1),
      point l r ∈ e.source ∧
      e (point l r) = balancedProjection (balancedPoint g l r hl hr hb) ∧
      e.source ⊆ parameterDomain n ∧
      (∀ z ∈ e.source, ∀ hz : z ∈ parameterDomain n,
        e z = transferQuotientMk (familyPoint g z hz)) ∧
      ContMDiffOn (𝓘(ℂ, (Fin n ⊕ Fin n) → ℂ)) (𝓘(ℂ, TransferModel n 1 1)) ⊤ e e.source ∧
      ContMDiffOn (𝓘(ℂ, TransferModel n 1 1)) (𝓘(ℂ, (Fin n ⊕ Fin n) → ℂ)) ⊤ e.symm e.target ∧
      HasFDerivAt (fun z => chartAt (TransferModel n 1 1)
        (transferQuotientMk (sourcePoint g l r hl hr)) (e z))
        (parameterMap g l r hl hr).toContinuousLinearMap (point l r) ∧
      chartMetric g l r hl hr hb e = metricGram g l r hl hr ∧
      ((gauge g (SISOGram.canonical l r)).orbitMatrixᴴ *
        (gauge g (SISOGram.canonical l r)).orbitMatrix).det *
        (chartMetric g l r hl hr hb e).det = ((‖(Matrix.vandermonde l).det‖ ^ 4 : ℝ) : ℂ) := by
  obtain ⟨e, ha, hsub, he, hf, hi, hd⟩ := exists_pole_residue_quotient_chart g l r hl hr
  have hbase : e (point l r) = balancedProjection (balancedPoint g l r hl hr hb) :=
    he (point l r) ha ⟨hl,hr⟩
  have hm := chartMetric_eq_metricGram g l r hl hr hb e hd
  refine ⟨e, ha, hbase, hsub, he, hf, hi, hd, hm, ?_⟩
  rw [hm]
  exact determinant_product g l r hl hr

theorem exists_balanced_coordinate_determinant {n : ℕ} (l r : Fin n → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ∃ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
      (hb : (gauge g (SISOGram.canonical l r)).MomentZero)
      (e : PartialHomeomorph ((Fin n ⊕ Fin n) → ℂ) (TransferQuotient n 1 1)),
      point l r ∈ e.source ∧
      e (point l r) = balancedProjection (balancedPoint g l r hl hr hb) ∧
      e.source ⊆ parameterDomain n ∧
      (∀ z ∈ e.source, ∀ hz : z ∈ parameterDomain n,
        e z = transferQuotientMk (familyPoint g z hz)) ∧
      ContMDiffOn (𝓘(ℂ, (Fin n ⊕ Fin n) → ℂ)) (𝓘(ℂ, TransferModel n 1 1)) ⊤ e e.source ∧
      ContMDiffOn (𝓘(ℂ, TransferModel n 1 1)) (𝓘(ℂ, (Fin n ⊕ Fin n) → ℂ)) ⊤ e.symm e.target ∧
      ((gauge g (SISOGram.canonical l r)).orbitMatrixᴴ *
        (gauge g (SISOGram.canonical l r)).orbitMatrix).det *
        (chartMetric g l r hl hr hb e).det = ((‖(Matrix.vandermonde l).det‖ ^ 4 : ℝ) : ℂ) := by
  obtain ⟨g, _, hb, _, _⟩ := SISOGram.canonical_balanced_realization l r hl hr
  obtain ⟨e, ha, hbase, hsub, he, hf, hi, _, _, hdet⟩ :=
    balanced_coordinate_determinant g l r hl hr hb
  exact ⟨g, hb, e, ha, hbase, hsub, he, hf, hi, hdet⟩

end KempfNess.SISOFrame
