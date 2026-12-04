import KempfNess.QuotientCharts

/-!
# The complex manifold of minimal gauge classes

The atlas consists of all complex frame charts descended through the open
slice embeddings. It uses the previously constructed Hausdorff, second
countable quotient topology, and has complex dimension n(m+p).
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def quotientFramedPoint {n m p : ℕ} (q : TransferQuotient n m p) :
    Σ c : Fin n → (ℕ × Fin m) →₀ ℂ, FramedLocus n m p c :=
  ⟨Classical.choose (exists_framedProjection q),
    Classical.choose (Classical.choose_spec (exists_framedProjection q))⟩

theorem quotientFramedPoint_spec {n m p : ℕ} (q : TransferQuotient n m p) :
    framedProjection (quotientFramedPoint q).1 (quotientFramedPoint q).2 = q :=
  Classical.choose_spec (Classical.choose_spec (exists_framedProjection q))

noncomputable def quotientChartedSpace (n m p : ℕ) :
    ChartedSpace (TransferModel n m p) (TransferQuotient n m p) where
  atlas := Set.range (fun v : Σ c : Fin n → (ℕ × Fin m) →₀ ℂ, FramedLocus n m p c =>
    quotientChart v.1 v.2)
  chartAt q := quotientChart (quotientFramedPoint q).1 (quotientFramedPoint q).2
  mem_chart_source q :=
    ⟨(quotientFramedPoint q).2, framedChart_mem_source _ _, quotientFramedPoint_spec q⟩
  chart_mem_atlas q := ⟨quotientFramedPoint q, rfl⟩

attribute [instance] quotientChartedSpace

theorem quotient_chartAt {n m p : ℕ} (q : TransferQuotient n m p) :
    chartAt (TransferModel n m p) q =
      quotientChart (quotientFramedPoint q).1 (quotientFramedPoint q).2 := rfl

theorem quotient_isManifold (n m p : ℕ) :
    IsManifold (𝓘(ℂ, TransferModel n m p)) ⊤ (TransferQuotient n m p) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨c, v⟩, rfl⟩ ⟨⟨d, w⟩, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using
    quotientChart_transition_contDiff c d v w

attribute [instance] quotient_isManifold

theorem quotient_tangentSpace_finrank {n m p : ℕ} (q : TransferQuotient n m p) :
    Module.finrank ℂ (TangentSpace (𝓘(ℂ, TransferModel n m p)) q) = n * (m + p) :=
  transferModel_finrank n m p

theorem quotientTransfer_range (n m p : ℕ) :
    Set.range (@quotientTransfer n m p) =
      Set.range (fun v : MinimalLocus n m p => (minimalRealization v).rationalTransfer) := by
  ext H
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨v, rfl⟩ := transferQuotientMk_surjective n m p q
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨transferQuotientMk v, rfl⟩

noncomputable def quotientTransferEquiv (n m p : ℕ) :
    TransferQuotient n m p ≃
      Set.range (fun v : MinimalLocus n m p => (minimalRealization v).rationalTransfer) :=
  (Equiv.ofInjective quotientTransfer (quotientTransfer_injective n m p)).trans
    (Equiv.setCongr (quotientTransfer_range n m p))

theorem quotientTransferEquiv_apply {n m p : ℕ} (q : TransferQuotient n m p) :
    (quotientTransferEquiv n m p q).val = quotientTransfer q := rfl

end KempfNess.Realization
