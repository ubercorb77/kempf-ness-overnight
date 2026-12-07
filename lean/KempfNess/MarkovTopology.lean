import KempfNess.MarkovReconstruction

/-! The original minimal gauge quotient embeds topologically in its Markov coefficient product. -/

namespace KempfNess.Realization

open Matrix
open scoped Topology

theorem markovFramePair_reach_det_ne_zero {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (h : (markovFramePair v.markov c d 0).det ≠ 0) : (v.reachFrame c).det ≠ 0 := by
  have he : (v.observationFrame d).det ≠ 0 ∧ (v.reachFrame c).det ≠ 0 := by
    simpa only [markovFramePair_eq, pow_zero, Matrix.mul_one, Matrix.det_mul,
      mul_ne_zero_iff] using h
  exact he.2

theorem markovReconstruction_minimal {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (h : (markovFramePair v.markov c d 0).det ≠ 0) :
    (markovReconstruction v.markov c d).Minimal := by
  rw [markovReconstruction_eq_normalize v c d h]
  exact frameNormalize_minimal v hv c (markovFramePair_reach_det_ne_zero v c d h)

theorem markovReconstruction_markov {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (h : (markovFramePair v.markov c d 0).det ≠ 0) :
    (markovReconstruction v.markov c d).markov = v.markov := by
  rw [markovReconstruction_eq_normalize v c d h,
    frameNormalize_eq_gauge v c (markovFramePair_reach_det_ne_zero v c d h)]
  exact funext (fun k => markov_gauge v _ k)

theorem markovReconstruction_continuousAt {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ) (hh : (markovFramePair h c d 0).det ≠ 0) :
    ContinuousAt (fun k => (markovReconstruction k c d).coordinates) h := by
  have hi : ContinuousAt (fun k => (markovFramePair k c d 0)⁻¹) h :=
    (continuousAt_matrix_inv (markovFramePair h c d 0)
      (by
        have he : (Ring.inverse : ℂ → ℂ) = (fun z : ℂ => z⁻¹) :=
          funext Ring.inverse_eq_inv
        rw [he]
        exact continuousAt_inv₀ hh)).comp
        (f := fun k : ℕ → Matrix (Fin p) (Fin m) ℂ => markovFramePair k c d 0)
        (markovFramePair_continuous c d 0).continuousAt
  change ContinuousAt (fun k => ((markovFramePair k c d 0)⁻¹ * markovFramePair k c d 1,
    (markovFramePair k c d 0)⁻¹ * markovInputFrame k d, markovOutputFrame k c 0)) h
  apply ContinuousAt.prodMk
  · exact hi.mul (markovFramePair_continuous c d 1).continuousAt
  · apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro b
      simp only [Matrix.mul_apply]
      exact tendsto_finset_sum _ (fun j _ => ((continuous_apply j).continuousAt.comp
        (f := fun k => (markovFramePair k c d 0)⁻¹ i)
        ((continuous_apply i).continuousAt.comp
          (f := fun k => (markovFramePair k c d 0)⁻¹) hi)).mul
        ((markovInputFrame_continuous d).matrix_elem j b).continuousAt)
    · exact (markovOutputFrame_continuous c 0).continuousAt

noncomputable def quotientMarkovRangeEquiv (n m p : ℕ) :
    TransferQuotient n m p ≃ Set.range (@quotientMarkov n m p) :=
  Equiv.ofInjective quotientMarkov (quotientMarkov_injective n m p)

def markovRangeFrameDomain {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    TopologicalSpace.Opens (Set.range (@quotientMarkov n m p)) where
  carrier := {h | (markovFramePair h.val c d 0).det ≠ 0}
  is_open' := isOpen_ne.preimage
    ((markovFramePair_continuous c d 0).matrix_det.comp continuous_subtype_val)

theorem markovReconstruction_range_minimal {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (y : markovRangeFrameDomain c d) : (markovReconstruction y.val.val c d).Minimal := by
  obtain ⟨q, hq⟩ := y.val.property
  obtain ⟨v, hv⟩ := transferQuotientMk_surjective n m p q
  have hy := y.property
  change (markovFramePair y.val.val c d 0).det ≠ 0 at hy
  rw [← hq, ← hv, quotientMarkov_mk] at hy ⊢
  exact markovReconstruction_minimal (minimalRealization v) v.property c d hy

noncomputable def markovLocalRealization {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (y : markovRangeFrameDomain c d) : MinimalLocus n m p :=
  ⟨(markovReconstruction y.val.val c d).coordinates, markovReconstruction_range_minimal c d y⟩

theorem markovLocalRealization_continuous {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    Continuous (markovLocalRealization c d) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  change ContinuousAt (fun z : markovRangeFrameDomain c d =>
    (markovReconstruction z.val.val c d).coordinates) y
  exact (markovReconstruction_continuousAt c d y.val.val y.property).comp
    (f := fun z : markovRangeFrameDomain c d => z.val.val)
    ((continuous_subtype_val.comp continuous_subtype_val).continuousAt)

theorem markovLocalRealization_projection {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (y : markovRangeFrameDomain c d) :
    transferQuotientMk (markovLocalRealization c d y) =
      (quotientMarkovRangeEquiv n m p).symm y.val := by
  apply (quotientMarkovRangeEquiv n m p).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change (markovReconstruction y.val.val c d).markov = y.val.val
  obtain ⟨q, hq⟩ := y.val.property
  obtain ⟨v, hv⟩ := transferQuotientMk_surjective n m p q
  have hy := y.property
  change (markovFramePair y.val.val c d 0).det ≠ 0 at hy
  rw [← hq, ← hv, quotientMarkov_mk] at hy ⊢
  exact markovReconstruction_markov (minimalRealization v) c d hy

theorem markovRangeFrameDomain_cover {n m p : ℕ}
    (y : Set.range (@quotientMarkov n m p)) :
    ∃ (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ),
      y ∈ markovRangeFrameDomain c d := by
  obtain ⟨q, hq⟩ := y.property
  obtain ⟨v, hv⟩ := transferQuotientMk_surjective n m p q
  obtain ⟨c, hc⟩ := controllable_exists_reachFrame_identity (minimalRealization v) v.property.1
  obtain ⟨d, hd⟩ := observable_exists_observationFrame_identity (minimalRealization v) v.property.2
  refine ⟨c, d, ?_⟩
  change (markovFramePair y.val c d 0).det ≠ 0
  rw [← hq, ← hv, quotientMarkov_mk, markovFramePair_eq, hc, hd,
    pow_zero, Matrix.one_mul, Matrix.one_mul, Matrix.det_one]
  exact one_ne_zero

theorem quotientMarkovRangeEquiv_symm_continuous (n m p : ℕ) :
    Continuous (quotientMarkovRangeEquiv n m p).symm := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨c, d, hy⟩ := markovRangeFrameDomain_cover y
  have hlocal : Continuous (fun x : markovRangeFrameDomain c d =>
      (quotientMarkovRangeEquiv n m p).symm x.val) := by
    have he : (fun x : markovRangeFrameDomain c d =>
        (quotientMarkovRangeEquiv n m p).symm x.val) =
        transferQuotientMk ∘ markovLocalRealization c d :=
      funext (fun x => (markovLocalRealization_projection c d x).symm)
    rw [he]
    exact (transferQuotientMk_isOpenQuotientMap n m p).continuous.comp
      (markovLocalRealization_continuous c d)
  exact ((markovRangeFrameDomain c d).2.isOpenEmbedding_subtypeVal.continuousAt_iff).mp
    (hlocal.continuousAt (x := ⟨y, hy⟩))

noncomputable def quotientMarkovHomeomorph (n m p : ℕ) :
    TransferQuotient n m p ≃ₜ Set.range (@quotientMarkov n m p) where
  toEquiv := quotientMarkovRangeEquiv n m p
  continuous_toFun := (quotientMarkov_continuous n m p).subtype_mk _
  continuous_invFun := quotientMarkovRangeEquiv_symm_continuous n m p

theorem quotientMarkov_isEmbedding (n m p : ℕ) :
    Topology.IsEmbedding (@quotientMarkov n m p) :=
  Topology.IsEmbedding.subtypeVal.comp (quotientMarkovHomeomorph n m p).isEmbedding

end KempfNess.Realization
