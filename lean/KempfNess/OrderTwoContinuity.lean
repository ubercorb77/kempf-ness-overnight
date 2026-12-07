import KempfNess.OrderTwoEnergy

/-!
The unique nonnegative root depends continuously on pole and residue data
where the poles are distinct. The square-root expression for Q avoids an
argument discontinuity. The resulting continuous energy function is attained
and globally minimal among all order-two realizations of the stated transfer.
This proves continuity across h=0 and Q=0; pole-collision and infinite-gap
asymptotics remain separate obligations.
-/

namespace KempfNess.OrderTwo

open Matrix Realization
open scoped ComplexOrder Matrix.Norms.Elementwise

noncomputable def rootValue (D P Q : ℝ) : ℝ :=
  if h : 0 < D ∧ 0 ≤ P ∧ 0 ≤ Q then
    (existsUnique_root h.1 h.2.1 h.2.2).choose
  else 0

theorem rootValue_spec (D P Q : ℝ) (hD : 0 < D) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ rootValue D P Q ∧ rootFunction D P (rootValue D P Q) = Q := by
  rw [rootValue, dif_pos ⟨hD, hP, hQ⟩]
  exact (existsUnique_root hD hP hQ).choose_spec.1

theorem root_family_continuousAt {α : Type*} [TopologicalSpace α]
    (D P Q f : α → ℝ) (x : α)
    (hD : ContinuousAt D x) (hP : ContinuousAt P x) (hQ : ContinuousAt Q x)
    (hDx : 0 < D x) (hPn : ∀ y, 0 ≤ P y)
    (hf : ∀ y, 0 < D y → rootFunction (D y) (P y) (f y) = Q y) :
    ContinuousAt f x := by
  have heD : ∀ᶠ y in nhds x, 0 < D y := hD.tendsto.eventually (eventually_gt_nhds hDx)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : ContinuousAt (fun y => rootFunction (D y) (P y) a) x :=
      (hD.mul continuousAt_const).add (hP.mul continuousAt_const)
    have hlt : rootFunction (D x) (P x) a < Q x := by
      rw [← hf x hDx]
      exact rootFunction_strictMono hDx (hPn x) ha
    filter_upwards [heD, hc.eventually_lt hQ hlt] with y hy hya
    apply (rootFunction_strictMono hy (hPn y)).lt_iff_lt.mp
    rw [hf y hy]
    exact hya
  · intro a ha
    have hc : ContinuousAt (fun y => rootFunction (D y) (P y) a) x :=
      (hD.mul continuousAt_const).add (hP.mul continuousAt_const)
    have hlt : Q x < rootFunction (D x) (P x) a := by
      rw [← hf x hDx]
      exact rootFunction_strictMono hDx (hPn x) ha
    filter_upwards [heD, hQ.eventually_lt hc hlt] with y hy hya
    apply (rootFunction_strictMono hy (hPn y)).lt_iff_lt.mp
    rw [hf y hy]
    exact hya

theorem rootValue_continuousAt {α : Type*} [TopologicalSpace α]
    (D P Q : α → ℝ) (x : α)
    (hD : ContinuousAt D x) (hP : ContinuousAt P x) (hQ : ContinuousAt Q x)
    (hDx : 0 < D x) (hPn : ∀ y, 0 ≤ P y) (hQn : ∀ y, 0 ≤ Q y) :
    ContinuousAt (fun y => rootValue (D y) (P y) (Q y)) x := by
  apply root_family_continuousAt D P Q _ x hD hP hQ hDx hPn
  intro y hy
  exact (rootValue_spec (D y) (P y) (Q y) hy (hPn y) (hQn y)).2

noncomputable def dataRoot (l₁ l₂ r₁ r₂ : ℂ) : ℝ :=
  rootValue (poleGap l₁ l₂) (residueTotal r₁ r₂) (residueShear r₁ r₂)

theorem dataRoot_spec (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂) :
    0 ≤ dataRoot l₁ l₂ r₁ r₂ ∧
      rootFunction (poleGap l₁ l₂) (residueTotal r₁ r₂) (dataRoot l₁ l₂ r₁ r₂) =
        residueShear r₁ r₂ :=
  rootValue_spec _ _ _ (poleGap_pos hl) (residueTotal_nonneg r₁ r₂)
    (residueShear_nonneg r₁ r₂)

theorem dataRoot_continuousAt {α : Type*} [TopologicalSpace α]
    (l₁ l₂ r₁ r₂ : α → ℂ) (x : α)
    (hl1 : ContinuousAt l₁ x) (hl2 : ContinuousAt l₂ x)
    (hr1 : ContinuousAt r₁ x) (hr2 : ContinuousAt r₂ x) (hl : l₁ x ≠ l₂ x) :
    ContinuousAt (fun y => dataRoot (l₁ y) (l₂ y) (r₁ y) (r₂ y)) x := by
  apply rootValue_continuousAt _ _ _ x
  · exact (hl1.sub hl2).norm.pow 2
  · exact hr1.norm.add hr2.norm
  · exact residueShear_continuousAt r₁ r₂ x hr1 hr2
  · exact poleGap_pos hl
  · intro y
    exact residueTotal_nonneg _ _
  · intro y
    exact residueShear_nonneg _ _

noncomputable def minimumEnergyData (l₁ l₂ r₁ r₂ : ℂ) : ℝ :=
  ‖l₁‖ ^ 2 + ‖l₂‖ ^ 2 +
    reducedEnergy (poleGap l₁ l₂) (residueTotal r₁ r₂) (residueShear r₁ r₂)
      (dataRoot l₁ l₂ r₁ r₂)

theorem minimumEnergyData_continuousAt {α : Type*} [TopologicalSpace α]
    (l₁ l₂ r₁ r₂ : α → ℂ) (x : α)
    (hl1 : ContinuousAt l₁ x) (hl2 : ContinuousAt l₂ x)
    (hr1 : ContinuousAt r₁ x) (hr2 : ContinuousAt r₂ x) (hl : l₁ x ≠ l₂ x) :
    ContinuousAt (fun y => minimumEnergyData (l₁ y) (l₂ y) (r₁ y) (r₂ y)) x := by
  have ht := dataRoot_continuousAt l₁ l₂ r₁ r₂ x hl1 hl2 hr1 hr2 hl
  have hs := Real.continuous_sinh.continuousAt.comp ht
  have hc := Real.continuous_cosh.continuousAt.comp ht
  have hD := (hl1.sub hl2).norm.pow 2
  have hP := hr1.norm.add hr2.norm
  have hQ := residueShear_continuousAt r₁ r₂ x hr1 hr2
  exact ((hl1.norm.pow 2).add (hl2.norm.pow 2)).add
    ((hD.mul (hs.pow 2)).add (continuousAt_const.mul ((hP.mul hc).sub (hQ.mul hs))))

theorem minimumEnergyData_attained (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    ∃ v : KempfNess.Realization 2 1 1,
      v.Minimal ∧ v.MomentZero ∧
      v.rationalTransfer = (canonical l₁ l₂ r₁ r₂).rationalTransfer ∧
      v.energy = minimumEnergyData l₁ l₂ r₁ r₂ ∧
      ∀ w : KempfNess.Realization 2 1 1,
        w.rationalTransfer = (canonical l₁ l₂ r₁ r₂).rationalTransfer →
        minimumEnergyData l₁ l₂ r₁ r₂ ≤ w.energy := by
  have ht := (dataRoot_spec l₁ l₂ r₁ r₂ hl).2
  obtain ⟨g, _, hg, hm⟩ := exists_balanced_gram l₁ l₂ r₁ r₂ hl hr₁ hr₂ _ ht
  have henergy := gram_energy_value l₁ l₂ r₁ r₂ hl hr₁ hr₂ _ ht g hg
  refine ⟨gauge g (canonical l₁ l₂ r₁ r₂),
    minimal_gauge _ (canonical_minimal l₁ l₂ r₁ r₂ hl hr₁ hr₂) g,
    hm, rationalTransfer_gauge _ g, henergy, ?_⟩
  intro w hw
  unfold minimumEnergyData
  rw [← henergy]
  exact gram_global_minimum l₁ l₂ r₁ r₂ hl hr₁ hr₂ _ ht g hg w hw

theorem minimumEnergyData_for_transfer (l₁ l₂ r₁ r₂ : ℂ) (hl : l₁ ≠ l₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    ∃ v : KempfNess.Realization 2 1 1,
      v.Minimal ∧ v.MomentZero ∧
      v.rationalTransfer 0 0 =
        RatFunc.C r₁ / (RatFunc.X - RatFunc.C l₁) +
        RatFunc.C r₂ / (RatFunc.X - RatFunc.C l₂) ∧
      v.energy = minimumEnergyData l₁ l₂ r₁ r₂ ∧
      ∀ w : KempfNess.Realization 2 1 1,
        w.rationalTransfer 0 0 =
          RatFunc.C r₁ / (RatFunc.X - RatFunc.C l₁) +
          RatFunc.C r₂ / (RatFunc.X - RatFunc.C l₂) →
        minimumEnergyData l₁ l₂ r₁ r₂ ≤ w.energy := by
  obtain ⟨v, hv, hm, hH, he, hmin⟩ := minimumEnergyData_attained l₁ l₂ r₁ r₂ hl hr₁ hr₂
  refine ⟨v, hv, hm, ?_, he, ?_⟩
  · rw [hH, canonical_transfer]
  · intro w hw
    apply hmin w
    ext i j
    fin_cases i
    fin_cases j
    exact hw.trans (canonical_transfer l₁ l₂ r₁ r₂).symm

end KempfNess.OrderTwo
