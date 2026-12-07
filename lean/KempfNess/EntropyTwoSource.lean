import KempfNess.EntropyTwoDeterminant

/-! Existence of a minimal balanced symmetric realization with both source determinant formulas. -/

namespace KempfNess.EntropyTwo

open Matrix Realization MetricTwo

theorem regularOmega_root_positive (D P Q t : ℝ) (hD : 0 < D) (hP : 0 ≤ P)
    (ht : OrderTwo.rootFunction D P t = Q) : 0 < regularOmega D P Q t := by
  rw [regularOmega_root_value D P Q t ht]
  exact add_pos_of_pos_of_nonneg
    (mul_pos hD (sq_pos_of_pos (Real.cosh_pos t)))
    (div_nonneg hP (Real.cosh_pos t).le)

theorem exists_source_determinants (l r : Fin 2 → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧
      OrderTwo.rootFunction (OrderTwo.poleGap (l 0) (l 1))
        (OrderTwo.residueTotal (r 0) (r 1)) t = OrderTwo.residueShear (r 0) (r 1) ∧
      ∃ v : KempfNess.Realization 2 1 1, v.Minimal ∧
        v.rationalTransfer 0 0 = (∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i))) ∧
        ∃ hs : v.transpose = v, ∃ hb : v.MomentZero,
          LinearMap.det (blockOperator v hs) =
            regularOmega (OrderTwo.poleGap (l 0) (l 1)) (OrderTwo.residueTotal (r 0) (r 1))
              (OrderTwo.residueShear (r 0) (r 1)) t ∧
          LinearMap.det (skewOrbitOperator v hb) =
            4 * OrderTwo.poleGap (l 0) (l 1) * ‖r 0‖ * ‖r 1‖ *
              regularOmega (OrderTwo.poleGap (l 0) (l 1)) (OrderTwo.residueTotal (r 0) (r 1))
                (OrderTwo.residueShear (r 0) (r 1)) t := by
  classical
  choose psi hroot using (fun i : Fin 2 => IsAlgClosed.exists_pow_nat_eq (r i) (n := 2) (by decide))
  obtain ⟨t, ht0, ht, K, hK, hsign, hmu, _, _⟩ :=
    exists_balanced_hyperbolic_parameter l r psi hl hr hroot
  have hp := SISOGram.roots_ne_zero r psi hr hroot
  have hv : (elementaryFamily (K 0 1) l psi).Minimal := by
    rw [← spectralFamily_elementary K hK]
    exact symmetricSpectralFamily_minimal _ l psi hl hp
  have hT : (elementaryFamily (K 0 1) l psi).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i)) := by
    rw [elementaryFamily_transfer]
    simp only [hroot]
  obtain ⟨hb, hdet⟩ := source_parameter_full_determinant l r psi hl hr hroot K hK hmu t ht0 ht
  refine ⟨t, ht0, ht, elementaryFamily (K 0 1) l psi, hv, hT,
    elementaryFamily_transpose (K 0 1) l psi, hb, ?_, hdet⟩
  rw [elementary_block_determinant, balanced_parameter_omega l r psi hl hr hroot K hK hmu t ht0 ht]

end KempfNess.EntropyTwo
