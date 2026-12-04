import KempfNess.QuotientSections

/-!
# Transfer coefficients on the quotient manifold

Each actual Markov coefficient is complex smooth on the quotient manifold.
The coefficients separate gauge classes, and the local frame sections
represent exactly the rational transfer of the original class.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem complex_contDiff_markov_coordinates (n m p k : ℕ) :
    ContDiff ℂ ⊤ (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).markov k) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℂ ⊤ (fun x : Ambient n m p => (x.2.2 * x.1 ^ k * x.2.1) i j)
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun a _ =>
    (ContDiff.sum (fun b _ =>
      (((contDiff_apply_apply ℂ ℂ i b).comp contDiff_snd.snd).mul
        (complex_contDiff_state_power n m p k b a)))).mul
      ((contDiff_apply_apply ℂ ℂ a j).comp contDiff_snd.fst))

theorem quotientMarkov_coefficient_contMDiff (n m p k : ℕ) :
    ContMDiff (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Matrix (Fin p) (Fin m) ℂ)) ⊤
      (fun q : TransferQuotient n m p => quotientMarkov q k) := by
  apply contMDiff_iff.mpr
  refine ⟨(continuous_apply k).comp (quotientMarkov_continuous n m p), ?_⟩
  intro q y
  have h := (complex_contDiff_markov_coordinates n m p k).comp_contDiffOn
    (framedChart_inv_contDiff (quotientFramedPoint q).1 (quotientFramedPoint q).2)
  simpa only [mfld_simps, quotient_chartAt, quotientChart_symm, quotientChart_target,
    framedProjection, quotientMarkov_mk, framedMinimal, minimalRealization, Function.comp_def]
    using h

theorem quotient_eq_iff_markov_eq {n m p : ℕ} (q r : TransferQuotient n m p) :
    q = r ↔ ∀ k, quotientMarkov q k = quotientMarkov r k :=
  ⟨fun h => h ▸ fun _ => rfl, fun h => quotientMarkov_injective n m p (funext h)⟩

theorem quotient_eq_iff_transfer_eq {n m p : ℕ} (q r : TransferQuotient n m p) :
    q = r ↔ quotientTransfer q = quotientTransfer r :=
  ⟨congrArg quotientTransfer, fun h => quotientTransfer_injective n m p h⟩

theorem quotientFrame_section_transfer {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (q : quotientFrameDomain (p := p) c) :
    ((coordinateEquiv n m p).symm ((framedQuotientHomeomorph c).symm q).val).rationalTransfer =
      quotientTransfer q.val :=
  congrArg quotientTransfer (quotientFrame_section_rightInverse c q)

end KempfNess.Realization
