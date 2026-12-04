import KempfNess.QuotientVariation

/-!
# Surjectivity of the actual quotient differential

The smooth local frame sections take values in the inherited minimal
manifold. Differentiating their right-inverse identity supplies a right
inverse to the quotient differential. Every minimal representative lies
on an identity-frame slice, so this applies at every point.
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def quotientSection {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (q : quotientFrameDomain (p := p) c) : MinimalLocus n m p :=
  framedMinimal c ((framedQuotientHomeomorph c).symm q)

theorem quotientSection_contMDiff {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContMDiff (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Ambient n m p)) ⊤
      (quotientSection (p := p) c) :=
  (contMDiff_minimal_iff (𝓘(ℂ, TransferModel n m p)) _).mpr
    (quotientFrame_section_contMDiff c)

theorem quotientSection_rightInverse {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (q : quotientFrameDomain (p := p) c) :
    transferQuotientMk (quotientSection c q) = q.val :=
  quotientFrame_section_rightInverse c q

theorem quotientSection_framed {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (v : FramedLocus n m p c) :
    quotientSection c (framedQuotientHomeomorph c v) = framedMinimal c v :=
  congrArg (framedMinimal c) ((framedQuotientHomeomorph c).symm_apply_apply v)

theorem quotientDerivative_section {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (q : quotientFrameDomain (p := p) c) :
    (quotientDerivative (quotientSection c q)).comp
      (mfderiv (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Ambient n m p)) (quotientSection c) q) =
        ContinuousLinearMap.id ℂ (TransferModel n m p) := by
  have hd := mfderiv_comp q
    ((transferQuotientMk_contMDiff n m p).mdifferentiableAt (by simp))
    ((quotientSection_contMDiff c).mdifferentiableAt (by simp))
  have he : transferQuotientMk ∘ quotientSection (p := p) c =
      (Subtype.val : quotientFrameDomain (p := p) c → TransferQuotient n m p) :=
    funext (quotientSection_rightInverse c)
  rw [he, openInclusion_mfderiv] at hd
  exact hd.symm

theorem quotientDerivative_surjective {n m p : ℕ} (v : MinimalLocus n m p) :
    Function.Surjective (quotientDerivative v) := by
  obtain ⟨c, hc⟩ := controllable_exists_reachFrame_identity (minimalRealization v) v.property.1
  let w : FramedLocus n m p c := ⟨v.val, v.property, hc⟩
  let q := framedQuotientHomeomorph c w
  have he : quotientSection c q = v := quotientSection_framed c w
  have hd := quotientDerivative_section c q
  rw [he] at hd
  intro ξ
  refine ⟨mfderiv (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, Ambient n m p))
    (quotientSection c) q ξ, ?_⟩
  exact congrArg (fun L : TransferModel n m p →L[ℂ] TransferModel n m p => L ξ) hd

theorem quotientDerivative_range {n m p : ℕ} (v : MinimalLocus n m p) :
    LinearMap.range (quotientDerivative v) = ⊤ :=
  LinearMap.range_eq_top.mpr (quotientDerivative_surjective v)

theorem quotientDerivative_kernel_finrank {n m p : ℕ} (v : MinimalLocus n m p) :
    Module.finrank ℂ (LinearMap.ker (quotientDerivative v)) = n * n := by
  have hd := LinearMap.finrank_range_add_finrank_ker
    (quotientDerivative v : Ambient n m p →ₗ[ℂ] TransferModel n m p)
  have hr : LinearMap.range
      (quotientDerivative v : Ambient n m p →ₗ[ℂ] TransferModel n m p) = ⊤ :=
    LinearMap.range_eq_top.mpr (quotientDerivative_surjective v)
  rw [hr, finrank_top, transferModel_finrank, ambient_finrank_complex] at hd
  change n * (m + p) + Module.finrank ℂ (LinearMap.ker (quotientDerivative v)) =
    n * n + n * m + p * n at hd
  nlinarith

theorem quotientMarkovDerivative_separates {n m p : ℕ} (q : TransferQuotient n m p)
    (ξ : TransferModel n m p) :
    (∀ k, quotientMarkovDerivative q k ξ = 0) ↔ ξ = 0 := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := transferQuotientMk_surjective n m p q
    obtain ⟨x, rfl⟩ := quotientDerivative_surjective v ξ
    exact (quotientDerivative_zero_iff_markovVariation_zero v ((coordinateEquiv n m p).symm x)).mpr
      (fun k => (quotientMarkovDerivative_apply_quotientDerivative v
        ((coordinateEquiv n m p).symm x) k).symm.trans (h k))
  · rintro rfl k
    exact map_zero _

end KempfNess.Realization
