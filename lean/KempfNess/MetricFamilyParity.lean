import KempfNess.MetricParity

/-! Native complex derivatives of locally symmetric holomorphic families are even and their projection removes only skew generators. -/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem symmetric_family_derivative_even {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n m : ℕ} {f : E → Ambient n m m}
    {f' : E →L[ℂ] Ambient n m m} {x : E} (hd : HasFDerivAt f f' x)
    (hs : ∀ᶠ y in 𝓝 x, transposeOperator n m m (f y) = f y) (ξ : E) :
    transposeOperator n m m (f' ξ) = f' ξ := by
  have ht := (transposeOperator n m m).hasFDerivAt.comp x hd
  have hsame : HasFDerivAt f ((transposeOperator n m m).comp f') x :=
    ht.congr_of_eventuallyEq (hs.mono (fun _ h => h.symm))
  have he := hsame.unique hd
  exact congrArg (fun L : E →L[ℂ] Ambient n m m => L ξ) he

theorem symmetric_family_lift_even {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n m : ℕ} {f : E → Ambient n m m}
    {f' : E →L[ℂ] Ambient n m m} {x : E} (hd : HasFDerivAt f f' x)
    (hs : ∀ᶠ y in 𝓝 x, transposeOperator n m m (f y) = f y) (ξ : E) :
    ((coordinateEquiv n m m).symm (f' ξ)).transpose =
      (coordinateEquiv n m m).symm (f' ξ) := by
  apply (coordinateEquiv n m m).injective
  exact symmetric_family_derivative_even hd hs ξ

theorem symmetric_family_horizontal_only_skew {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n m : ℕ} {f : E → Ambient n m m}
    {f' : E →L[ℂ] Ambient n m m} {x : E} (hd : HasFDerivAt f f' x)
    (hs : ∀ᶠ y in 𝓝 x, transposeOperator n m m (f y) = f y)
    (hc : ((coordinateEquiv n m m).symm (f x)).Controllable) (ξ : E) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, Xᵀ = -X ∧
      ((coordinateEquiv n m m).symm (f x)).horizontalProjection hc
        ((coordinateEquiv n m m).symm (f' ξ)) =
      ((coordinateEquiv n m m).symm (f' ξ)).add
        ((((coordinateEquiv n m m).symm (f x)).orbitTangent X).smul (-1)) := by
  have hv : ((coordinateEquiv n m m).symm (f x)).transpose =
      (coordinateEquiv n m m).symm (f x) := by
    apply (coordinateEquiv n m m).injective
    exact Filter.EventuallyEq.eq_of_nhds hs
  obtain ⟨X, hX, he, _⟩ := horizontalProjection_only_skew
    ((coordinateEquiv n m m).symm (f x)) ((coordinateEquiv n m m).symm (f' ξ))
      hc hv (symmetric_family_lift_even hd hs ξ)
  exact ⟨X, hX, he⟩


end KempfNess.Realization
