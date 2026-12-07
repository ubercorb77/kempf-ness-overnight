import KempfNess.EntropyTwoSource

/-! Unitary invariance and the exact full determinant for every minimal balanced source realization. -/

namespace KempfNess.EntropyTwo

open Matrix Realization MetricTwo

noncomputable def complexConjugateEquiv {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := conjugate g
  invFun := conjugate g⁻¹
  left_inv := GramNormal.conjugate_inverse_cancel g
  right_inv := GramNormal.conjugate_cancel_inverse g
  map_add' X Y := by simp [conjugate, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by simp [conjugate]

theorem complex_orbit_det_unitary {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    LinearMap.det (orbitOperatorLinearMap (gauge g v)) = LinearMap.det (orbitOperatorLinearMap v) := by
  have he : orbitOperatorLinearMap (gauge g v) =
      (complexConjugateEquiv g).toLinearMap.comp
        ((orbitOperatorLinearMap v).comp (complexConjugateEquiv g).symm.toLinearMap) := by
    apply LinearMap.ext
    intro X
    change (gauge g v).orbitOperator X = conjugate g (v.orbitOperator (conjugate g⁻¹ X))
    simpa only [GramNormal.conjugate_cancel_inverse] using
      orbitOperator_gauge_unitary v g hu (conjugate g⁻¹ X)
  rw [he]
  exact LinearMap.det_conj (orbitOperatorLinearMap v) (complexConjugateEquiv g)

theorem source_balanced_full_determinant (v : KempfNess.Realization 2 1 1)
    (hv : v.Minimal) (hmu : v.MomentZero) (l r : Fin 2 → ℂ)
    (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0)
    (hT : v.rationalTransfer 0 0 = ∑ i, RatFunc.C (r i)/(RatFunc.X-RatFunc.C (l i)))
    (t : ℝ) (ht0 : 0 ≤ t)
    (ht : OrderTwo.rootFunction (OrderTwo.poleGap (l 0) (l 1))
      (OrderTwo.residueTotal (r 0) (r 1)) t = OrderTwo.residueShear (r 0) (r 1)) :
    LinearMap.det (skewOrbitOperator v hmu) =
      4 * OrderTwo.poleGap (l 0) (l 1) * ‖r 0‖ * ‖r 1‖ *
        regularOmega (OrderTwo.poleGap (l 0) (l 1)) (OrderTwo.residueTotal (r 0) (r 1))
          (OrderTwo.residueShear (r 0) (r 1)) t := by
  obtain ⟨s, hs0, hs, w, hw, hwT, hws, hwb, _, hwd⟩ := exists_source_determinants l r hl hr
  have hlp : l 0 ≠ l 1 := fun h => (by decide : (0:Fin 2) ≠ 1) (hl h)
  obtain ⟨z, _, hz⟩ := OrderTwo.existsUnique_root_from_data (l 0) (l 1) (r 0) (r 1) hlp
  have hst : s = t := (hz s ⟨hs0,hs⟩).trans (hz t ⟨ht0,ht⟩).symm
  subst s
  have heT : w.rationalTransfer = v.rationalTransfer := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    exact hwT.trans hT.symm
  obtain ⟨g, ⟨hg, hu⟩, _⟩ := balanced_transfer_fiber_unique_unitary w v hw hwb hmu heT
  have hd : LinearMap.det (orbitOperatorLinearMap v) = LinearMap.det (orbitOperatorLinearMap w) := by
    rw [← hg]
    exact complex_orbit_det_unitary w g hu
  rw [orbitOperator_det_real v hmu, orbitOperator_det_real w hwb] at hd
  exact (Complex.ofReal_injective hd).trans hwd

end KempfNess.EntropyTwo
