import KempfNess.SISOFrameTransport
import KempfNess.SpectralCharts

/-! The fixed-gauge holomorphic family has the original rational transfer and exact native complex derivatives. -/

namespace KempfNess.SISOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

def point {n : ℕ} (l r : Fin n → ℂ) : (Fin n ⊕ Fin n) → ℂ := Sum.elim l r

noncomputable def family {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (z : (Fin n ⊕ Fin n) → ℂ) : KempfNess.Realization n 1 1 :=
  gauge g (SISOGram.canonical (fun i => z (Sum.inl i)) (fun i => z (Sum.inr i)))

theorem family_point {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l r : Fin n → ℂ) :
    family g (point l r) = gauge g (SISOGram.canonical l r) := rfl

theorem family_transfer {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (z : (Fin n ⊕ Fin n) → ℂ) :
    (family g z).rationalTransfer 0 0 =
      ∑ i, RatFunc.C (z (Sum.inr i)) / (RatFunc.X - RatFunc.C (z (Sum.inl i))) := by
  rw [family, rationalTransfer_gauge, SISOGram.canonical_transfer]

theorem family_line {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (k : Fin n ⊕ Fin n) (t : ℂ) :
    family g (point l r + t • (Pi.single k (1 : ℂ) : (Fin n ⊕ Fin n) → ℂ)) =
      (gauge g (SISOGram.canonical l r)).add ((gauge g (lifts k)).smul t) := by
  rw [family, ← gauge_smul, ← gauge_add]
  apply congrArg (gauge g)
  apply vector_injective
  funext a
  rcases k with k | k
  all_goals rcases a with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩)
  all_goals simp [vector, point, SISOGram.canonical, lifts, poleLift, residueLift,
    Realization.add, Realization.smul, Pi.single_apply, Matrix.diagonal_apply, smul_eq_mul]
  all_goals split_ifs <;> simp_all <;> ring

theorem family_contDiff {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ContDiff ℂ ⊤ (fun z : (Fin n ⊕ Fin n) → ℂ => (family g z).coordinates) := by
  change ContDiff ℂ ⊤ (fun z => ((family g z).A, (family g z).B, (family g z).C))
  apply ContDiff.prodMk
  · apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    simp only [family, Realization.gauge, Realization.conjugate, SISOGram.canonical, Matrix.mul_apply,
      Matrix.diagonal_apply]
    apply ContDiff.sum
    intro b _
    apply ContDiff.mul
    · apply ContDiff.sum
      intro a _
      by_cases h : a = b <;> simp [h] <;> fun_prop
    · fun_prop
  · apply ContDiff.prodMk
    · apply contDiff_pi.2
      intro i
      apply contDiff_pi.2
      intro j
      simp only [family, Realization.gauge, SISOGram.canonical]
      fun_prop
    · apply contDiff_pi.2
      intro i
      apply contDiff_pi.2
      intro j
      simp only [family, Realization.gauge, SISOGram.canonical, Matrix.mul_apply]
      fun_prop

theorem family_line_hasDerivAt {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (k : Fin n ⊕ Fin n) :
    HasDerivAt (fun t : ℂ =>
      (family g (point l r + t • (Pi.single k (1 : ℂ) : (Fin n ⊕ Fin n) → ℂ))).coordinates)
      (gauge g (lifts k)).coordinates 0 := by
  have hd := ((hasDerivAt_id (0 : ℂ)).smul_const
    (gauge g (lifts k)).coordinates).const_add (gauge g (SISOGram.canonical l r)).coordinates
  have he : (fun t : ℂ =>
      (family g (point l r + t • (Pi.single k (1 : ℂ) : (Fin n ⊕ Fin n) → ℂ))).coordinates) =
      fun t => (gauge g (SISOGram.canonical l r)).coordinates +
        t • (gauge g (lifts k)).coordinates := by
    funext t
    rw [family_line]
    rfl
  rw [he]
  simpa using hd

theorem family_fderiv_basis {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (k : Fin n ⊕ Fin n) :
    fderiv ℂ (fun z => (family g z).coordinates) (point l r) (Pi.single k 1) =
      (gauge g (lifts k)).coordinates := by
  have hc : HasDerivAt (fun t : ℂ =>
      point l r + t • (Pi.single k (1 : ℂ) : (Fin n ⊕ Fin n) → ℂ)) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
      (Pi.single k (1 : ℂ) : (Fin n ⊕ Fin n) → ℂ)).const_add (point l r)
  have hF := ((family_contDiff g).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := point l r)
  have hbase : point l r + (0 : ℂ) •
      (Pi.single k (1 : ℂ) : (Fin n ⊕ Fin n) → ℂ) = point l r := by simp
  rw [← hbase] at hF
  have he := hF.comp_hasDerivAt 0 hc
  simpa only [hbase] using he.unique (family_line_hasDerivAt g l r k)

noncomputable def parameterLift {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((Fin n ⊕ Fin n) → ℂ) →ₗ[ℂ] Ambient n 1 1 where
  toFun x := ∑ i, x i • (gauge g (lifts i)).coordinates
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem family_fderiv {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (l r : Fin n → ℂ) (x : (Fin n ⊕ Fin n) → ℂ) :
    fderiv ℂ (fun z => (family g z).coordinates) (point l r) x = parameterLift g x := by
  have hx : x = ∑ i : Fin n ⊕ Fin n,
      x i • (Pi.single i (1 : ℂ) : (Fin n ⊕ Fin n) → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, apply_ite]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, family_fderiv_basis]
  rfl

end KempfNess.SISOFrame
