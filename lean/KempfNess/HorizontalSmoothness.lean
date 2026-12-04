import KempfNess.SmoothMatrixInverse
import KempfNess.QuotientHorizontalEquiv

/-!
# Joint smoothness of the actual horizontal projection

The horizontal projector is expressed by the inverse of the positive orbit
Gram matrix. This formula proves real smoothness jointly in the realization
and the lifted variation wherever the realization is controllable. It agrees
with the native horizontal projection; no smoothness of a chosen square root
or of a chosen inverse linear equivalence is assumed.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem orbitTangent_vector_contDiff {n m p : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ⊤ (fun x : Ambient n m p =>
      (((coordinateEquiv n m p).symm x).orbitTangent X).vector) := by
  apply contDiff_pi.mpr
  intro a
  rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  all_goals
    simp only [vector, orbitTangent, coordinateEquiv, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.mul_apply]
    fun_prop

theorem orbitMatrix_coordinates_contDiff (n m p : ℕ) :
    ContDiff ℝ ⊤ (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).orbitMatrix) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [orbitMatrix, LinearMap.toMatrix'_apply]
  change ContDiff ℝ ⊤ (fun x : Ambient n m p =>
    (((coordinateEquiv n m p).symm x).orbitTangent
      (stateMatrix (fun j' => if j' = j then 1 else 0))).vector i)
  exact (contDiff_apply ℝ ℂ i).comp (orbitTangent_vector_contDiff _)

noncomputable def horizontalProjectorMatrix {n m p : ℕ} (x : Ambient n m p) :
    Matrix (RealizationIndex n m p) (RealizationIndex n m p) ℂ :=
  let T := ((coordinateEquiv n m p).symm x).orbitMatrix
  1 - T * (Tᴴ * T)⁻¹ * Tᴴ

theorem horizontalProjectorMatrix_mulVec {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Controllable) :
    horizontalProjectorMatrix v.coordinates *ᵥ w.vector = (v.horizontalProjection hv w).vector := by
  change (1 - v.orbitMatrix * (v.orbitMatrixᴴ * v.orbitMatrix)⁻¹ * v.orbitMatrixᴴ) *ᵥ w.vector = _
  rw [horizontalProjection_vector, frameComplement, frameProjector_eq_inverse]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]

theorem horizontalProjectorMatrix_contDiffAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) : ContDiffAt ℝ ⊤ (@horizontalProjectorMatrix n m p) v.coordinates := by
  let T : Ambient n m p → Matrix (RealizationIndex n m p) (StateIndex n) ℂ :=
    fun x => ((coordinateEquiv n m p).symm x).orbitMatrix
  let G : Ambient n m p → Matrix (StateIndex n) (StateIndex n) ℂ := fun x => (T x)ᴴ * T x
  have hT : ∀ i j, ContDiff ℝ ⊤ (fun x => T x i j) := fun i j =>
    (contDiff_apply_apply ℝ ℂ i j).comp (orbitMatrix_coordinates_contDiff n m p)
  have hs : ContDiff ℝ ⊤ (star : ℂ → ℂ) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
  have hG : ∀ i j, ContDiff ℝ ⊤ (fun x => G x i j) := by
    intro i j
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiff.sum (fun k _ => (hs.comp (hT k i)).mul (hT k j))
  have hdet : (G v.coordinates).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (orbitMatrix_gram_posDef v hv).isUnit)
  have hi : ∀ i j, ContDiffAt ℝ ⊤ (fun x => (G x)⁻¹ i j) v.coordinates :=
    real_contDiffAt_matrix_inv_entry G hG v.coordinates hdet
  change ContDiffAt ℝ ⊤ (fun x => 1 - T x * (G x)⁻¹ * (T x)ᴴ) v.coordinates
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact contDiffAt_const.sub (ContDiffAt.sum (fun q _ =>
    (ContDiffAt.sum (fun r _ => (hT i r).contDiffAt.mul (hi r q))).mul
      (hs.comp (hT j q)).contDiffAt))

theorem vectorCoordinates_contDiff (n m p : ℕ) :
    ContDiff ℝ ⊤ (fun x : Ambient n m p => ((coordinateEquiv n m p).symm x).vector) := by
  apply contDiff_pi.mpr
  intro a
  rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  all_goals
    simp only [vector, coordinateEquiv]
    fun_prop

theorem ofVectorCoordinates_contDiff (n m p : ℕ) :
    ContDiff ℝ ⊤ (fun x : RealizationIndex n m p → ℂ => (ofVector x).coordinates) := by
  simp only [ofVector, coordinates]
  fun_prop

noncomputable def horizontalCoordinates {n m p : ℕ} (x y : Ambient n m p) : Ambient n m p :=
  (ofVector (horizontalProjectorMatrix x *ᵥ ((coordinateEquiv n m p).symm y).vector)).coordinates

theorem horizontalCoordinates_eq_projection {n m p : ℕ} (v w : KempfNess.Realization n m p)
    (hv : v.Controllable) :
    horizontalCoordinates v.coordinates w.coordinates = (v.horizontalProjection hv w).coordinates := by
  change (ofVector (horizontalProjectorMatrix v.coordinates *ᵥ w.vector)).coordinates = _
  rw [horizontalProjectorMatrix_mulVec v w hv, ofVector_vector]

theorem horizontalCoordinates_contDiffAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (hv : v.Controllable) (y : Ambient n m p) :
    ContDiffAt ℝ ⊤ (fun z : Ambient n m p × Ambient n m p => horizontalCoordinates z.1 z.2)
      (v.coordinates, y) := by
  have hP := (horizontalProjectorMatrix_contDiffAt v hv).comp (v.coordinates, y) contDiffAt_fst
  have hV := (vectorCoordinates_contDiff n m p).comp
    (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : Ambient n m p × Ambient n m p → Ambient n m p))
  have hf : ContDiffAt ℝ ⊤ (fun z : Ambient n m p × Ambient n m p =>
      horizontalProjectorMatrix z.1 *ᵥ ((coordinateEquiv n m p).symm z.2).vector)
      (v.coordinates, y) := by
    apply contDiffAt_pi.mpr
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum (fun j _ =>
      ((contDiff_apply_apply ℝ ℂ i j).contDiffAt.comp _ hP).mul
        ((contDiff_apply ℝ ℂ j).comp hV).contDiffAt)
  exact (ofVectorCoordinates_contDiff n m p).contDiffAt.comp _ hf

theorem horizontalCoordinates_contMDiff {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    {n m p : ℕ} (f g : M → Ambient n m p)
    (hf : ContMDiff I (𝓘(ℝ, Ambient n m p)) ⊤ f)
    (hg : ContMDiff I (𝓘(ℝ, Ambient n m p)) ⊤ g)
    (hc : ∀ x, ((coordinateEquiv n m p).symm (f x)).Controllable) :
    ContMDiff I (𝓘(ℝ, Ambient n m p)) ⊤ (fun x => horizontalCoordinates (f x) (g x)) := by
  intro x
  have h : ContMDiffAt (𝓘(ℝ, Ambient n m p × Ambient n m p)) (𝓘(ℝ, Ambient n m p)) ⊤
      (fun z : Ambient n m p × Ambient n m p => horizontalCoordinates z.1 z.2) (f x, g x) :=
    (horizontalCoordinates_contDiffAt ((coordinateEquiv n m p).symm (f x)) (hc x)
      (g x)).contMDiffAt
  exact h.comp (f := fun y => (f y, g y)) x ((hf x).prodMk_space (hg x))

end KempfNess.Realization
