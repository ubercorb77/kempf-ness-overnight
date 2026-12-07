import KempfNess.SpectralModel
import KempfNess.RankOneFactors
import KempfNess.ModalMinimality

/-!
# Polynomial residue coordinates and rational holomorphic reconstruction
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

theorem diagonal_observable_nonzero_columns {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Observable)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) :
    ∀ i, ∃ a, v.C a i ≠ 0 := by
  intro i
  by_contra h
  push_neg at h
  have hz : (Pi.single i 1 : Fin n → ℂ) = 0 := by
    apply hv
    intro k
    rw [hA, Matrix.diagonal_pow, Matrix.mulVec_single_one]
    ext a
    simp [Matrix.mul_diagonal, h]
  have h01 := congrFun hz i
  simp at h01

theorem rank_one_reconstruct_from_entry {m p : ℕ} (R : Matrix (Fin p) (Fin m) ℂ)
    (hR : R.rank = 1) (a₀ : Fin p) (b₀ : Fin m) (hentry : R a₀ b₀ ≠ 0)
    (a : Fin p) (b : Fin m) :
    R a b = R a b₀ * (R a₀ b / R a₀ b₀) := by
  obtain ⟨c, r, _, _, he⟩ := KempfNess.Modal.rank_one_exists_factors R hR
  rw [← mul_div_assoc]
  apply (eq_div_iff hentry).mpr
  simp only [he]
  ring

theorem vecMulVec_rank_one_of_nonzero_entry {m p : ℕ}
    (c : Fin p → ℂ) (b : Fin m → ℂ) (a₀ : Fin p) (b₀ : Fin m)
    (hc : c a₀ ≠ 0) (hb : b b₀ ≠ 0) : (Matrix.vecMulVec c b).rank = 1 := by
  have hle := Matrix.rank_vecMulVec_le c b
  have hne : (Matrix.vecMulVec c b).rank ≠ 0 := by
    intro hz
    have hr : LinearMap.range (Matrix.vecMulVec c b).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hz
    have hm : (Matrix.vecMulVec c b).col b₀ ∈
        LinearMap.range (Matrix.vecMulVec c b).mulVecLin :=
      ⟨Pi.single b₀ 1, by simpa only [Matrix.mulVecLin_apply] using Matrix.mulVec_single_one _ _⟩
    rw [hr, Submodule.mem_bot] at hm
    exact mul_ne_zero hc hb (congrFun hm a₀)
  omega

abbrev SpectralResidueAmbient (n m p : ℕ) :=
  (Fin n → ℂ) × (Fin n → Matrix (Fin p) (Fin m) ℂ)

noncomputable def spectralResidueData {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) : SpectralResidueAmbient n m p :=
  (x.1, fun i => Conformal.modalResidue (spectralRealization pivot x) i)

def spectralFreeProjection {n m : ℕ} (pivot : Fin n → Fin m) :
    Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] LinearMap.ker (spectralInputEvaluation pivot) where
  toFun B := ⟨fun i a => if a = pivot i then 0 else B i a, by
    ext i
    simp [spectralInputEvaluation]⟩
  map_add' B D := by
    apply Subtype.ext
    ext i a
    by_cases h : a = pivot i <;> simp [h]
  map_smul' z B := by
    apply Subtype.ext
    ext i a
    by_cases h : a = pivot i <;> simp [h]

noncomputable def spectralResidueParameters {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (z : SpectralResidueAmbient n m p) : SpectralModel p pivot :=
  (z.1, spectralFreeProjection pivot
    (fun i a => z.2 i (out i) a / z.2 i (out i) (pivot i)),
    fun a i => z.2 i a (pivot i))

theorem spectralResidueData_pivot {n m p : ℕ} (pivot : Fin n → Fin m)
    (x : SpectralModel p pivot) (i : Fin n) (a : Fin p) :
    (spectralResidueData pivot x).2 i a (pivot i) = x.2.2 a i := by
  change (spectralRealization pivot x).C a i * (spectralRealization pivot x).B i (pivot i) = _
  rw [spectralRealization_pivot, mul_one]
  simp [spectralRealization, coordinateEquiv, spectralCoordinates, spectralDirection]

theorem spectralResidueParameters_data {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p) (x : SpectralModel p pivot)
    (hC : ∀ i, x.2.2 (out i) i ≠ 0) :
    spectralResidueParameters pivot out (spectralResidueData pivot x) = x := by
  refine Prod.ext (by rfl) ?_
  apply Prod.ext
  · apply Subtype.ext
    ext i a
    change (if a = pivot i then 0 else
      (spectralResidueData pivot x).2 i (out i) a /
        (spectralResidueData pivot x).2 i (out i) (pivot i)) = _
    rw [spectralResidueData_pivot]
    by_cases ha : a = pivot i
    · subst a
      have hz := congrFun x.2.1.property i
      change x.2.1.val i (pivot i) = 0 at hz
      rw [if_pos rfl]
      exact hz.symm
    · simp only [ha, ↓reduceIte]
      simp [spectralResidueData, Conformal.modalResidue, spectralRealization,
        coordinateEquiv, spectralCoordinates, spectralDirection, spectralInputBase, ha, hC i]
  · ext a i
    exact spectralResidueData_pivot pivot x i a

theorem spectralResidueData_parameters {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p) (z : SpectralResidueAmbient n m p)
    (hR : ∀ i, (z.2 i).rank = 1) (hne : ∀ i, z.2 i (out i) (pivot i) ≠ 0) :
    spectralResidueData pivot (spectralResidueParameters pivot out z) = z := by
  refine Prod.ext (by rfl) ?_
  ext i a b
  by_cases hb : b = pivot i
  · subst b
    exact spectralResidueData_pivot pivot (spectralResidueParameters pivot out z) i a
  · simp [spectralResidueData, Conformal.modalResidue, spectralRealization,
      coordinateEquiv, spectralCoordinates, spectralDirection, spectralResidueParameters,
      spectralFreeProjection, spectralInputBase, hb]
    exact (rank_one_reconstruct_from_entry (z.2 i) (hR i) (out i) (pivot i) (hne i) a b).symm

theorem spectralResidueData_rank_one {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p) (x : SpectralModel p pivot)
    (hC : ∀ i, x.2.2 (out i) i ≠ 0) (i : Fin n) :
    ((spectralResidueData pivot x).2 i).rank = 1 := by
  apply vecMulVec_rank_one_of_nonzero_entry
    (fun a => (spectralRealization pivot x).C a i)
    (fun b => (spectralRealization pivot x).B i b) (out i) (pivot i)
  · simpa [spectralRealization, coordinateEquiv, spectralCoordinates, spectralDirection] using hC i
  · rw [spectralRealization_pivot]
    exact one_ne_zero

theorem spectralRealization_minimal_of_output_pivot {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p) (x : SpectralModel p pivot)
    (hl : Function.Injective x.1) (hC : ∀ i, x.2.2 (out i) i ≠ 0) :
    (spectralRealization pivot x).Minimal := by
  apply diagonal_minimal_of_nonzero_ports _ x.1 (spectralRealization_A pivot x) hl
  · intro i
    exact ⟨pivot i, by rw [spectralRealization_pivot]; exact one_ne_zero⟩
  · intro i
    exact ⟨out i, by
      simpa [spectralRealization, coordinateEquiv, spectralCoordinates, spectralDirection] using hC i⟩

theorem spectralResidueData_contDiff {n m p : ℕ} (pivot : Fin n → Fin m) :
    ContDiff ℂ ⊤ (spectralResidueData (p := p) pivot) := by
  apply ContDiff.prodMk contDiff_fst
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  exact ((contDiff_apply_apply ℂ ℂ a i).comp
    (spectralCoordinates_contDiff pivot).snd.snd).mul
      ((contDiff_apply_apply ℂ ℂ i b).comp
        (spectralCoordinates_contDiff pivot).snd.fst)

theorem spectralResidueParameters_contDiffAt {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p) (z : SpectralResidueAmbient n m p)
    (hne : ∀ i, z.2 i (out i) (pivot i) ≠ 0) :
    ContDiffAt ℂ ⊤ (spectralResidueParameters pivot out) z := by
  have hr : ContDiffAt ℂ ⊤
      (fun w : SpectralResidueAmbient n m p =>
        fun i a => w.2 i (out i) a / w.2 i (out i) (pivot i)) z := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro a
    have hn : ContDiff ℂ ⊤ (fun w : SpectralResidueAmbient n m p => w.2 i (out i) a) := by
      fun_prop
    have hd : ContDiff ℂ ⊤ (fun w : SpectralResidueAmbient n m p => w.2 i (out i) (pivot i)) := by
      fun_prop
    exact hn.contDiffAt.div hd.contDiffAt (hne i)
  apply ContDiffAt.prodMk contDiffAt_fst
  apply ContDiffAt.prodMk
  · exact (spectralFreeProjection pivot).toContinuousLinearMap.contDiff.contDiffAt.comp z hr
  · change ContDiffAt ℂ ⊤ (fun w : SpectralResidueAmbient n m p => fun a i => w.2 i a (pivot i)) z
    fun_prop

theorem spectralResidueTransition_contDiffAt {n m p : ℕ}
    (pivot nextPivot : Fin n → Fin m) (nextOut : Fin n → Fin p)
    (x : SpectralModel p pivot)
    (hne : ∀ i, (spectralResidueData pivot x).2 i (nextOut i) (nextPivot i) ≠ 0) :
    ContDiffAt ℂ ⊤ (spectralResidueParameters nextPivot nextOut ∘ spectralResidueData pivot) x :=
  (spectralResidueParameters_contDiffAt nextPivot nextOut (spectralResidueData pivot x) hne).comp x
    (spectralResidueData_contDiff pivot).contDiffAt

end KempfNess.Realization
