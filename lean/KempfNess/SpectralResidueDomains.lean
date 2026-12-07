import KempfNess.SpectralResidues
import KempfNess.SpectralCharts

/-!
# Open rank-one residue patches with their inherited topology
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise

def spectralResidueParameterOpenSet {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p) :
    TopologicalSpace.Opens (SpectralModel p pivot) where
  carrier := {x | Function.Injective x.1 ∧ ∀ i, x.2.2 (out i) i ≠ 0}
  is_open' := by
    apply (spectralSimple_isOpen pivot).inter
    change IsOpen {x : SpectralModel p pivot | ∀ i, x.2.2 (out i) i ≠ 0}
    have he : {x : SpectralModel p pivot | ∀ i, x.2.2 (out i) i ≠ 0} =
        ⋂ i : Fin n, {x : SpectralModel p pivot | x.2.2 (out i) i ≠ 0} := by
      ext x
      simp
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_ne.preimage
    fun_prop

abbrev SpectralResidueLocus (n m p : ℕ) :=
  {z : SpectralResidueAmbient n m p // Function.Injective z.1 ∧ ∀ i, (z.2 i).rank = 1}

def spectralResiduePivotOpenSet {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p) :
    TopologicalSpace.Opens (SpectralResidueLocus n m p) where
  carrier := {z | ∀ i, z.val.2 i (out i) (pivot i) ≠ 0}
  is_open' := by
    have he : {z : SpectralResidueLocus n m p | ∀ i, z.val.2 i (out i) (pivot i) ≠ 0} =
        ⋂ i : Fin n, {z : SpectralResidueLocus n m p | z.val.2 i (out i) (pivot i) ≠ 0} := by
      ext z
      simp
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_ne.preimage
    fun_prop

noncomputable def spectralResidueHomeomorph {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p) :
    spectralResidueParameterOpenSet pivot out ≃ₜ spectralResiduePivotOpenSet pivot out where
  toFun x := ⟨⟨spectralResidueData pivot x.val, x.property.1,
    spectralResidueData_rank_one pivot out x.val x.property.2⟩,
    fun i => by rw [spectralResidueData_pivot]; exact x.property.2 i⟩
  invFun z := ⟨spectralResidueParameters pivot out z.val.val,
    z.val.property.1, fun i => z.property i⟩
  left_inv x := Subtype.ext (spectralResidueParameters_data pivot out x.val x.property.2)
  right_inv z := Subtype.ext (Subtype.ext
    (spectralResidueData_parameters pivot out z.val.val z.val.property.2 z.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (spectralResidueData_contDiff pivot).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    change ContinuousAt (fun w : spectralResiduePivotOpenSet pivot out =>
      spectralResidueParameters pivot out w.val.val) z
    exact (spectralResidueParameters_contDiffAt pivot out z.val.val z.property).continuousAt.comp
      (f := fun w : spectralResiduePivotOpenSet pivot out => w.val.val)
      ((continuous_subtype_val.comp continuous_subtype_val).continuousAt)

theorem rank_one_residue_pivots {n m p : ℕ} (R : Fin n → Matrix (Fin p) (Fin m) ℂ)
    (hR : ∀ i, (R i).rank = 1) :
    ∃ pivot : Fin n → Fin m, ∃ out : Fin n → Fin p, ∀ i, R i (out i) (pivot i) ≠ 0 := by
  have he : ∀ i, ∃ a b, R i a b ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    have hzero : R i = 0 := by ext a b; exact h a b
    have h01 := hR i
    rw [hzero, Matrix.rank_zero] at h01
    exact Nat.zero_ne_one h01
  choose out pivot hne using he
  exact ⟨pivot, out, hne⟩

theorem spectralRealization_transfer_residueData {n m p : ℕ}
    (pivot : Fin n → Fin m) (x : SpectralModel p pivot) (a : Fin p) (b : Fin m) :
    (spectralRealization pivot x).rationalTransfer a b =
      ∑ i, RatFunc.C ((spectralResidueData pivot x).2 i a b) /
        (RatFunc.X - RatFunc.C ((spectralResidueData pivot x).1 i)) :=
  Conformal.diagonal_transfer_residues _ x.1 (spectralRealization_A pivot x) a b

theorem exists_spectral_parameters_of_residue_data {n m p : ℕ}
    (l : Fin n → ℂ) (R : Fin n → Matrix (Fin p) (Fin m) ℂ)
    (hl : Function.Injective l) (hR : ∀ i, (R i).rank = 1) :
    ∃ pivot : Fin n → Fin m, ∃ out : Fin n → Fin p, ∃ x : SpectralModel p pivot,
      x ∈ spectralResidueParameterOpenSet pivot out ∧
      spectralResidueData pivot x = (l, R) ∧ (spectralRealization pivot x).Minimal := by
  obtain ⟨pivot, out, hne⟩ := rank_one_residue_pivots R hR
  let x := spectralResidueParameters pivot out (l, R)
  have hC : ∀ i, x.2.2 (out i) i ≠ 0 := hne
  exact ⟨pivot, out, x, ⟨hl, hC⟩,
    spectralResidueData_parameters pivot out (l, R) hR hne,
    spectralRealization_minimal_of_output_pivot pivot out x hl hC⟩

end KempfNess.Realization
