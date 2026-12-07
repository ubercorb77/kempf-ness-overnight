import KempfNess.SpectralClosureGram
import KempfNess.SpectralLearningClosure

/-! The spectral chart and transfer fiber identify the actual normalized eigenframe Gram with the balancing root. -/

namespace KempfNess.SpectralClosure

open Matrix Realization GramNormal
open scoped Topology Manifold Matrix.Norms.Elementwise

theorem chart_point_transfer {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p))
    (hs : e.source ⊆ spectralResidueParameterOpenSet pivot out)
    (hproj : ∀ y ∈ e.source, ∀ hy : (spectralRealization pivot y).Minimal,
      e y = transferQuotientMk (spectralMinimalPoint pivot y hy))
    (v : MinimalLocus n m p) (hv : transferQuotientMk v ∈ e.target) :
    (spectralRealization pivot (e.symm (transferQuotientMk v))).rationalTransfer =
      (minimalRealization v).rationalTransfer := by
  have hx := hs (e.map_target hv)
  have hm := spectralRealization_minimal_of_output_pivot pivot out _ hx.1 hx.2
  have hq : transferQuotientMk
      (spectralMinimalPoint pivot (e.symm (transferQuotientMk v)) hm) = transferQuotientMk v :=
    (hproj _ (e.map_target hv) hm).symm.trans (e.right_inv hv)
  exact (transferQuotientMk_eq_iff
    (spectralMinimalPoint pivot (e.symm (transferQuotientMk v)) hm) v).mp hq

theorem chart_balanced_gram {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p))
    (hs : e.source ⊆ spectralResidueParameterOpenSet pivot out)
    (hproj : ∀ y ∈ e.source, ∀ hy : (spectralRealization pivot y).Minimal,
      e y = transferQuotientMk (spectralMinimalPoint pivot y hy))
    (v : MinimalLocus n m p) (hbal : (minimalRealization v).MomentZero)
    (hv : transferQuotientMk v ∈ e.target) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      gauge g (spectralRealization pivot (e.symm (transferQuotientMk v))) = minimalRealization v ∧
      frameGram g = residueGram pivot out
        (spectralResidueData pivot (e.symm (transferQuotientMk v))) := by
  have hx := hs (e.map_target hv)
  have hi := spectralResidueParameters_data pivot out _ hx.2
  have hm := spectralRealization_minimal_of_output_pivot pivot out _ hx.1 hx.2
  obtain ⟨g,hg,_⟩ := existsUnique_gauge_of_rationalTransfer_eq _ (minimalRealization v) hm
    (chart_point_transfer pivot out e hs hproj v hv)
  refine ⟨g,hg,?_⟩
  unfold residueGram
  rw [hi]
  exact balancedFrame_gram _ hm g (hg.symm ▸ hbal)

theorem normalized_frame_rescaling {n m p : ℕ}
    (v : Realization n m p) (hv : v.Minimal)
    (g d : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : (gauge g v).MomentZero) :
    frameGram (g*d) = (d : Matrix (Fin n) (Fin n) ℂ)ᴴ * gram v *
      (d : Matrix (Fin n) (Fin n) ℂ) := by
  rw [← balancedFrame_gram v hv g hg]
  simp only [frameGram,Units.val_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem chart_balanced_gram_pointwise_unique {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p))
    (hs : e.source ⊆ spectralResidueParameterOpenSet pivot out)
    (v : MinimalLocus n m p) (hv : transferQuotientMk v ∈ e.target)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : gauge g (spectralRealization pivot (e.symm (transferQuotientMk v))) =
      minimalRealization v) (hbal : (minimalRealization v).MomentZero) :
    frameGram g = residueGram pivot out
      (spectralResidueData pivot (e.symm (transferQuotientMk v))) := by
  have hx := hs (e.map_target hv)
  unfold residueGram
  rw [spectralResidueParameters_data pivot out _ hx.2]
  exact balancedFrame_gram _ (spectralRealization_minimal_of_output_pivot pivot out _ hx.1 hx.2)
    g (hg.symm ▸ hbal)

end KempfNess.SpectralClosure
