import KempfNess.SpectralResidueDomains
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Pole/residue charts through every minimal simple-spectrum realization
-/

namespace KempfNess.Realization

open scoped Topology Manifold Matrix.Norms.Elementwise
open Matrix

theorem diagonalize_of_distinct_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (l : Fin n → ℂ) (hl : Function.Injective l)
    (heig : ∀ i, Module.End.HasEigenvalue A.mulVecLin (l i)) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, conjugate g A = Matrix.diagonal l := by
  choose w hw using (fun i => (heig i).exists_hasEigenvector)
  let S : Matrix (Fin n) (Fin n) ℂ := fun a i => w i a
  have hli : LinearIndependent ℂ S.col :=
    Module.End.eigenvectors_linearIndependent' A.mulVecLin l hl w hw
  obtain ⟨g, hg⟩ := Matrix.linearIndependent_cols_iff_isUnit.mp hli
  have hAS : A * (g : Matrix (Fin n) (Fin n) ℂ) =
      (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal l := by
    rw [hg]
    ext a i
    have h := congrFun (hw i).apply_eq_smul a
    change (A *ᵥ w i) a = l i * w i a at h
    change (A *ᵥ w i) a = (S * Matrix.diagonal l) a i
    rw [Matrix.mul_diagonal, h]
    exact mul_comm _ _
  refine ⟨g⁻¹, ?_⟩
  simp only [conjugate, inv_inv]
  rw [Matrix.mul_assoc, hAS, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem diagonal_minimal_residues_rank_one {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (i : Fin n) :
    (Conformal.modalResidue v i).rank = 1 := by
  obtain ⟨a, ha⟩ := diagonal_observable_nonzero_columns v hv.2 l hA i
  have hAt : v.transpose.A = Matrix.diagonal l := by
    change v.Aᵀ = Matrix.diagonal l
    rw [hA, Matrix.diagonal_transpose]
  obtain ⟨b, hb⟩ := diagonal_observable_nonzero_columns v.transpose
    ((controllable_iff_transpose_observable v).mp hv.1) l hAt i
  exact vecMulVec_rank_one_of_nonzero_entry (fun a => v.C a i) (fun b => v.B i b) a b ha hb

theorem exists_spectral_parameters_of_simple_spectrum {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (l : Fin n → ℂ) (hl : Function.Injective l)
    (heig : ∀ i, Module.End.HasEigenvalue v.A.mulVecLin (l i)) :
    ∃ pivot : Fin n → Fin m, ∃ out : Fin n → Fin p, ∃ x : SpectralModel p pivot,
      x ∈ spectralResidueParameterOpenSet pivot out ∧ x.1 = l ∧
      (spectralRealization pivot x).rationalTransfer = v.rationalTransfer := by
  obtain ⟨g, hg⟩ := diagonalize_of_distinct_eigenvalues v.A l hl heig
  let w := gauge g v
  have hw : w.Minimal := minimal_gauge v hv g
  have hA : w.A = Matrix.diagonal l := hg
  let R := fun i => Conformal.modalResidue w i
  have hR : ∀ i, (R i).rank = 1 := diagonal_minimal_residues_rank_one w hw l hA
  obtain ⟨pivot, out, x, hx, hdata, _⟩ := exists_spectral_parameters_of_residue_data l R hl hR
  refine ⟨pivot, out, x, hx, congrArg Prod.fst hdata, ?_⟩
  calc
    (spectralRealization pivot x).rationalTransfer = w.rationalTransfer := by
      ext a b
      rw [spectralRealization_transfer_residueData, hdata]
      exact (Conformal.diagonal_transfer_residues w l hA a b).symm
    _ = v.rationalTransfer := rationalTransfer_gauge v g

theorem exists_simple_spectrum_pole_residue_chart {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (l : Fin n → ℂ) (hl : Function.Injective l)
    (heig : ∀ i, Module.End.HasEigenvalue v.A.mulVecLin (l i)) :
    ∃ pivot : Fin n → Fin m, ∃ out : Fin n → Fin p, ∃ x : SpectralModel p pivot,
      ∃ e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p),
      x.1 = l ∧ x ∈ e.source ∧
      e x = transferQuotientMk ⟨v.coordinates, hv⟩ ∧
      e.source ⊆ spectralResidueParameterOpenSet pivot out ∧
      (∀ y ∈ e.source, ∀ hy : (spectralRealization pivot y).Minimal,
        e y = transferQuotientMk (spectralMinimalPoint pivot y hy)) ∧
      (∀ y ∈ e.source,
        spectralResidueParameters pivot out (spectralResidueData pivot y) = y) ∧
      ContMDiffOn (𝓘(ℂ, SpectralModel p pivot)) (𝓘(ℂ, TransferModel n m p)) ⊤ e e.source ∧
      ContMDiffOn (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, SpectralModel p pivot)) ⊤ e.symm e.target := by
  obtain ⟨pivot, out, x, hx, hxl, htransfer⟩ :=
    exists_spectral_parameters_of_simple_spectrum v hv l hl heig
  have hxmin : (spectralRealization pivot x).Minimal :=
    spectralRealization_minimal_of_output_pivot pivot out x hx.1 hx.2
  obtain ⟨e₀, hxe₀, _, hproj, hf, hi⟩ := exists_spectral_quotient_chart pivot x hxmin hx.1
  let e := e₀.restrOpen (spectralResidueParameterOpenSet pivot out)
    (spectralResidueParameterOpenSet pivot out).isOpen
  have hq : e x = transferQuotientMk ⟨v.coordinates, hv⟩ := by
    change e₀ x = _
    rw [hproj x hxe₀ hxmin]
    exact (transferQuotientMk_eq_iff _ _).mpr htransfer
  refine ⟨pivot, out, x, e, hxl, ⟨hxe₀, hx⟩, hq, fun y hy => hy.2,
    fun y hy hym => hproj y hy.1 hym, ?_, ?_, ?_⟩
  · intro y hy
    exact spectralResidueParameters_data pivot out y hy.2.2
  · exact hf.mono (fun _ hy => hy.1)
  · exact hi.mono (fun _ hy => hy.1)

end KempfNess.Realization
