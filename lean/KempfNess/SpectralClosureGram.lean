import KempfNess.SISOGramSource
import KempfNess.MasterStress
import KempfNess.SpectralCoverage
import KempfNess.QuotientGradientFlow
import Mathlib.Tactic

/-! The actual balanced Gram is the unique positive-definite root of the determinant-cleared master equation. -/

namespace KempfNess.SpectralClosure

open Matrix Realization GramNormal SISOGram
open scoped Topology Manifold ComplexOrder Matrix.Norms.Elementwise

theorem balancedGram_iff_master {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) :
    IsBalancedGram v G ↔ G.PosDef ∧ Master.master v G = 0 := by
  constructor
  · intro h
    obtain ⟨g,rfl,hg⟩ := h
    exact ⟨gauge_gram_posDef g,(Master.master_zero_iff_gauge_balanced v g).mpr hg⟩
  · rintro ⟨hp,hm⟩
    obtain ⟨g,_,hg⟩ := exists_gauge_with_gram G hp
    refine ⟨g,hg,?_⟩
    apply (Master.master_zero_iff_gauge_balanced v g).mp
    rwa [hg]

theorem existsUnique_masterGram {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal) :
    ∃! G : Matrix (Fin n) (Fin n) ℂ, G.PosDef ∧ Master.master v G = 0 := by
  simpa only [balancedGram_iff_master] using existsUnique_balancedGram v hv

noncomputable def gram {n m p : ℕ} (v : Realization n m p) : Matrix (Fin n) (Fin n) ℂ := by
  classical
  exact if hv : v.Minimal then Classical.choose (existsUnique_masterGram v hv) else 0

theorem gram_spec {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal) :
    (gram v).PosDef ∧ Master.master v (gram v) = 0 := by
  rw [gram,dif_pos hv]
  exact (Classical.choose_spec (existsUnique_masterGram v hv)).1

theorem gram_unique {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.PosDef ∧ Master.master v G = 0) : G = gram v :=
  (existsUnique_masterGram v hv).unique hG (gram_spec v hv)

theorem balancedFrame_gram {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : (gauge g v).MomentZero) :
    frameGram g = gram v :=
  gram_unique v hv _ ⟨gauge_gram_posDef g,(Master.master_zero_iff_gauge_balanced v g).mpr hg⟩

noncomputable def polynomialMaster {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  G*v.A*G.adjugate*v.Aᴴ*G - G.det • (v.Aᴴ*G*v.A) +
    G.det • (G*v.B*v.Bᴴ*G) - G.det • (v.Cᴴ*v.C)

theorem polynomialMaster_eq {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hd : G.det ≠ 0) :
    polynomialMaster v G = G.det • Master.master v G := by
  have hi : G.det • G⁻¹ = G.adjugate := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ hd,one_smul]
  unfold polynomialMaster Master.master Master.poleMaster
  rw [← hi]
  simp only [smul_add,smul_sub,smul_mul_assoc,mul_smul_comm]

theorem polynomialMaster_zero_iff {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hd : G.det ≠ 0) :
    polynomialMaster v G = 0 ↔ Master.master v G = 0 := by
  rw [polynomialMaster_eq v G hd]
  simp [hd]

theorem gram_polynomial_spec {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal) :
    (gram v).PosDef ∧ polynomialMaster v (gram v) = 0 := by
  have h := gram_spec v hv
  exact ⟨h.1,(polynomialMaster_zero_iff v _ (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det (gram v)).mp h.1.isUnit))).mpr h.2⟩

theorem gram_polynomial_unique {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.PosDef) (he : polynomialMaster v G = 0) :
    G = gram v := by
  exact gram_unique v hv G ⟨hG,
    (polynomialMaster_zero_iff v G (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit))).mp he⟩

noncomputable def residueGram {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (z : SpectralResidueAmbient n m p) : Matrix (Fin n) (Fin n) ℂ :=
  gram (spectralRealization pivot (spectralResidueParameters pivot out z))

theorem residueRealization_minimal {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (z : SpectralResidueAmbient n m p) (hl : Function.Injective z.1)
    (hz : ∀ i, z.2 i (out i) (pivot i) ≠ 0) :
    (spectralRealization pivot (spectralResidueParameters pivot out z)).Minimal := by
  exact spectralRealization_minimal_of_output_pivot pivot out _ hl hz

theorem residueGram_spec {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (z : SpectralResidueAmbient n m p) (hl : Function.Injective z.1)
    (hR : ∀ i, (z.2 i).rank = 1) (hz : ∀ i, z.2 i (out i) (pivot i) ≠ 0) :
    let v := spectralRealization pivot (spectralResidueParameters pivot out z)
    spectralResidueData pivot (spectralResidueParameters pivot out z) = z ∧
      (residueGram pivot out z).PosDef ∧
      polynomialMaster v (residueGram pivot out z) = 0 ∧
      ∀ G : Matrix (Fin n) (Fin n) ℂ,
        G.PosDef → polynomialMaster v G = 0 → G = residueGram pivot out z := by
  dsimp only
  have hv := residueRealization_minimal pivot out z hl hz
  have hg := gram_polynomial_spec _ hv
  exact ⟨spectralResidueData_parameters pivot out z hR hz,hg.1,hg.2,
    fun G hp he => gram_polynomial_unique _ hv G hp he⟩

theorem balanced_realization_residueGram {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (z : SpectralResidueAmbient n m p) (hl : Function.Injective z.1)
    (hz : ∀ i, z.2 i (out i) (pivot i) ≠ 0)
    (v : Realization n m p) (hv : v.MomentZero)
    (hH : (spectralRealization pivot (spectralResidueParameters pivot out z)).rationalTransfer =
      v.rationalTransfer) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      gauge g (spectralRealization pivot (spectralResidueParameters pivot out z)) = v ∧
      frameGram g = residueGram pivot out z := by
  obtain ⟨g,hg,_⟩ := existsUnique_gauge_of_rationalTransfer_eq _ v
    (residueRealization_minimal pivot out z hl hz) hH
  refine ⟨g,hg,?_⟩
  exact balancedFrame_gram _ (residueRealization_minimal pivot out z hl hz) g (hg.symm ▸ hv)

end KempfNess.SpectralClosure
