import KempfNess.SpectralCoverage
import KempfNess.QuotientGradientFlow
import Mathlib.Tactic

/-! Actual learning dynamics close in local pole and rank-one residue coordinates in all state and port dimensions. -/

namespace KempfNess.SpectralClosure

open Realization
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

noncomputable def chartField {n m p : ℕ} {pivot : Fin n → Fin m}
    (E : TransferQuotient n m p → ℝ)
    (e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p))
    (x : SpectralModel p pivot) : SpectralModel p pivot :=
  mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, SpectralModel p pivot)) e.symm (e x)
    (-quotientGradient E (e x))

theorem chart_learning_derivative {n m p : ℕ} (pivot : Fin n → Fin m)
    (e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p))
    (he : ContMDiffOn (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, SpectralModel p pivot)) ⊤
      e.symm e.target)
    (E : TransferQuotient n m p → ℝ) (v : ℝ → MinimalLocus n m p) (t : ℝ)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk (v t)))
    (hv : MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t)
    (hflow : mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) =
      -(minimalLossGradient E (v t)).coordinates)
    (hbal : (minimalRealization (v t)).MomentZero)
    (ht : transferQuotientMk (v t) ∈ e.target) :
    HasDerivAt (fun s => e.symm (transferQuotientMk (v s)))
      (chartField E e (e.symm (transferQuotientMk (v t)))) t := by
  have hi := (contMDiffAt_complex_to_real
    ((he _ ht).contMDiffAt (e.open_target.mem_nhds ht))).mdifferentiableAt (by simp)
  have hq := ((transferQuotientMk_real_contMDiff n m p).mdifferentiableAt (by simp)).comp t hv
  have hd := (hi.hasMFDerivAt.comp t hq.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun s => e.symm (transferQuotientMk (v s)))
    (mfderiv (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, SpectralModel p pivot)) e.symm
      (transferQuotientMk (v t))
      (mfderiv (𝓘(ℝ)) (𝓘(ℝ, TransferModel n m p)) (transferQuotientMk ∘ v) t (1 : ℝ))) t at hd
  rw [minimalGradientFlow_projects_at E v t hE hv hflow hbal] at hd
  have heq : e (e.symm (transferQuotientMk (v t))) = transferQuotientMk (v t) := e.right_inv ht
  unfold chartField
  rw [heq]
  exact hd

noncomputable def residueField {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (E : TransferQuotient n m p → ℝ)
    (e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p))
    (z : SpectralResidueAmbient n m p) : SpectralResidueAmbient n m p :=
  fderiv ℝ (spectralResidueData pivot) (spectralResidueParameters pivot out z)
    (chartField E e (spectralResidueParameters pivot out z))

theorem residue_learning_derivative {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p))
    (hs : e.source ⊆ spectralResidueParameterOpenSet pivot out)
    (he : ContMDiffOn (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, SpectralModel p pivot)) ⊤
      e.symm e.target)
    (E : TransferQuotient n m p → ℝ) (v : ℝ → MinimalLocus n m p) (t : ℝ)
    (hE : MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk (v t)))
    (hv : MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t)
    (hflow : mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) =
      -(minimalLossGradient E (v t)).coordinates)
    (hbal : (minimalRealization (v t)).MomentZero)
    (ht : transferQuotientMk (v t) ∈ e.target) :
    HasDerivAt (fun s => spectralResidueData pivot (e.symm (transferQuotientMk (v s))))
      (residueField pivot out E e
        (spectralResidueData pivot (e.symm (transferQuotientMk (v t))))) t := by
  have hx := hs (e.map_target ht)
  have hi := spectralResidueParameters_data pivot out _ hx.2
  have hd := (((spectralResidueData_contDiff (p := p) pivot).restrict_scalars ℝ).differentiable
    (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (chart_learning_derivative pivot e he E v t hE hv hflow hbal ht)
  simpa only [residueField,hi] using hd

theorem residue_learning_closure {n m p : ℕ}
    (pivot : Fin n → Fin m) (out : Fin n → Fin p)
    (e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p))
    (hs : e.source ⊆ spectralResidueParameterOpenSet pivot out)
    (he : ContMDiffOn (𝓘(ℂ, TransferModel n m p)) (𝓘(ℂ, SpectralModel p pivot)) ⊤
      e.symm e.target)
    (E : TransferQuotient n m p → ℝ)
    (hE : ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) ∞ E)
    (v : ℝ → MinimalLocus n m p) (I : Set ℝ) (hI : Convex ℝ I)
    (hv : ∀ t ∈ I, MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t)
    (hflow : ∀ t ∈ I, mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) =
      -(minimalLossGradient E (v t)).coordinates)
    (a : ℝ) (ha : a ∈ I) (hbal : (minimalRealization (v a)).MomentZero) :
    ∀ t ∈ I, transferQuotientMk (v t) ∈ e.target →
      HasDerivAt (fun s => spectralResidueData pivot (e.symm (transferQuotientMk (v s))))
        (residueField pivot out E e
          (spectralResidueData pivot (e.symm (transferQuotientMk (v t))))) t := by
  have hb := (smooth_quotient_gradient_flow E hE v I hI hv hflow a ha hbal).1
  intro t ht hchart
  exact residue_learning_derivative pivot out e hs he E v t (hE.mdifferentiableAt (by simp))
    (hv t ht) (hflow t ht) (hb t ht) hchart

theorem spectralModel_finrank_real {n m p : ℕ} (pivot : Fin n → Fin m) :
    Module.finrank ℝ (SpectralModel p pivot) = 2*n*(m+p) := by
  have h := Module.finrank_mul_finrank ℝ ℂ (SpectralModel p pivot)
  rw [Complex.finrank_real_complex,spectralModel_finrank] at h
  nlinarith

theorem exists_spectral_learning_closure {n m p : ℕ}
    (v₀ : Realization n m p) (hv₀ : v₀.Minimal)
    (l : Fin n → ℂ) (hl : Function.Injective l)
    (heig : ∀ i, Module.End.HasEigenvalue v₀.A.mulVecLin (l i)) :
    ∃ pivot : Fin n → Fin m, ∃ out : Fin n → Fin p, ∃ x : SpectralModel p pivot,
      ∃ e : PartialHomeomorph (SpectralModel p pivot) (TransferQuotient n m p),
      x.1 = l ∧ x ∈ e.source ∧ e x = transferQuotientMk ⟨v₀.coordinates,hv₀⟩ ∧
      e.source ⊆ spectralResidueParameterOpenSet pivot out ∧
      (∀ y ∈ e.source, ∀ hy : (spectralRealization pivot y).Minimal,
        e y = transferQuotientMk (spectralMinimalPoint pivot y hy)) ∧
      Module.finrank ℝ (SpectralModel p pivot) = 2*n*(m+p) ∧
      ∀ (E : TransferQuotient n m p → ℝ) (v : ℝ → MinimalLocus n m p) (t : ℝ),
        MDifferentiableAt (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ)) E (transferQuotientMk (v t)) →
        MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t →
        mfderiv (𝓘(ℝ)) (𝓘(ℝ, Ambient n m p)) v t (1 : ℝ) =
          -(minimalLossGradient E (v t)).coordinates →
        (minimalRealization (v t)).MomentZero → transferQuotientMk (v t) ∈ e.target →
        HasDerivAt (fun s => spectralResidueData pivot (e.symm (transferQuotientMk (v s))))
          (residueField pivot out E e
            (spectralResidueData pivot (e.symm (transferQuotientMk (v t))))) t := by
  obtain ⟨pivot,out,x,e,hxl,hx,hq,hs,hproj,_,_,hi⟩ :=
    exists_simple_spectrum_pole_residue_chart v₀ hv₀ l hl heig
  exact ⟨pivot,out,x,e,hxl,hx,hq,hs,hproj,spectralModel_finrank_real pivot,
    fun E v t hE hv hf hb ht => residue_learning_derivative pivot out e hs hi E v t hE hv hf hb ht⟩

end KempfNess.SpectralClosure
