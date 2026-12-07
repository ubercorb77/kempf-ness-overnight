import KempfNess.HankelSpectral
import KempfNess.SpectralCoverage

/-!
Native spectral Hankel derivatives, local eigenframes and complete simple-spectrum coverage.
-/

namespace KempfNess.SpectralHankel
open Matrix Realization
open scoped Topology

noncomputable def variation {n m p : ℕ} (l : Fin n → ℂ)
    (R : Fin n → Matrix (Fin p) (Fin m) ℂ) (dl : Fin n → ℂ)
    (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (a b : ℕ) :
    Matrix (Fin p) (Fin m) ℂ := fun i j =>
      (∑ s, dl s * ((a : ℂ) * l s ^ (a-1) * R s i j * l s ^ b +
        l s ^ a * R s i j * ((b : ℂ) * l s ^ (b-1)))) +
      ∑ s, l s ^ a * dR s i j * l s ^ b

theorem spectral_hasDerivAt {n m p : ℕ} (l : ℝ → Fin n → ℂ)
    (R : ℝ → Fin n → Matrix (Fin p) (Fin m) ℂ) (dl : Fin n → ℂ)
    (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hl : ∀ s, HasDerivAt (fun u => l u s) (dl s) t)
    (hR : ∀ s i j, HasDerivAt (fun u => R u s i j) (dR s i j) t)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    HasDerivAt (fun u => spectral (l u) (R u) a b i j)
      (variation (l t) (R t) dl dR a b i j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun s _ => (((hl s).fun_pow a).mul (hR s i j)).mul ((hl s).fun_pow b))
  change HasDerivAt (fun u => ∑ s, l u s ^ a * R u s i j * l u s ^ b) _ t
  convert h using 1
  simp only [variation, ← Finset.sum_add_distrib, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem block_hasDerivAt_of_spectral {n m p : ℕ} (v : ℝ → Realization n m p)
    (l : ℝ → Fin n → ℂ) (R : ℝ → Fin n → Matrix (Fin p) (Fin m) ℂ)
    (dl : Fin n → ℂ) (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (he : ∀ u a b, block (v u) a b = spectral (l u) (R u) a b)
    (hl : ∀ s, HasDerivAt (fun u => l u s) (dl s) t)
    (hR : ∀ s i j, HasDerivAt (fun u => R u s i j) (dR s i j) t)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    HasDerivAt (fun u => block (v u) a b i j)
      (variation (l t) (R t) dl dR a b i j) t := by
  simpa only [he] using spectral_hasDerivAt l R dl dR t hl hR a b i j

theorem eigenframe_block_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : ℝ → Fin n → ℂ)
    (dl : Fin n → ℂ) (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hA : ∀ u, (gauge (g u)⁻¹ (v u)).A = Matrix.diagonal (l u))
    (hl : ∀ s, HasDerivAt (fun u => l u s) (dl s) t)
    (hR : ∀ s i j, HasDerivAt
      (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)) s i j) (dR s i j) t)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    HasDerivAt (fun u => block (v u) a b i j)
      (variation (l t) (Conformal.modalResidue (gauge (g t)⁻¹ (v t))) dl dR a b i j) t := by
  apply block_hasDerivAt_of_spectral v l
    (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u))) dl dR t _ hl hR a b i j
  intro u a b
  exact eigenframe_block (v u) (g u) (l u) (hA u) a b

theorem native_hankel_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : ℝ → Fin n → ℂ)
    (dl : Fin n → ℂ) (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hA : ∀ u, (gauge (g u)⁻¹ (v u)).A = Matrix.diagonal (l u))
    (hl : ∀ s, HasDerivAt (fun u => l u s) (dl s) t)
    (hR : ∀ s i j, HasDerivAt
      (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)) s i j) (dR s i j) t)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    HasDerivAt (fun u => (v u).hankelMap (Finsupp.single (b,j) 1) a i)
      (variation (l t) (Conformal.modalResidue (gauge (g t)⁻¹ (v t))) dl dR a b i j) t := by
  simpa only [block_native] using eigenframe_block_hasDerivAt v g l dl dR t hA hl hR a b i j

theorem local_eigenframe_block_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : ℝ → Fin n → ℂ)
    (dl : Fin n → ℂ) (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hA : ∀ᶠ u in 𝓝 t, (gauge (g u)⁻¹ (v u)).A = Matrix.diagonal (l u))
    (hl : ∀ s, HasDerivAt (fun u => l u s) (dl s) t)
    (hR : ∀ s i j, HasDerivAt
      (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)) s i j) (dR s i j) t)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    HasDerivAt (fun u => block (v u) a b i j)
      (variation (l t) (Conformal.modalResidue (gauge (g t)⁻¹ (v t))) dl dR a b i j) t := by
  apply (spectral_hasDerivAt l (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)))
    dl dR t hl hR a b i j).congr_of_eventuallyEq
  filter_upwards [hA] with u hu
  exact congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M i j)
    (eigenframe_block (v u) (g u) (l u) hu a b)

theorem local_native_hankel_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : ℝ → Fin n → ℂ)
    (dl : Fin n → ℂ) (dR : Fin n → Matrix (Fin p) (Fin m) ℂ) (t : ℝ)
    (hA : ∀ᶠ u in 𝓝 t, (gauge (g u)⁻¹ (v u)).A = Matrix.diagonal (l u))
    (hl : ∀ s, HasDerivAt (fun u => l u s) (dl s) t)
    (hR : ∀ s i j, HasDerivAt
      (fun u => Conformal.modalResidue (gauge (g u)⁻¹ (v u)) s i j) (dR s i j) t)
    (a b : ℕ) (i : Fin p) (j : Fin m) :
    HasDerivAt (fun u => (v u).hankelMap (Finsupp.single (b,j) 1) a i)
      (variation (l t) (Conformal.modalResidue (gauge (g t)⁻¹ (v t))) dl dR a b i j) t := by
  simpa only [block_native] using local_eigenframe_block_hasDerivAt v g l dl dR t hA hl hR a b i j

theorem simple_spectrum_hankel {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal)
    (l : Fin n → ℂ) (hl : Function.Injective l)
    (heig : ∀ i, Module.End.HasEigenvalue v.A.mulVecLin (l i)) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (gauge g v).A = Matrix.diagonal l ∧
      (∀ s, (Conformal.modalResidue (gauge g v) s).rank = 1) ∧
      ∀ a b, block v a b = spectral l (Conformal.modalResidue (gauge g v)) a b := by
  obtain ⟨g, hg⟩ := diagonalize_of_distinct_eigenvalues v.A l hl heig
  have hA : (gauge g v).A = Matrix.diagonal l := hg
  refine ⟨g, hA, diagonal_minimal_residues_rank_one (gauge g v) (minimal_gauge v hv g) l hA, ?_⟩
  intro a b
  rw [← block_gauge v g]
  exact diagonal_block (gauge g v) l hA a b

end KempfNess.SpectralHankel
