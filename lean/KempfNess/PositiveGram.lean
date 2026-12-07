import KempfNess.MasterStress
import KempfNess.BalancedDimension

/-!
The Gram map is smooth and a submersion at invertible matrices; the positive Gram domain is open.
-/

namespace KempfNess.Master

open Matrix Realization Filter
open scoped Matrix.Norms.Elementwise ComplexOrder Topology

noncomputable def gramHermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : HermitianMatrix n :=
  hermitianProjection n (Mᴴ * M)

theorem gramHermitian_coe {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (gramHermitian M : Matrix (Fin n) (Fin n) ℂ) = Mᴴ * M :=
  hermitianProjection_coe _ (Matrix.isHermitian_transpose_mul_self M)

theorem gramHermitian_contDiff (n : ℕ) : ContDiff ℝ ⊤ (@gramHermitian n) := by
  have hs : ContDiff ℝ ⊤ (star : ℂ → ℂ) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
  have hm : ContDiff ℝ ⊤ (fun M : Matrix (Fin n) (Fin n) ℂ => Mᴴ * M) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  exact (hermitianProjection n).contDiff.comp hm

theorem gramHermitian_line_derivative {n : ℕ} (M H : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => gramHermitian (M + t • H))
      (hermitianProjection n (Hᴴ * M + Mᴴ * H)) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have hl : ∀ i j, HasDerivAt (fun t : ℝ => (M + t • H) i j) (H i j) 0 := by
    intro i j
    simpa [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul] using
      (hc.mul_const (H i j)).const_add (M i j)
  have hprod : HasDerivAt (fun t : ℝ => (M + t • H)ᴴ * (M + t • H))
      (Hᴴ * M + Mᴴ * H) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [zero_smul, add_zero] using
      hasDerivAt_matrix_mul (fun t : ℝ => (M + t • H)ᴴ) (fun t : ℝ => M + t • H)
        Hᴴ H 0 (fun i j => (hl j i).star) hl i j
  exact (hermitianProjection n).hasFDerivAt.comp_hasDerivAt 0 hprod

theorem gramHermitian_fderiv_apply {n : ℕ} (M H : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℝ (@gramHermitian n) M H = hermitianProjection n (Hᴴ * M + Mᴴ * H) := by
  have hl : HasDerivAt (fun t : ℝ => M + t • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add M
  have hd := ((gramHermitian_contDiff n).differentiable (by simp) M).hasFDerivAt
  exact (hd.comp_hasDerivAt_of_eq 0 hl (by simp)).unique (gramHermitian_line_derivative M H)

theorem gramHermitian_derivative_surjective {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Function.Surjective (fderiv ℝ (@gramHermitian n) (g : Matrix (Fin n) (Fin n) ℂ)) := by
  intro K
  let H : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) •
    ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (K : Matrix (Fin n) (Fin n) ℂ))
  have hK : (K : Matrix (Fin n) (Fin n) ℂ)ᴴ = K := K.property
  have hh : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  have hD : Hᴴ * (g : Matrix (Fin n) (Fin n) ℂ) +
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * H = (K : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hK, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      ← Matrix.mul_assoc (g : Matrix (Fin n) (Fin n) ℂ)ᴴ
        (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ,
      hh, Matrix.one_mul]
    rw [← add_smul]
    norm_num
  refine ⟨H, ?_⟩
  rw [gramHermitian_fderiv_apply, hD]
  apply Subtype.ext
  exact hermitianProjection_coe _ hK

theorem positiveGram_isOpen (n : ℕ) :
    IsOpen {G : HermitianMatrix n | (G : Matrix (Fin n) (Fin n) ℂ).PosDef} := by
  apply isOpen_iff_mem_nhds.mpr
  intro G hG
  obtain ⟨g, _, hg⟩ := exists_gauge_with_gram (G : Matrix (Fin n) (Fin n) ℂ) hG
  have hgram : gramHermitian (g : Matrix (Fin n) (Fin n) ℂ) = G := by
    apply Subtype.ext
    rw [gramHermitian_coe, hg]
  have hs : HasStrictFDerivAt (@gramHermitian n)
      (fderiv ℝ (@gramHermitian n) (g : Matrix (Fin n) (Fin n) ℂ))
      (g : Matrix (Fin n) (Fin n) ℂ) :=
    (gramHermitian_contDiff n).hasStrictFDerivAt (by simp)
  have hm := hs.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (gramHermitian_derivative_surjective g))
  have hdet : (g : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hunit : ∀ᶠ M : Matrix (Fin n) (Fin n) ℂ in 𝓝 (g : Matrix (Fin n) (Fin n) ℂ), IsUnit M := by
    have hc := (real_contDiff_matrix_det
      (fun M : Matrix (Fin n) (Fin n) ℂ => M) (fun i j => by fun_prop)).continuous
    filter_upwards [hc.continuousAt.eventually_ne hdet] with M hM
    exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)
  have hpos : ∀ᶠ M : Matrix (Fin n) (Fin n) ℂ in 𝓝 (g : Matrix (Fin n) (Fin n) ℂ),
      (gramHermitian M : Matrix (Fin n) (Fin n) ℂ).PosDef := by
    filter_upwards [hunit] with M hM
    rw [gramHermitian_coe]
    exact Matrix.posDef_iff_eq_conjTranspose_mul_self.mpr ⟨M, hM, rfl⟩
  rw [← hgram, ← hm]
  exact hpos

end KempfNess.Master
