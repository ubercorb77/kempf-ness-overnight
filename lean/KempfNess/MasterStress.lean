import KempfNess.MasterGram
import KempfNess.SmoothMatrixInverse
import KempfNess.MatrixInverse
import KempfNess.MomentSubmersion

/-!
The actual real Gram-energy derivative, Hermitian stress, and its equivalence to the master matrix and moment map.
-/

namespace KempfNess.Master
open Matrix Realization Shear
open scoped Matrix.Norms.Elementwise ComplexOrder

noncomputable def stress {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  v.A * G⁻¹ * v.Aᴴ - G⁻¹ * v.Aᴴ * G * v.A * G⁻¹ +
    v.B * v.Bᴴ - G⁻¹ * v.Cᴴ * v.C * G⁻¹

theorem stress_hermitian {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian) :
    (stress v G).IsHermitian := by
  simp only [Matrix.IsHermitian, stress, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hG.eq, hG.inv.eq, Matrix.mul_assoc]

theorem stress_congruence {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G.det) :
    G * stress v G * G = master v G := by
  have hl := Matrix.mul_nonsing_inv G hG
  have hr := Matrix.nonsing_inv_mul G hG
  simp only [stress, master, poleMaster, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc G G⁻¹, hl, Matrix.one_mul,
    hr, Matrix.mul_one]

theorem stress_zero_iff_master {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G.det) :
    stress v G = 0 ↔ master v G = 0 := by
  rw [← stress_congruence v G hG]
  constructor
  · intro h
    simp [h]
  · intro h
    have he := congrArg (fun M => G⁻¹ * M * G⁻¹) h
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹ G,
      Matrix.nonsing_inv_mul G hG, Matrix.mul_nonsing_inv G hG,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] using he

theorem master_gauge_congruence {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    master v ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) =
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (gauge g v).moment *
        (g : Matrix (Fin n) (Fin n) ℂ) := by
  exact (gauge_moment_congruence v g).symm

theorem master_zero_iff_gauge_balanced {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    master v ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ)) = 0 ↔
      (gauge g v).MomentZero := by
  exact (gauge_moment_zero_iff_gram_equation v g).symm

theorem trace_stress_pairing {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (v.Aᴴ * H * v.A * G⁻¹ +
        v.Aᴴ * G * v.A * (-G⁻¹ * H * G⁻¹)) +
      Matrix.trace (v.Bᴴ * H * v.B) +
      Matrix.trace (v.C * (-G⁻¹ * H * G⁻¹) * v.Cᴴ) =
      Matrix.trace (stress v G * H) := by
  have ha : Matrix.trace (v.Aᴴ * H * v.A * G⁻¹) =
      Matrix.trace (v.A * G⁻¹ * v.Aᴴ * H) := by
    calc
      _ = Matrix.trace ((v.Aᴴ * H) * (v.A * G⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((v.A * G⁻¹) * (v.Aᴴ * H)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hb : Matrix.trace (v.Aᴴ * G * v.A * (G⁻¹ * H * G⁻¹)) =
      Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A * G⁻¹ * H) := by
    calc
      _ = Matrix.trace ((v.Aᴴ * G * v.A * G⁻¹) * H * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
  have hc : Matrix.trace (v.Bᴴ * H * v.B) = Matrix.trace (v.B * v.Bᴴ * H) :=
    Matrix.trace_mul_cycle _ _ _
  have hd : Matrix.trace (v.C * (G⁻¹ * H * G⁻¹) * v.Cᴴ) =
      Matrix.trace (G⁻¹ * v.Cᴴ * v.C * G⁻¹ * H) := by
    calc
      _ = Matrix.trace (v.Cᴴ * v.C * (G⁻¹ * H * G⁻¹)) := Matrix.trace_mul_cycle _ _ _
      _ = Matrix.trace ((v.Cᴴ * v.C * G⁻¹) * H * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg,
    ha, hb, hc, hd, stress, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_sub]
  ring

theorem hasDerivAt_trace {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (D i j) t) :
    HasDerivAt (fun s => Matrix.trace (M s)) (Matrix.trace D) t :=
  HasDerivAt.fun_sum (fun i _ => hM i i)

theorem gramEnergy_hasDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (M : ℝ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (D i j) t)
    (hdet : (M t).det ≠ 0) :
    HasDerivAt (fun s => gramEnergy v (M s))
      (Matrix.trace (stress v (M t) * D)).re t := by
  have hInv := hasDerivAt_matrix_inv_entry M D t hM hdet
  have hAM : ∀ i j, HasDerivAt (fun s => (v.Aᴴ * M s) i j) ((v.Aᴴ * D) i j) t := by
    intro i j
    simpa only [Matrix.zero_mul, zero_add] using
      hasDerivAt_matrix_mul (fun _ => v.Aᴴ) M 0 D t
        (fun i j => hasDerivAt_const t _) hM i j
  have hAMA : ∀ i j, HasDerivAt (fun s => (v.Aᴴ * M s * v.A) i j)
      ((v.Aᴴ * D * v.A) i j) t := by
    intro i j
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivAt_matrix_mul (fun s => v.Aᴴ * M s) (fun _ => v.A)
        (v.Aᴴ * D) 0 t hAM (fun i j => hasDerivAt_const t _) i j
  have ha := hasDerivAt_trace _ _ t (fun i j =>
    hasDerivAt_matrix_mul (fun s => v.Aᴴ * M s * v.A) (fun s => (M s)⁻¹)
      (v.Aᴴ * D * v.A) (-(M t)⁻¹ * D * (M t)⁻¹) t hAMA hInv i j)
  have hBM : ∀ i j, HasDerivAt (fun s => (v.Bᴴ * M s) i j) ((v.Bᴴ * D) i j) t := by
    intro i j
    simpa only [Matrix.zero_mul, zero_add] using
      hasDerivAt_matrix_mul (fun _ => v.Bᴴ) M 0 D t
        (fun i j => hasDerivAt_const t _) hM i j
  have hb := hasDerivAt_trace _ _ t (fun i j =>
    hasDerivAt_matrix_mul (fun s => v.Bᴴ * M s) (fun _ => v.B)
      (v.Bᴴ * D) 0 t hBM (fun i j => hasDerivAt_const t _) i j)
  have hCM : ∀ i j, HasDerivAt (fun s => (v.C * (M s)⁻¹) i j)
      ((v.C * (-(M t)⁻¹ * D * (M t)⁻¹)) i j) t := by
    intro i j
    simpa only [Matrix.zero_mul, zero_add] using
      hasDerivAt_matrix_mul (fun _ => v.C) (fun s => (M s)⁻¹)
        0 (-(M t)⁻¹ * D * (M t)⁻¹) t (fun i j => hasDerivAt_const t _) hInv i j
  have hc := hasDerivAt_trace _ _ t (fun i j =>
    hasDerivAt_matrix_mul (fun s => v.C * (M s)⁻¹) (fun _ => v.Cᴴ)
      (v.C * (-(M t)⁻¹ * D * (M t)⁻¹)) 0 t hCM
      (fun i j => hasDerivAt_const t _) i j)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((ha.add hb).add hc)
  simpa only [gramEnergy, Matrix.mul_zero, add_zero, trace_stress_pairing,
    Complex.reCLM_apply] using h

theorem gramEnergy_contDiffAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.det ≠ 0) :
    ContDiffAt ℝ ⊤ (gramEnergy v) G := by
  have hInv : ∀ i j, ContDiffAt ℝ ⊤
      (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹ i j) G :=
    real_contDiffAt_matrix_inv_entry id (fun i j => by fun_prop) G hG
  have hEntry : ∀ i j, ContDiffAt ℝ ⊤
      (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) G := by
    intro i j
    fun_prop
  have hComplex : ContDiffAt ℝ ⊤ (fun M : Matrix (Fin n) (Fin n) ℂ =>
      Matrix.trace (v.Aᴴ * M * v.A * M⁻¹) + Matrix.trace (v.Bᴴ * M * v.B) +
        Matrix.trace (v.C * M⁻¹ * v.Cᴴ)) G := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine ((ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => ?_))).add
      (ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => ?_)))).add
      (ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => ?_)))
    · exact (ContDiffAt.sum (fun k _ =>
        (ContDiffAt.sum (fun a _ => contDiffAt_const.mul (hEntry a k))).mul
          contDiffAt_const)).mul (hInv j i)
    · exact (ContDiffAt.sum (fun a _ => contDiffAt_const.mul (hEntry a j))).mul
        contDiffAt_const
    · exact (ContDiffAt.sum (fun a _ => contDiffAt_const.mul (hInv a j))).mul
        contDiffAt_const
  exact Complex.reCLM.contDiff.contDiffAt.comp G hComplex

theorem gramEnergy_line_derivative {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G H : Matrix (Fin n) (Fin n) ℂ) (hG : G.det ≠ 0) :
    HasDerivAt (fun t : ℝ => gramEnergy v (G + t • H))
      (Matrix.trace (stress v G * H)).re 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  simpa only [zero_smul, add_zero] using
    gramEnergy_hasDerivAt v (fun t : ℝ => G + t • H) H 0
      (fun i j => by
        simpa [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul] using
          (hc.mul_const (H i j)).const_add (G i j))
      (by simpa only [zero_smul, add_zero] using hG)

theorem gramEnergy_fderiv_apply {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G H : Matrix (Fin n) (Fin n) ℂ) (hG : G.det ≠ 0) :
    fderiv ℝ (gramEnergy v) G H = (Matrix.trace (stress v G * H)).re := by
  have hl : HasDerivAt (fun t : ℝ => G + t • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add G
  have hd := ((gramEnergy_contDiffAt v G hG).differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h.unique (gramEnergy_line_derivative v G H hG)

noncomputable def hermitianEnergy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : HermitianMatrix n) : ℝ := gramEnergy v G

theorem hermitianEnergy_hasFDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : HermitianMatrix n) (hG : (G : Matrix (Fin n) (Fin n) ℂ).det ≠ 0) :
    HasFDerivAt (hermitianEnergy v)
      ((fderiv ℝ (gramEnergy v) (G : Matrix (Fin n) (Fin n) ℂ)).comp
        (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtypeL) G := by
  exact ((gramEnergy_contDiffAt v G hG).differentiableAt (by simp)).hasFDerivAt.comp G
    (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtypeL.hasFDerivAt

theorem hermitianEnergy_fderiv_apply {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G H : HermitianMatrix n) (hG : (G : Matrix (Fin n) (Fin n) ℂ).det ≠ 0) :
    fderiv ℝ (hermitianEnergy v) G H =
      (Matrix.trace (stress v G * (H : Matrix (Fin n) (Fin n) ℂ))).re := by
  rw [(hermitianEnergy_hasFDerivAt v G hG).fderiv]
  exact gramEnergy_fderiv_apply v G H hG

theorem hermitianEnergy_stationary_iff_stress {n m p : ℕ}
    (v : KempfNess.Realization n m p) (G : HermitianMatrix n)
    (hG : (G : Matrix (Fin n) (Fin n) ℂ).det ≠ 0) :
    fderiv ℝ (hermitianEnergy v) G = 0 ↔ stress v G = 0 := by
  have hs := stress_hermitian v (G : Matrix (Fin n) (Fin n) ℂ) G.property
  constructor
  · intro h
    have he := hermitianEnergy_fderiv_apply v G ⟨stress v G, hs⟩ hG
    rw [h] at he
    have hz : (KempfNess.frobenius (stress v G) (stress v G)).re = 0 := by
      rw [KempfNess.frobenius_eq_trace, hs.eq]
      exact he.symm
    exact (frobenius_self_re_eq_zero_iff _).mp hz
  · intro h
    ext H
    rw [hermitianEnergy_fderiv_apply v G H hG, h]
    simp

theorem hermitianEnergy_stationary_iff_master {n m p : ℕ}
    (v : KempfNess.Realization n m p) (G : HermitianMatrix n)
    (hG : (G : Matrix (Fin n) (Fin n) ℂ).det ≠ 0) :
    fderiv ℝ (hermitianEnergy v) G = 0 ↔ master v G = 0 := by
  rw [hermitianEnergy_stationary_iff_stress v G hG,
    stress_zero_iff_master v G (isUnit_iff_ne_zero.mpr hG)]

theorem positive_gram_stationarity {n m p : ℕ}
    (v : KempfNess.Realization n m p) (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.PosDef) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) = G ∧
      (gauge g v).energy = gramEnergy v G ∧
      (fderiv ℝ (hermitianEnergy v) ⟨G, hG.isHermitian⟩ = 0 ↔ (gauge g v).MomentZero) := by
  obtain ⟨g, hg, he⟩ := exists_gauge_with_gram G hG
  refine ⟨g, hg, he, ?_, ?_⟩
  · rw [gramEnergy_gauge, he]
  · have hdet : G.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)
    rw [hermitianEnergy_stationary_iff_master v ⟨G, hG.isHermitian⟩ hdet]
    change master v G = 0 ↔ _
    rw [← he, master_zero_iff_gauge_balanced]


end KempfNess.Master
