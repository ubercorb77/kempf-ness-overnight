import KempfNess.MasterStress
import KempfNess.ProfileEnergy
import KempfNess.TorusCalculus
import KempfNess.ConformalEnergy

/-!
Source-indexed Wirtinger derivatives, full profile stationarity, residue/transfer preservation, trace reality, and the normalized diagonal/shear split.
-/

namespace KempfNess.Master
open Matrix Realization Shear
open scoped Matrix.Norms.Elementwise ComplexOrder

noncomputable def inputWeight {n : ℕ} (G Pb : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => G i j * Pb j i

noncomputable def outputWeight {n : ℕ} (G Pc : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => G⁻¹ j i * Pc i j

theorem inputWeight_hermitian {n : ℕ} (G Pb : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hPb : Pb.IsHermitian) : (inputWeight G Pb).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [inputWeight, StarMul.star_mul, hG.apply i j, hPb.apply j i]
  ring

theorem outputWeight_hermitian {n : ℕ} (G Pc : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hPc : Pc.IsHermitian) : (outputWeight G Pc).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [outputWeight, StarMul.star_mul, hG.inv.apply j i, hPc.apply i j]
  ring

theorem input_profile_quadratic {n : ℕ} (G Pb : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin n → ℂ) :
    Matrix.trace (G * Matrix.diagonal (fun i => (t i)⁻¹) * Pb *
      Matrix.diagonal (fun i => (star (t i))⁻¹)) =
      modalPair (inputWeight G Pb) (fun i => (t i)⁻¹) (fun i => (t i)⁻¹) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Matrix.mul_apply (N := Pb), Finset.sum_mul, modalPair, inputWeight, star_inv₀]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem output_profile_quadratic {n : ℕ} (G Pc : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin n → ℂ) :
    Matrix.trace (G⁻¹ * Matrix.diagonal (fun i => star (t i)) * Pc * Matrix.diagonal t) =
      modalPair (outputWeight G Pc) t t := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Matrix.mul_apply (N := Pc), Finset.sum_mul, modalPair, outputWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem profileEnergy_torusQuadratic {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) :
    profileEnergy v G t = (Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A)).re +
      torusQuadratic (inputWeight G (v.B * v.Bᴴ)) (outputWeight G (v.Cᴴ * v.C)) t := by
  rw [profileEnergy_formula, input_profile_quadratic, output_profile_quadratic]
  simp only [torusQuadratic, modalQuadratic, Complex.add_re]
  ring

theorem profileEnergy_fderiv_eq {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    fderiv ℝ (profileEnergy v G) t =
      fderiv ℝ (torusQuadratic (inputWeight G (v.B * v.Bᴴ)) (outputWeight G (v.Cᴴ * v.C))) t := by
  have he : profileEnergy v G = fun z => (Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A)).re +
      torusQuadratic (inputWeight G (v.B * v.Bᴴ)) (outputWeight G (v.Cᴴ * v.C)) z :=
    funext (profileEnergy_torusQuadratic v G)
  rw [he]
  exact (((torusQuadratic_contDiffAt _ _ t ht).differentiableAt (by simp)).hasFDerivAt.const_add _).fderiv

theorem scalar_inverse_square_zero_iff (a b z : ℂ) (hz : z ≠ 0) :
    a - z⁻¹ ^ 2 * b = 0 ↔ z ^ 2 * a = b := by
  have hz2 := pow_ne_zero 2 hz
  rw [sub_eq_zero, inv_pow]
  constructor
  · intro h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hz2, one_mul]
  · intro h
    calc
      a = (z ^ 2)⁻¹ * (z ^ 2 * a) := by rw [← mul_assoc, inv_mul_cancel₀ hz2, one_mul]
      _ = _ := by rw [h]

theorem torusCovector_zero_iff_balance {n : ℕ} (G Pb Pc : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    torusCovector (inputWeight G Pb) (outputWeight G Pc) t = 0 ↔
      torusBalance G Pb Pc t := by
  simp only [funext_iff, Pi.zero_apply, torusCovector, inputWeight, outputWeight, torusBalance]
  apply forall_congr'
  intro i
  exact scalar_inverse_square_zero_iff _ _ _ (star_ne_zero.mpr (ht i))

theorem profileEnergy_stationary_iff_torus {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    fderiv ℝ (profileEnergy v G) t = 0 ↔ torusBalance G (v.B * v.Bᴴ) (v.Cᴴ * v.C) t := by
  rw [profileEnergy_fderiv_eq v G t ht,
    torusQuadratic_stationary_iff _ _
      (inputWeight_hermitian G _ hG (Matrix.isHermitian_mul_conjTranspose_self v.B))
      (outputWeight_hermitian G _ hG (Matrix.isHermitian_transpose_mul_self v.C)) t ht,
    torusCovector_zero_iff_balance G _ _ t ht]

noncomputable def wirtingerBar {n : ℕ} (f : (Fin n → ℂ) → ℝ)
    (t : Fin n → ℂ) (i : Fin n) : ℂ :=
  ((fderiv ℝ f t (Pi.single i 1) : ℝ) : ℂ) / 2 +
    Complex.I * ((fderiv ℝ f t (Pi.single i Complex.I) : ℝ) : ℂ) / 2

theorem torusQuadratic_wirtingerBar {n : ℕ} (Mb Mc : Matrix (Fin n) (Fin n) ℂ)
    (hb : Mb.IsHermitian) (hc : Mc.IsHermitian)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) (i : Fin n) :
    wirtingerBar (torusQuadratic Mb Mc) t i = torusCovector Mb Mc t i := by
  have h1 : (∑ j, star ((Pi.single i (1 : ℂ) : Fin n → ℂ) j) * torusCovector Mb Mc t j) =
      torusCovector Mb Mc t i := by simp [Pi.single_apply]
  have hI : (∑ j, star ((Pi.single i Complex.I : Fin n → ℂ) j) * torusCovector Mb Mc t j) =
      -Complex.I * torusCovector Mb Mc t i := by simp [Pi.single_apply, apply_ite]
  rw [wirtingerBar, torusQuadratic_fderiv_apply Mb Mc hb hc t _ ht,
    torusQuadratic_fderiv_apply Mb Mc hb hc t _ ht, h1, hI]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem profileEnergy_wirtingerBar {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) (i : Fin n) :
    wirtingerBar (profileEnergy v G) t i =
      (∑ j, G⁻¹ j i * (v.Cᴴ * v.C) i j * t j) -
        (star (t i))⁻¹ ^ 2 * (∑ j, G i j * (v.B * v.Bᴴ) j i * (t j)⁻¹) := by
  have he := torusQuadratic_wirtingerBar _ _
    (inputWeight_hermitian G _ hG (Matrix.isHermitian_mul_conjTranspose_self v.B))
    (outputWeight_hermitian G _ hG (Matrix.isHermitian_transpose_mul_self v.C)) t ht i
  simpa only [wirtingerBar, profileEnergy_fderiv_eq v G t ht,
    torusCovector, inputWeight, outputWeight] using he

theorem rescalePorts_modalResidue {n m p : ℕ} (v : KempfNess.Realization n m p)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) (i : Fin n) :
    Conformal.modalResidue (rescalePorts v t) i = Conformal.modalResidue v i := by
  ext a b
  simp only [Conformal.modalResidue, rescalePorts, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_assoc, ← mul_assoc (t i), mul_inv_cancel₀ (ht i), one_mul]

theorem rescalePorts_rationalTransfer {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    (rescalePorts v t).rationalTransfer = v.rationalTransfer := by
  ext a b
  rw [Conformal.diagonal_transfer_residues (rescalePorts v t) l hA,
    Conformal.diagonal_transfer_residues v l hA]
  simp only [rescalePorts_modalResidue v t ht]

theorem full_profile_stationarity {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.PosDef)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) = G ∧
      (gauge g (rescalePorts v t)).energy = profileEnergy v G t ∧
      (gauge g (rescalePorts v t)).rationalTransfer = v.rationalTransfer ∧
      ((fderiv ℝ (hermitianEnergy (rescalePorts v t)) ⟨G, hG.isHermitian⟩ = 0 ∧
        fderiv ℝ (profileEnergy v G) t = 0) ↔ (gauge g (rescalePorts v t)).MomentZero) := by
  obtain ⟨g, hg, he, henergy, hstationary⟩ := positive_gram_stationarity (rescalePorts v t) G hG
  refine ⟨g, hg, he, henergy, ?_, ?_⟩
  · rw [rationalTransfer_gauge, rescalePorts_rationalTransfer v l hA t ht]
  · have hdet := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
    rw [hermitianEnergy_stationary_iff_master _ _ (isUnit_iff_ne_zero.mp hdet),
      profileEnergy_stationary_iff_torus v G hG.isHermitian t ht]
    constructor
    · intro h
      have hm : master (rescalePorts v t) G = 0 := h.1
      rw [← he] at hm
      exact (master_zero_iff_gauge_balanced (rescalePorts v t) g).mp hm
    · intro h
      have hm := (master_zero_iff_gauge_balanced (rescalePorts v t) g).mpr h
      rw [he] at hm
      exact ⟨hm, master_implies_torus v l hA G hdet t ht hm⟩


theorem trace_product_hermitian_star {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    star (Matrix.trace (M * N)) = Matrix.trace (M * N) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hN.eq, hM.eq,
    Matrix.trace_mul_comm]

theorem gramEnergy_complex_value {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian) :
    ((gramEnergy v G : ℝ) : ℂ) =
      Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A) + Matrix.trace (G * (v.B * v.Bᴴ)) +
        Matrix.trace (G⁻¹ * (v.Cᴴ * v.C)) := by
  have ha := trace_product_hermitian_star G⁻¹ (v.Aᴴ * G * v.A) hG.inv
    (Matrix.isHermitian_conjTranspose_mul_mul v.A hG)
  have hb := trace_product_hermitian_star G (v.B * v.Bᴴ) hG
    (Matrix.isHermitian_mul_conjTranspose_self v.B)
  have hc := trace_product_hermitian_star G⁻¹ (v.Cᴴ * v.C) hG.inv
    (Matrix.isHermitian_transpose_mul_self v.C)
  have hs : star (Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A) + Matrix.trace (G * (v.B * v.Bᴴ)) +
        Matrix.trace (G⁻¹ * (v.Cᴴ * v.C))) =
      Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A) + Matrix.trace (G * (v.B * v.Bᴴ)) +
        Matrix.trace (G⁻¹ * (v.Cᴴ * v.C)) := by
    simp only [star_add, hb, hc, Matrix.mul_assoc] at ha ⊢
    rw [ha]
  rw [gramEnergy_trace_form]
  apply Complex.ext
  · rfl
  · have he := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at he
    simp only [Complex.ofReal_im]
    linarith

theorem profileEnergy_complex_value {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian) (t : Fin n → ℂ) :
    ((profileEnergy v G t : ℝ) : ℂ) =
      Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A) +
        Matrix.trace (G * Matrix.diagonal (fun i => (t i)⁻¹) * (v.B * v.Bᴴ) *
          Matrix.diagonal (fun i => (star (t i))⁻¹)) +
        Matrix.trace (G⁻¹ * Matrix.diagonal (fun i => star (t i)) * (v.Cᴴ * v.C) *
          Matrix.diagonal t) := by
  rw [profileEnergy, gramEnergy_complex_value _ G hG,
    rescalePorts_inputGram, rescalePorts_outputGram]
  simp only [rescalePorts, Matrix.mul_assoc]

theorem identity_master_diagonal_iff_torus {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    (∀ i, master (rescalePorts v t) 1 i i = 0) ↔
      torusBalance 1 (v.B * v.Bᴴ) (v.Cᴴ * v.C) t := by
  rw [master_one_diagonal (rescalePorts v t) l hA]
  have he := rescalePorts_port_diagonal_iff v 1 t ht
  simpa only [Matrix.one_mul, inv_one, Matrix.mul_one, Matrix.sub_apply, sub_eq_zero] using he

theorem identity_master_split {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hb : ∀ i, (v.B * v.Bᴴ) i i = (s i : ℂ))
    (hc : ∀ i, (v.Cᴴ * v.C) i i = (s i : ℂ))
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    master (rescalePorts v t) 1 = 0 ↔
      (∀ i, ‖t i‖ = 1) ∧
      (∀ i j, i ≠ j → master (rescalePorts v t) 1 i j = 0) := by
  have hd : (∀ i, master (rescalePorts v t) 1 i i = 0) ↔ ∀ i, ‖t i‖ = 1 := by
    rw [identity_master_diagonal_iff_torus v l hA t ht,
      identity_torus_balance_iff s hs _ _ hb hc t ht]
  constructor
  · intro h
    exact ⟨hd.mp (by simp [h]), by simp [h]⟩
  · rintro ⟨hdiag, hoff⟩
    ext i j
    by_cases hij : i = j
    · subst j
      exact hd.mpr hdiag i
    · exact hoff i j hij

theorem identity_stress_eq_master {n m p : ℕ} (v : KempfNess.Realization n m p) :
    stress v 1 = master v 1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using stress_congruence v 1 (by simp)

theorem normalized_identity_stress_split {n m p : ℕ}
    (l : Fin n → ℂ) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (b : Matrix (Fin n) (Fin m) ℂ) (c : Matrix (Fin p) (Fin n) ℂ)
    (hb : ∀ i, ∑ j, Complex.normSq (b i j) = 1)
    (hc : ∀ i, ∑ a, Complex.normSq (c a i) = 1)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    let v : KempfNess.Realization n m p :=
      ⟨Matrix.diagonal l, Matrix.diagonal (fun i => (Real.sqrt (s i) : ℂ)) * b,
        c * Matrix.diagonal (fun i => (Real.sqrt (s i) : ℂ))⟩
    stress (rescalePorts v t) 1 = 0 ↔
      (∀ i, ‖t i‖ = 1) ∧ (∀ i j, i ≠ j → stress (rescalePorts v t) 1 i j = 0) := by
  let v : KempfNess.Realization n m p :=
    ⟨Matrix.diagonal l, Matrix.diagonal (fun i => (Real.sqrt (s i) : ℂ)) * b,
      c * Matrix.diagonal (fun i => (Real.sqrt (s i) : ℂ))⟩
  change stress (rescalePorts v t) 1 = 0 ↔
    (∀ i, ‖t i‖ = 1) ∧ (∀ i j, i ≠ j → stress (rescalePorts v t) 1 i j = 0)
  have hB : ∀ i, (v.B * v.Bᴴ) i i = (s i : ℂ) :=
    Conformal.normalized_inputGram_diagonal s (fun i => (hs i).le) b hb
  have hC : ∀ i, (v.Cᴴ * v.C) i i = (s i : ℂ) :=
    Conformal.normalized_outputGram_diagonal s (fun i => (hs i).le) c hc
  simp only [identity_stress_eq_master]
  exact identity_master_split v l rfl s hs hB hC t ht


end KempfNess.Master
