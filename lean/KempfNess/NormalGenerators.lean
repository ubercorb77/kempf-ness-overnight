import KempfNess.SpectralElliptic
import KempfNess.SymmetricExistence

/-!
Corollary 3.3: the normalized diagonal and pair generators, their MIMO energies, unitary eigenframe transport and exact SISO residue magnitudes.
-/

namespace KempfNess.SpectralElliptic
open Matrix Realization Conformal GramNormal
open scoped ComplexOrder

noncomputable def diagonalGenerator {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single i i Complex.I

noncomputable def pairGenerator {n : ℕ} (i j : Fin n) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single i j z - Matrix.single j i (star z)

theorem diagonalGenerator_skew {n : ℕ} (i : Fin n) :
    (diagonalGenerator i)ᴴ = -diagonalGenerator i := by
  rw [diagonalGenerator, Matrix.conjTranspose_single]
  ext a b
  simp [Matrix.single, apply_ite]

theorem pairGenerator_skew {n : ℕ} (i j : Fin n) (z : ℂ) :
    (pairGenerator i j z)ᴴ = -pairGenerator i j z := by
  simp only [pairGenerator, Matrix.conjTranspose_sub, Matrix.conjTranspose_single,
    star_star, neg_sub]

theorem single_mul_entry {n m : ℕ} (i j a : Fin n) (z : ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) (b : Fin m) :
    (Matrix.single i j z * B) a b = if a = i then z * B j b else 0 := by
  by_cases h : a = i
  · subst a
    simp [Matrix.single_mul_apply_same]
  · simp [h, Matrix.single_mul_apply_of_ne z i j a b h B]

theorem mul_single_entry {n p : ℕ} (i j b : Fin n) (z : ℂ)
    (C : Matrix (Fin p) (Fin n) ℂ) (a : Fin p) :
    (C * Matrix.single i j z) a b = if b = j then C a i * z else 0 := by
  by_cases h : b = j
  · subst b
    simp [Matrix.mul_single_apply_same]
  · simp [h, Matrix.mul_single_apply_of_ne z i j a b h C]

theorem two_support_normSq {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : ℂ) :
    (∑ k : Fin n, Complex.normSq ((if k = i then a else 0) -
      (if k = j then b else 0))) = Complex.normSq a + Complex.normSq b := by
  have he (k : Fin n) :
      Complex.normSq ((if k = i then a else 0) - (if k = j then b else 0)) =
        (if k = i then Complex.normSq a else 0) +
          (if k = j then Complex.normSq b else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j <;> simp [hi, hj, hij.symm]
  simp only [he, Finset.sum_add_distrib]
  simp

theorem diagonalGenerator_commutes {n : ℕ} (l : Fin n → ℂ) (i : Fin n) :
    diagonalGenerator i * Matrix.diagonal l - Matrix.diagonal l * diagonalGenerator i = 0 := by
  ext a b
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp_all [diagonalGenerator, Matrix.single, Matrix.mul_diagonal,
      Matrix.diagonal_mul, mul_comm, eq_comm]

theorem diagonalGenerator_energy {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (i : Fin n) :
    (v.orbitTangent (diagonalGenerator i)).energy = rowSize v i + columnSize v i := by
  simp only [energy, Realization.frobenius, orbitTangent, hA, diagonalGenerator_commutes,
    Complex.add_re, KempfNess.frobenius_self_re]
  simp only [diagonalGenerator, single_mul_entry, Matrix.neg_apply, mul_single_entry,
    Complex.normSq_neg, apply_ite, Complex.normSq_zero, Complex.normSq_mul,
    Complex.normSq_I, one_mul, mul_one, Matrix.zero_apply]
  simp [rowSize, columnSize, Finset.sum_ite_irrel]

theorem pairGenerator_input_energy {n m p : ℕ} (v : Realization n m p)
    (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    (KempfNess.frobenius (pairGenerator i j z * v.B)
      (pairGenerator i j z * v.B)).re =
      Complex.normSq z * (rowSize v i + rowSize v j) := by
  rw [KempfNess.frobenius_self_re]
  simp only [pairGenerator, Matrix.sub_mul, Matrix.sub_apply, single_mul_entry]
  rw [Finset.sum_comm]
  simp only [two_support_normSq i j hij, Complex.normSq_mul, Complex.normSq_conj,
    Complex.star_def, Finset.sum_add_distrib, ← Finset.mul_sum, rowSize]
  ring

theorem pairGenerator_output_energy {n m p : ℕ} (v : Realization n m p)
    (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    (KempfNess.frobenius (v.C * pairGenerator i j z)
      (v.C * pairGenerator i j z)).re =
      Complex.normSq z * (columnSize v i + columnSize v j) := by
  rw [KempfNess.frobenius_self_re]
  simp only [pairGenerator, Matrix.mul_sub, Matrix.sub_apply, mul_single_entry,
    two_support_normSq j i hij.symm, Complex.normSq_mul, Complex.star_def,
    Complex.normSq_conj, Finset.sum_add_distrib, ← Finset.sum_mul, columnSize]
  ring

theorem single_commutator {n : ℕ} (l : Fin n → ℂ) (i j : Fin n) (z : ℂ) :
    Matrix.single i j z * Matrix.diagonal l - Matrix.diagonal l * Matrix.single i j z =
      Matrix.single i j (z * (l j - l i)) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.single, Matrix.of_apply]
  split_ifs <;> simp_all <;> ring

theorem two_singles_energy {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : ℂ) :
    (KempfNess.frobenius (Matrix.single i j a - Matrix.single j i b)
      (Matrix.single i j a - Matrix.single j i b)).re =
      Complex.normSq a + Complex.normSq b := by
  simp only [KempfNess.frobenius_sub_left, KempfNess.frobenius_sub_right]
  simp [KempfNess.frobenius, Matrix.single, ite_and, hij, hij.symm,
    Complex.mul_re, Complex.normSq_apply]

theorem pairGenerator_state_energy {n : ℕ} (l : Fin n → ℂ)
    (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    (KempfNess.frobenius
      (pairGenerator i j z * Matrix.diagonal l - Matrix.diagonal l * pairGenerator i j z)
      (pairGenerator i j z * Matrix.diagonal l - Matrix.diagonal l * pairGenerator i j z)).re =
      2 * Complex.normSq z * Complex.normSq (l i - l j) := by
  have he : pairGenerator i j z * Matrix.diagonal l - Matrix.diagonal l * pairGenerator i j z =
      Matrix.single i j (z * (l j - l i)) - Matrix.single j i (star z * (l i - l j)) := by
    rw [← single_commutator l i j z, ← single_commutator l j i (star z)]
    simp only [pairGenerator, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he, two_singles_energy i j hij]
  have hnorm : Complex.normSq (l j - l i) = Complex.normSq (l i - l j) := by
    rw [← neg_sub (l i) (l j), Complex.normSq_neg]
  simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hnorm]
  ring

theorem pairGenerator_energy {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    (v.orbitTangent (pairGenerator i j z)).energy =
      Complex.normSq z * (2 * Complex.normSq (l i - l j) +
        rowSize v i + rowSize v j + columnSize v i + columnSize v j) := by
  simp only [energy, Realization.frobenius, orbitTangent, hA,
    KempfNess.frobenius_neg_left, KempfNess.frobenius_neg_right, neg_neg, Complex.add_re]
  rw [pairGenerator_state_energy l i j hij z, pairGenerator_input_energy v i j hij z,
    pairGenerator_output_energy v i j hij z]
  ring

theorem balanced_diagonalGenerator_energy {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hv : v.MomentZero) (i : Fin n) :
    (v.orbitTangent (diagonalGenerator i)).energy = 2 * residueNorm v i := by
  rw [diagonalGenerator_energy v l hA i, balanced_row_column v l hA hv i,
    balanced_residueNorm v l hA hv i]
  ring

theorem balanced_pairGenerator_energy {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hv : v.MomentZero)
    (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    (v.orbitTangent (pairGenerator i j z)).energy =
      2 * ‖z‖ ^ 2 * (‖l i - l j‖ ^ 2 + residueNorm v i + residueNorm v j) := by
  rw [pairGenerator_energy v l hA i j hij z,
    balanced_row_column v l hA hv i, balanced_row_column v l hA hv j,
    balanced_residueNorm v l hA hv i, balanced_residueNorm v l hA hv j]
  simp only [Complex.normSq_eq_norm_sq]
  ring


theorem frameGram_one_unitary {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : frameGram g = 1) : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹ := by
  calc
    _ = (g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((g : Matrix (Fin n) (Fin n) ℂ) * ↑g⁻¹) := by simp
    _ = frameGram g * ↑g⁻¹ := by simp only [frameGram, Matrix.mul_assoc]
    _ = ↑g⁻¹ := by rw [hg, Matrix.one_mul]

theorem frameGram_one_inverse_unitary {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : frameGram g = 1) :
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(g⁻¹)⁻¹ := by
  rw [← frameGram_one_unitary g hg, Matrix.conjTranspose_conjTranspose, inv_inv]

theorem unitary_frame_tangent_energy {n m p : ℕ} (v : Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hg : frameGram g = 1)
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    (v.orbitTangent (conjugate g eta)).energy =
      ((gauge g⁻¹ v).orbitTangent eta).energy := by
  have h := orbitTangent_gauge (gauge g⁻¹ v) g eta
  rw [← gauge_mul, mul_inv_cancel, gauge_one] at h
  rw [h, energy_gauge_unitary _ g (frameGram_one_unitary g hg)]

theorem normal_diagonalGenerator_energy {n m p : ℕ} (v : Realization n m p)
    (hv : v.MomentZero) (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l)) (hg : frameGram g = 1) (i : Fin n) :
    (v.orbitTangent (conjugate g (diagonalGenerator i))).energy =
      2 * residueNorm (gauge g⁻¹ v) i := by
  rw [unitary_frame_tangent_energy v g hg]
  exact balanced_diagonalGenerator_energy (gauge g⁻¹ v) l
    (inverse_gauge_diagonal v l g hA)
    (momentZero_gauge_unitary v hv g⁻¹ (frameGram_one_inverse_unitary g hg)) i

theorem normal_pairGenerator_energy {n m p : ℕ} (v : Realization n m p)
    (hv : v.MomentZero) (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l)) (hg : frameGram g = 1)
    (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    (v.orbitTangent (conjugate g (pairGenerator i j z))).energy =
      2 * ‖z‖ ^ 2 * (‖l i - l j‖ ^ 2 + residueNorm (gauge g⁻¹ v) i +
        residueNorm (gauge g⁻¹ v) j) := by
  rw [unitary_frame_tangent_energy v g hg]
  exact balanced_pairGenerator_energy (gauge g⁻¹ v) l
    (inverse_gauge_diagonal v l g hA)
    (momentZero_gauge_unitary v hv g⁻¹ (frameGram_one_inverse_unitary g hg)) i j hij z

theorem siso_residueNorm {n : ℕ} (v : Realization n 1 1) (i : Fin n) :
    residueNorm v i = ‖v.C 0 i * v.B i 0‖ := by
  rw [residueNorm, KempfNess.frobenius_self_re_norm]
  simp only [modalResidue, Fin.sum_univ_one]
  exact Real.sqrt_sq (norm_nonneg _)

theorem siso_normal_diagonalGenerator_energy {n : ℕ} (v : Realization n 1 1)
    (hv : v.MomentZero) (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l)) (hg : frameGram g = 1) (i : Fin n) :
    (v.orbitTangent (conjugate g (diagonalGenerator i))).energy =
      2 * ‖(v.C * (g : Matrix (Fin n) (Fin n) ℂ)) 0 i *
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B) i 0‖ := by
  rw [normal_diagonalGenerator_energy v hv l g hA hg i, siso_residueNorm]
  rfl

theorem siso_normal_pairGenerator_energy {n : ℕ} (v : Realization n 1 1)
    (hv : v.MomentZero) (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l)) (hg : frameGram g = 1)
    (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    (v.orbitTangent (conjugate g (pairGenerator i j z))).energy =
      2 * ‖z‖ ^ 2 * (‖l i - l j‖ ^ 2 +
        ‖(v.C * (g : Matrix (Fin n) (Fin n) ℂ)) 0 i *
          ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B) i 0‖ +
        ‖(v.C * (g : Matrix (Fin n) (Fin n) ℂ)) 0 j *
          ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B) j 0‖) := by
  rw [normal_pairGenerator_energy v hv l g hA hg i j hij z,
    siso_residueNorm, siso_residueNorm]
  rfl

end KempfNess.SpectralElliptic
