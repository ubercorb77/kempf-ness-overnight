import KempfNess.ConformalBalance
import KempfNess.ShearGram

/-!
Exact master-equation algebra in the reference notes, section 3.4-3.5.
The pole contribution vanishes for diagonal Gamma; the port obstruction
remains. The two-state pole matrix and the valid diagonal torus reduction
are proved directly from the displayed equations.
-/

namespace KempfNess.Master

open Matrix Realization OrderTwo Shear Conformal
open scoped ComplexOrder

noncomputable def poleMaster {n : ℕ} (A G : Matrix (Fin n) (Fin n) ℂ) :=
  G * A * G⁻¹ * Aᴴ * G - Aᴴ * G * A

noncomputable def master {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) :=
  poleMaster v.A G + G * v.B * v.Bᴴ * G - v.Cᴴ * v.C

theorem poleMaster_one {n : ℕ} (l : Fin n → ℂ) :
    poleMaster (Matrix.diagonal l) 1 = 0 := by
  simp only [poleMaster, inv_one, Matrix.one_mul, Matrix.mul_one, diagonal_normal, sub_self]

theorem master_one_diagonal {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) :
    master v 1 = v.B * v.Bᴴ - v.Cᴴ * v.C := by
  simp [master, hA, poleMaster_one]

theorem poleMaster_shear (l₁ l₂ g : ℂ) (hg : Complex.normSq g ≠ 1) :
    poleMaster (Matrix.diagonal ![l₁, l₂]) (shearGram g) =
      ((poleGap l₁ l₂ / (1 - Complex.normSq g) : ℝ) : ℂ) •
        !![(Complex.normSq g : ℂ), g; star g, (Complex.normSq g : ℂ)] := by
  have hd : (1 : ℂ) - (Complex.normSq g : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hg)
  unfold poleMaster
  rw [shearGram_inv g hg, diagonal_two]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Shear.poleGap_complex]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearGram, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [hd] <;>
    simp only [← Shear.conj_product, Complex.star_def] <;> ring

theorem diagonal_inverse {n : ℕ} (r : Fin n → ℂ) (hr : ∀ i, r i ≠ 0) :
    (Matrix.diagonal r)⁻¹ = Matrix.diagonal (fun i => (r i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal, hr i]
  · simp [Matrix.diagonal, hij]

theorem poleMaster_diagonal {n : ℕ} (l r : Fin n → ℂ) (hr : ∀ i, r i ≠ 0) :
    poleMaster (Matrix.diagonal l) (Matrix.diagonal r) = 0 := by
  simp only [poleMaster, diagonal_inverse r hr, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal]
    field_simp [hr i]
    ring
  · simp [Matrix.diagonal, hij]

theorem master_diagonal {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l r : Fin n → ℂ) (hA : v.A = Matrix.diagonal l) (hr : ∀ i, r i ≠ 0) :
    master v (Matrix.diagonal r) =
      Matrix.diagonal r * v.B * v.Bᴴ * Matrix.diagonal r - v.Cᴴ * v.C := by
  simp only [master, hA, poleMaster_diagonal l r hr, zero_add]

noncomputable def torusBalance {n : ℕ}
    (G Pb Pc : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) : Prop :=
  ∀ i, star (t i) ^ 2 * (∑ j, G⁻¹ j i * Pc i j * t j) =
    ∑ j, G i j * Pb j i * (t j)⁻¹

theorem scalar_torus_balance (r s : ℝ) (t : ℂ) (hr : 0 < r) (hs : 0 < s) (ht : t ≠ 0) :
    star t ^ 2 * ((r : ℂ)⁻¹ * (s : ℂ) * t) = (r : ℂ) * (s : ℂ) * t⁻¹ ↔
      Complex.normSq t = r := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs
  have hc : (r : ℂ) * t / (s : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero hr0 ht) hs0
  have he : (star t ^ 2 * ((r : ℂ)⁻¹ * (s : ℂ) * t) -
      (r : ℂ) * (s : ℂ) * t⁻¹) * ((r : ℂ) * t / (s : ℂ)) =
      (Complex.normSq t : ℂ) ^ 2 - (r : ℂ) ^ 2 := by
    rw [Complex.normSq_eq_conj_mul_self]
    field_simp [hr0, hs0, ht]
    ring
  constructor
  · intro h
    have hz : (Complex.normSq t : ℂ) ^ 2 - (r : ℂ) ^ 2 = 0 := by
      rw [← he, h, sub_self, zero_mul]
    have hzR : Complex.normSq t ^ 2 = r ^ 2 := by exact_mod_cast sub_eq_zero.mp hz
    nlinarith [Complex.normSq_nonneg t]
  · intro h
    have hz : (star t ^ 2 * ((r : ℂ)⁻¹ * (s : ℂ) * t) -
        (r : ℂ) * (s : ℂ) * t⁻¹) * ((r : ℂ) * t / (s : ℂ)) = 0 := by
      rw [he, h, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc)

theorem diagonal_torus_balance_iff {n : ℕ} (r s : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (Pb Pc : Matrix (Fin n) (Fin n) ℂ)
    (hPb : ∀ i, Pb i i = (s i : ℂ)) (hPc : ∀ i, Pc i i = (s i : ℂ))
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    torusBalance (Matrix.diagonal (fun i => (r i : ℂ))) Pb Pc t ↔
      ∀ i, ‖t i‖ ^ 2 = r i := by
  have hr0 : ∀ i, (r i : ℂ) ≠ 0 := fun i => by exact_mod_cast ne_of_gt (hr i)
  unfold torusBalance
  rw [diagonal_inverse _ hr0]
  apply forall_congr'
  intro i
  have hL : (∑ j, (Matrix.diagonal (fun j => (r j : ℂ)⁻¹)) j i * Pc i j * t j) =
      (r i : ℂ)⁻¹ * (s i : ℂ) * t i := by
    rw [Finset.sum_eq_single i]
    · simp [hPc]
    · intro j _ hji
      simp [Matrix.diagonal, hji]
    · simp
  have hR : (∑ j, (Matrix.diagonal (fun j => (r j : ℂ))) i j * Pb j i * (t j)⁻¹) =
      (r i : ℂ) * (s i : ℂ) * (t i)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · simp [hPb]
    · intro j _ hji
      simp [Matrix.diagonal, Ne.symm hji]
    · simp
  rw [hL, hR, scalar_torus_balance _ _ _ (hr i) (hs i) (ht i), Complex.normSq_eq_norm_sq]

theorem identity_torus_balance_iff {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (Pb Pc : Matrix (Fin n) (Fin n) ℂ)
    (hPb : ∀ i, Pb i i = (s i : ℂ)) (hPc : ∀ i, Pc i i = (s i : ℂ))
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    torusBalance 1 Pb Pc t ↔ ∀ i, ‖t i‖ = 1 := by
  have he := diagonal_torus_balance_iff (fun _ : Fin n => (1 : ℝ)) s
    (fun _ => by norm_num) hs Pb Pc hPb hPc t ht
  simp only [Complex.ofReal_one, Matrix.diagonal_one] at he
  rw [he]
  apply forall_congr'
  intro i
  constructor
  · intro h
    nlinarith [norm_nonneg (t i)]
  · intro h
    rw [h]
    norm_num

theorem normalized_diagonal_torus_balance_iff {n m p : ℕ}
    (r s : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (b : Matrix (Fin n) (Fin m) ℂ) (c : Matrix (Fin p) (Fin n) ℂ)
    (hb : ∀ i, ∑ j, Complex.normSq (b i j) = 1)
    (hc : ∀ i, ∑ a, Complex.normSq (c a i) = 1)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    let B := Matrix.diagonal (fun i => (Real.sqrt (s i) : ℂ)) * b
    let C := c * Matrix.diagonal (fun i => (Real.sqrt (s i) : ℂ))
    torusBalance (Matrix.diagonal (fun i => (r i : ℂ))) (B * Bᴴ) (Cᴴ * C) t ↔
      ∀ i, ‖t i‖ ^ 2 = r i := by
  dsimp only
  exact diagonal_torus_balance_iff r s hr hs _ _
    (normalized_inputGram_diagonal s (fun i => (hs i).le) b hb)
    (normalized_outputGram_diagonal s (fun i => (hs i).le) c hc) t ht

end KempfNess.Master
