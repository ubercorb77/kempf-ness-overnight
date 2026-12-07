import KempfNess.Equipartition
import KempfNess.SpectralResidues

/-!
Explicit source residue multipliers, both port stationarity equations and the aggregate contraction. Minimality supplies nonzero modal ports.
-/

namespace KempfNess.Equipartition.Multiplier
open Matrix Realization GramNormal
open scoped ComplexOrder

noncomputable def mass {m : ℕ} (b : Fin m → ℂ) : ℂ := ∑ j, star (b j) * b j

noncomputable def pairing {p : ℕ} (c u : Fin p → ℂ) : ℂ := ∑ a, star (c a) * u a

theorem mass_eq_normSq {m : ℕ} (b : Fin m → ℂ) :
    mass b = ((∑ j, Complex.normSq (b j) : ℝ) : ℂ) := by
  simp only [mass, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rfl

theorem mass_ne_zero {m : ℕ} (b : Fin m → ℂ) (hb : ∃ j, b j ≠ 0) : mass b ≠ 0 := by
  rw [mass_eq_normSq]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro j _
    exact Complex.normSq_nonneg _
  · obtain ⟨j,hj⟩ := hb
    exact ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩

noncomputable def lift {m p : ℕ} (b : Fin m → ℂ) (c u : Fin p → ℂ)
    (w : Fin m → ℂ) : Matrix (Fin p) (Fin m) ℂ := fun a j =>
  u a * b j / mass b + c a * w j / mass c -
    c a * pairing c u * b j / (mass c * mass b)

theorem lift_input {m p : ℕ} (b : Fin m → ℂ) (c u : Fin p → ℂ)
    (w : Fin m → ℂ) (hb : mass b ≠ 0) (hc : mass c ≠ 0)
    (hcompat : (∑ j, w j * star (b j)) = pairing c u) (a : Fin p) :
    (∑ j, lift b c u w a j * star (b j)) = u a := by
  have he (j : Fin m) : lift b c u w a j * star (b j) =
      (u a / mass b) * (star (b j) * b j) +
        (c a / mass c) * (w j * star (b j)) -
        (c a * pairing c u / (mass c * mass b)) * (star (b j) * b j) := by
    unfold lift
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hcompat]
  change (u a / mass b) * mass b + (c a / mass c) * pairing c u -
    (c a * pairing c u / (mass c * mass b)) * mass b = u a
  field_simp
  ring

theorem lift_output {m p : ℕ} (b : Fin m → ℂ) (c u : Fin p → ℂ)
    (w : Fin m → ℂ) (hb : mass b ≠ 0) (hc : mass c ≠ 0) (j : Fin m) :
    (∑ a, star (c a) * lift b c u w a j) = w j := by
  have he (a : Fin p) : star (c a) * lift b c u w a j =
      (star (c a) * u a) * (b j / mass b) +
        (star (c a) * c a) * (w j / mass c) -
        (star (c a) * c a) * (pairing c u * b j / (mass c * mass b)) := by
    unfold lift
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ]
  change pairing c u * (b j / mass b) + mass c * (w j / mass c) -
    mass c * (pairing c u * b j / (mass c * mass b)) = w j
  field_simp
  ring

theorem residue_contraction {m p : ℕ} (b : Fin m → ℂ) (c u : Fin p → ℂ)
    (Theta : Matrix (Fin p) (Fin m) ℂ)
    (h : ∀ a, (∑ j, Theta a j * star (b j)) = u a) :
    Matrix.trace (Theta * (Matrix.vecMulVec c b)ᴴ) = pairing c u := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec, Matrix.of_apply, StarMul.star_mul, pairing]
  apply Finset.sum_congr rfl
  intro a _
  rw [← h a, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def inputCovector {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Fin m → ℂ :=
  fun j => (G * v.B) i j

noncomputable def outputCovector {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Fin p → ℂ :=
  fun a => (v.C * G⁻¹) a i

theorem inputCovector_contract {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (∑ j, inputCovector v G i j * star (v.B i j)) = inputContraction v G i := by
  simp only [inputCovector, inputContraction, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem outputCovector_contract {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    pairing (fun a => v.C a i) (outputCovector v G i) = correctedOutputContraction v G i := by
  simp only [pairing, outputCovector, correctedOutputContraction, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def sourceMultiplier {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Matrix (Fin p) (Fin m) ℂ :=
  lift (fun j => v.B i j) (fun a => v.C a i) (outputCovector v G i) (inputCovector v G i)

theorem sourceMultiplier_stationarity {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero) (i : Fin n) :
    (∀ a, (∑ j, sourceMultiplier v (frameGram g) i a j * star (v.B i j)) =
      outputCovector v (frameGram g) i a) ∧
    (∀ j, (∑ a, star (v.C a i) * sourceMultiplier v (frameGram g) i a j) =
      inputCovector v (frameGram g) i j) := by
  have hC := diagonal_observable_nonzero_columns v hv.2 l hA i
  have hAt : v.transpose.A = Matrix.diagonal l := by
    change v.Aᵀ = Matrix.diagonal l
    rw [hA, Matrix.diagonal_transpose]
  have hB := diagonal_observable_nonzero_columns v.transpose
    ((controllable_iff_transpose_observable v).mp hv.1) l hAt i
  have hmb := mass_ne_zero (fun j => v.B i j) hB
  have hmc := mass_ne_zero (fun a => v.C a i) hC
  constructor
  · intro a
    apply lift_input _ _ _ _ hmb hmc
    rw [inputCovector_contract, outputCovector_contract]
    exact (corrected_mode_gauge v l hA g hmu i).symm
  · intro j
    exact lift_output _ _ _ _ hmb hmc j

theorem sourceMultiplier_mode {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero) (i : Fin n) :
    Matrix.trace (sourceMultiplier v (frameGram g) i * (Conformal.modalResidue v i)ᴴ) =
      correctedOutputContraction v (frameGram g) i := by
  rw [← outputCovector_contract]
  exact residue_contraction _ _ _ _ (sourceMultiplier_stationarity v hv l hA g hmu i).1

theorem sourceMultiplier_aggregate {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hmu : (gauge g v).MomentZero) :
    Matrix.trace (frameGram g * (v.B * v.Bᴴ)) =
      Matrix.trace ((frameGram g)⁻¹ * (v.Cᴴ * v.C)) ∧
    Matrix.trace ((frameGram g)⁻¹ * (v.Cᴴ * v.C)) =
      ∑ i, Matrix.trace (sourceMultiplier v (frameGram g) i * (Conformal.modalResidue v i)ᴴ) := by
  refine ⟨corrected_aggregate v l hA g hmu, ?_⟩
  simp only [sourceMultiplier_mode v hv l hA g hmu, sum_correctedOutputContraction]

end KempfNess.Equipartition.Multiplier
