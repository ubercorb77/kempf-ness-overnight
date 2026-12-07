import KempfNess.MasterGram
import KempfNess.RationalTransfer

/-!
The source residue-scaling profile, its actual gauge energy, and the algebraic dependence of the torus equation on the master matrix.
-/

namespace KempfNess.Master
open Matrix Realization Shear
open scoped ComplexOrder

theorem diagonal_conjTranspose_function {n : ℕ} (t : Fin n → ℂ) :
    (Matrix.diagonal t)ᴴ = Matrix.diagonal (fun i => star (t i)) := by
  rw [Matrix.diagonal_conjTranspose]
  rfl

noncomputable def rescalePorts {n m p : ℕ} (v : KempfNess.Realization n m p)
    (t : Fin n → ℂ) : KempfNess.Realization n m p :=
  ⟨v.A, Matrix.diagonal (fun i => (t i)⁻¹) * v.B, v.C * Matrix.diagonal t⟩

theorem rescalePorts_inputGram {n m p : ℕ} (v : KempfNess.Realization n m p)
    (t : Fin n → ℂ) :
    (rescalePorts v t).B * (rescalePorts v t).Bᴴ =
      Matrix.diagonal (fun i => (t i)⁻¹) * (v.B * v.Bᴴ) *
        Matrix.diagonal (fun i => (star (t i))⁻¹) := by
  simp only [rescalePorts, Matrix.conjTranspose_mul, diagonal_conjTranspose_function,
    Matrix.mul_assoc, star_inv₀]

theorem rescalePorts_outputGram {n m p : ℕ} (v : KempfNess.Realization n m p)
    (t : Fin n → ℂ) :
    (rescalePorts v t).Cᴴ * (rescalePorts v t).C =
      Matrix.diagonal (fun i => star (t i)) * (v.Cᴴ * v.C) * Matrix.diagonal t := by
  simp only [rescalePorts, Matrix.conjTranspose_mul, diagonal_conjTranspose_function,
    Matrix.mul_assoc]

theorem gramEnergy_trace_form {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) :
    gramEnergy v G =
      (Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A) +
        Matrix.trace (G * (v.B * v.Bᴴ)) + Matrix.trace (G⁻¹ * (v.Cᴴ * v.C))).re := by
  have ha : Matrix.trace (v.Aᴴ * G * v.A * G⁻¹) =
      Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hb : Matrix.trace (v.Bᴴ * G * v.B) = Matrix.trace (G * (v.B * v.Bᴴ)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hc : Matrix.trace (v.C * G⁻¹ * v.Cᴴ) = Matrix.trace (G⁻¹ * (v.Cᴴ * v.C)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [gramEnergy, ha, hb, hc]

noncomputable def profileEnergy {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) : ℝ :=
  gramEnergy (rescalePorts v t) G

theorem profileEnergy_formula {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) :
    profileEnergy v G t =
      (Matrix.trace (G⁻¹ * v.Aᴴ * G * v.A) +
        Matrix.trace (G * Matrix.diagonal (fun i => (t i)⁻¹) * (v.B * v.Bᴴ) *
          Matrix.diagonal (fun i => (star (t i))⁻¹)) +
        Matrix.trace (G⁻¹ * Matrix.diagonal (fun i => star (t i)) * (v.Cᴴ * v.C) *
          Matrix.diagonal t)).re := by
  rw [profileEnergy, gramEnergy_trace_form, rescalePorts_inputGram, rescalePorts_outputGram]
  simp only [rescalePorts, Matrix.mul_assoc]

theorem profileEnergy_gauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (t : Fin n → ℂ) :
    (gauge g (rescalePorts v t)).energy =
      profileEnergy v ((g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (g : Matrix (Fin n) (Fin n) ℂ)) t := gramEnergy_gauge _ _

theorem profileEnergy_attained {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.PosDef) (t : Fin n → ℂ) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ).PosDef ∧
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) = G ∧
      (gauge g (rescalePorts v t)).energy = profileEnergy v G t := by
  obtain ⟨g, hg, he⟩ := exists_gauge_with_gram G hG
  refine ⟨g, hg, he, ?_⟩
  rw [profileEnergy_gauge, he]

theorem rescalePorts_master {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) :
    master (rescalePorts v t) G = poleMaster v.A G +
      G * Matrix.diagonal (fun i => (t i)⁻¹) * (v.B * v.Bᴴ) *
        Matrix.diagonal (fun i => (star (t i))⁻¹) * G -
      Matrix.diagonal (fun i => star (t i)) * (v.Cᴴ * v.C) * Matrix.diagonal t := by
  simp only [master, rescalePorts, Matrix.conjTranspose_mul,
    diagonal_conjTranspose_function, Matrix.mul_assoc, star_inv₀]

theorem master_mul_inverse {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G.det) :
    master v G * G⁻¹ =
      (G * v.A * G⁻¹ * v.Aᴴ - v.Aᴴ * (G * v.A * G⁻¹)) +
        G * (v.B * v.Bᴴ) - (v.Cᴴ * v.C) * G⁻¹ := by
  simp only [master, poleMaster, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv G hG, Matrix.mul_one]

theorem master_implies_port_diagonal {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G.det)
    (hm : master v G = 0) (i : Fin n) :
    (G * (v.B * v.Bᴴ)) i i = ((v.Cᴴ * v.C) * G⁻¹) i i := by
  have he : (master v G * G⁻¹) i i = 0 := by rw [hm, Matrix.zero_mul]; rfl
  rw [master_mul_inverse v G hG, hA, Matrix.diagonal_conjTranspose] at he
  simp only [Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  exact sub_eq_zero.mp (by linear_combination he)

theorem rescalePorts_port_diagonal_iff {n m p : ℕ} (v : KempfNess.Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) :
    (∀ i, (G * ((rescalePorts v t).B * (rescalePorts v t).Bᴴ)) i i =
      (((rescalePorts v t).Cᴴ * (rescalePorts v t).C) * G⁻¹) i i) ↔
      torusBalance G (v.B * v.Bᴴ) (v.Cᴴ * v.C) t := by
  rw [rescalePorts_inputGram, rescalePorts_outputGram]
  unfold torusBalance
  apply forall_congr'
  intro i
  simp only [Matrix.mul_apply (M := G),
    Matrix.mul_apply (M := Matrix.diagonal (fun i => star (t i)) * (v.Cᴴ * v.C) * Matrix.diagonal t) (N := G⁻¹),
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hstar : star (t i) ≠ 0 := star_ne_zero.mpr (ht i)
  have hl : (∑ j, G i j * (t j)⁻¹ * (v.B * v.Bᴴ) j i) * (star (t i))⁻¹ =
      ∑ j, G i j * ((t j)⁻¹ * (v.B * v.Bᴴ) j i * (star (t i))⁻¹) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr : star (t i) * (∑ j, G⁻¹ j i * (v.Cᴴ * v.C) i j * t j) =
      ∑ j, (star (t i) * (v.Cᴴ * v.C) i j * t j) * G⁻¹ j i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← hl, ← hr]
  have hsum : (∑ j, G i j * (t j)⁻¹ * (v.B * v.Bᴴ) j i) =
      ∑ j, G i j * (v.B * v.Bᴴ) j i * (t j)⁻¹ := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  generalize (∑ j, G i j * (v.B * v.Bᴴ) j i * (t j)⁻¹) = sb
  generalize (∑ j, G⁻¹ j i * (v.Cᴴ * v.C) i j * t j) = sc
  constructor
  · intro he
    have h := congrArg (fun z : ℂ => z * star (t i)) he
    simp only [mul_assoc, inv_mul_cancel₀ hstar, mul_one] at h
    linear_combination -h
  · intro he
    rw [← he]
    calc
      _ = (star (t i) * sc) *
          (star (t i) * (star (t i))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hstar, mul_one]

theorem master_implies_torus {n m p : ℕ} (v : KempfNess.Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G.det)
    (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0)
    (hm : master (rescalePorts v t) G = 0) :
    torusBalance G (v.B * v.Bᴴ) (v.Cᴴ * v.C) t := by
  apply (rescalePorts_port_diagonal_iff v G t ht).mp
  exact master_implies_port_diagonal (rescalePorts v t) l hA G hG hm


end KempfNess.Master
