import KempfNess.ProfileStationarity
import KempfNess.ProjectionGauge
import KempfNess.GramNormal
import Mathlib.Tactic

/-!
Theorem 3.2: the exact three-term spectral quadratic form, actual orbit tangent and operator, reality and positivity. All finite state and port dimensions.
-/

namespace KempfNess.SpectralElliptic
open Matrix Realization GramNormal
open scoped ComplexOrder

noncomputable def modeCommutator {n : ℕ} (l : Fin n → ℂ)
    (eta : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => eta i j * (l j - l i)

theorem modeCommutator_eq {n : ℕ} (l : Fin n → ℂ)
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    modeCommutator l eta = eta * Matrix.diagonal l - Matrix.diagonal l * eta := by
  ext i j
  simp only [modeCommutator, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

noncomputable def quadraticForm {n m p : ℕ} (l : Fin n → ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) (C : Matrix (Fin p) (Fin n) ℂ)
    (G eta : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace (G⁻¹ * (modeCommutator l eta)ᴴ * G * modeCommutator l eta) +
    Matrix.trace (G * eta * B * Bᴴ * etaᴴ) +
    Matrix.trace (G⁻¹ * etaᴴ * Cᴴ * C * eta)

theorem gramEnergy_orbitTangent {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian)
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    ((Shear.gramEnergy (v.orbitTangent eta) G : ℝ) : ℂ) =
      quadraticForm l v.B v.C G eta := by
  rw [Master.gramEnergy_complex_value _ G hG]
  simp only [quadraticForm, orbitTangent, hA, modeCommutator_eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

theorem gauge_energy_formula {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (hA : v.A = Matrix.diagonal l)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    ((((gauge g v).orbitTangent (conjugate g eta)).energy : ℝ) : ℂ) =
      quadraticForm l v.B v.C (frameGram g) eta := by
  rw [orbitTangent_gauge, Shear.gramEnergy_gauge]
  exact gramEnergy_orbitTangent v l hA _ (gauge_gram_posDef g).isHermitian eta

theorem inverse_gauge_diagonal {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l)) :
    (gauge g⁻¹ v).A = Matrix.diagonal l := by
  change conjugate g⁻¹ v.A = _
  rw [hA, conjugate_inverse_cancel]

theorem spectral_energy_formula {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l))
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    (((v.orbitTangent (conjugate g eta)).energy : ℝ) : ℂ) =
      quadraticForm l ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B)
        (v.C * (g : Matrix (Fin n) (Fin n) ℂ)) (frameGram g) eta := by
  have h := gauge_energy_formula (gauge g⁻¹ v) l
    (inverse_gauge_diagonal v l g hA) g eta
  rw [← gauge_mul, mul_inv_cancel, gauge_one] at h
  simpa only [Realization.gauge, inv_inv] using h

theorem spectral_quadratic_im_zero {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l))
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    (quadraticForm l ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B)
      (v.C * (g : Matrix (Fin n) (Fin n) ℂ)) (frameGram g) eta).im = 0 := by
  rw [← spectral_energy_formula v l g hA eta, Complex.ofReal_im]

theorem spectral_quadratic_nonneg {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l))
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (quadraticForm l ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B)
      (v.C * (g : Matrix (Fin n) (Fin n) ℂ)) (frameGram g) eta).re := by
  rw [← spectral_energy_formula v l g hA eta, Complex.ofReal_re]
  exact energy_nonneg _

theorem spectral_operator_pairing {n m p : ℕ} (v : Realization n m p)
    (l : Fin n → ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l))
    (eta : Matrix (Fin n) (Fin n) ℂ) :
    (KempfNess.frobenius (conjugate g eta)
      (v.orbitOperator (conjugate g eta))).re =
      (quadraticForm l ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B)
        (v.C * (g : Matrix (Fin n) (Fin n) ℂ)) (frameGram g) eta).re := by
  rw [← spectral_energy_formula v l g hA eta, Complex.ofReal_re]
  exact congrArg Complex.re (gram_eq_adjoint_pairing v _ _).symm

theorem conjugate_ne_zero {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (eta : Matrix (Fin n) (Fin n) ℂ) (he : eta ≠ 0) : conjugate g eta ≠ 0 := by
  intro h
  have hh := congrArg (conjugate g⁻¹) h
  rw [conjugate_inverse_cancel] at hh
  exact he (by simpa [conjugate] using hh)

theorem spectral_quadratic_pos {n m p : ℕ} (v : Realization n m p)
    (hv : v.Controllable) (l : Fin n → ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hA : v.A = conjugate g (Matrix.diagonal l))
    (eta : Matrix (Fin n) (Fin n) ℂ) (he : eta ≠ 0) :
    0 < (quadraticForm l ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * v.B)
      (v.C * (g : Matrix (Fin n) (Fin n) ℂ)) (frameGram g) eta).re := by
  rw [← spectral_energy_formula v l g hA eta, Complex.ofReal_re]
  exact gram_self_re_pos v hv _ (conjugate_ne_zero g eta he)

end KempfNess.SpectralElliptic
