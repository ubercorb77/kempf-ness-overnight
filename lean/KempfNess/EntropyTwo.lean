import KempfNess.MetricTwoComplete
import KempfNess.SymmetricFrameComplete

/-! The literal two-state hyperbolic family and its actual skew-generator energy. -/

namespace KempfNess.EntropyTwo

open Matrix Realization MetricTwo

noncomputable def algebraicFamily (c s : ℝ) (l psi : Fin 2 → ℂ) :
    KempfNess.Realization 2 1 1 :=
  ⟨!![(c : ℂ), Complex.I * (s : ℂ); -Complex.I * (s : ℂ), (c : ℂ)] *
      Matrix.diagonal l *
      !![(c : ℂ), -Complex.I * (s : ℂ); Complex.I * (s : ℂ), (c : ℂ)],
    !![(c : ℂ), Complex.I * (s : ℂ); -Complex.I * (s : ℂ), (c : ℂ)] *
      Matrix.of (fun i (_ : Fin 1) => psi i),
    Matrix.of (fun (_ : Fin 1) i => psi i) *
      !![(c : ℂ), -Complex.I * (s : ℂ); Complex.I * (s : ℂ), (c : ℂ)]⟩

theorem elementaryFamily_eq_algebraic (a : ℝ) (l psi : Fin 2 → ℂ) :
    elementaryFamily a l psi = algebraicFamily (Real.cosh (a/2)) (Real.sinh (a/2)) l psi := by
  simp [elementaryFamily, algebraicFamily, hyperbolicMatrix, Real.cosh_neg, Real.sinh_neg]

theorem algebraic_generator_tangent (c s : ℝ) (l psi : Fin 2 → ℂ) :
    (algebraicFamily c s l psi).orbitTangent generator =
      ⟨!![2 * Complex.I * (c:ℂ) * (s:ℂ) * (l 1-l 0),
          (((c^2+s^2:ℝ):ℂ)) * (l 1-l 0);
        (((c^2+s^2:ℝ):ℂ)) * (l 1-l 0),
          -(2 * Complex.I * (c:ℂ) * (s:ℂ) * (l 1-l 0))],
       (fun i _ => ![(c:ℂ)*psi 1-Complex.I*(s:ℂ)*psi 0,
          -(c:ℂ)*psi 0-Complex.I*(s:ℂ)*psi 1] i),
       (fun _ i => ![(c:ℂ)*psi 1-Complex.I*(s:ℂ)*psi 0,
          -(c:ℂ)*psi 0-Complex.I*(s:ℂ)*psi 1] i)⟩ := by
  simp only [algebraicFamily, orbitTangent, KempfNess.Realization.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [algebraicFamily, orbitTangent, generator, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail,
      Fin.sum_univ_two, Matrix.diagonal_apply, Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem algebraic_generator_energy (c s : ℝ) (l psi : Fin 2 → ℂ) :
    ((algebraicFamily c s l psi).orbitTangent generator).energy =
      2 * (‖l 1 - l 0‖^2 * ((c^2+s^2)^2 + (2*c*s)^2) +
        (‖psi 0‖^2+‖psi 1‖^2) * (c^2+s^2) -
        (2 * (star (psi 0) * psi 1).im) * (2*c*s)) := by
  rw [algebraic_generator_tangent, energy_eq_sum_norm_sq]
  simp only [← Complex.normSq_eq_norm_sq]
  norm_num [Fin.sum_univ_two, Fin.sum_univ_one,
    Complex.normSq_apply, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.star_def]
  ring

noncomputable def signedShear (psi : Fin 2 → ℂ) : ℝ :=
  2 * (star (psi 0) * psi 1).im

noncomputable def omega (a : ℝ) (l psi : Fin 2 → ℂ) : ℝ :=
  ‖l 1-l 0‖^2 * Real.cosh (2*a) +
    (‖psi 0‖^2+‖psi 1‖^2) * Real.cosh a - signedShear psi * Real.sinh a

theorem elementary_generator_energy (a : ℝ) (l psi : Fin 2 → ℂ) :
    ((elementaryFamily a l psi).orbitTangent generator).energy = 2 * omega a l psi := by
  rw [elementaryFamily_eq_algebraic, algebraic_generator_energy]
  have hc : Real.cosh (a/2)^2 + Real.sinh (a/2)^2 = Real.cosh a := by
    rw [← Real.cosh_two_mul]
    congr 1
    ring
  have hs : 2 * Real.cosh (a/2) * Real.sinh (a/2) = Real.sinh a := by
    rw [show 2 * Real.cosh (a/2) * Real.sinh (a/2) =
      2 * Real.sinh (a/2) * Real.cosh (a/2) by ring]
    rw [← Real.sinh_two_mul]
    congr 1
    ring
  rw [hc, hs, ← Real.cosh_two_mul]
  rfl

theorem omega_positive (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : Kᵀ = -K)
    (l psi : Fin 2 → ℂ) (hl : Function.Injective l) (hp : ∀ i, psi i ≠ 0) :
    0 < omega (K 0 1) l psi := by
  have h := elementary_denominator_positive K hK l psi hl hp
  rw [elementary_generator_energy] at h
  linarith

end KempfNess.EntropyTwo
