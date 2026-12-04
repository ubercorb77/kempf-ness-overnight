import KempfNess.MomentCharts
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of the moment codomain and regular balanced charts

Hermitian matrices have real dimension `n²`. Surjectivity of the actual
moment derivative then gives real dimension `n² + 2 n (m + p)` for the local
balanced-locus model. These statements include zero dimensions.
-/

namespace KempfNess

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev SkewHermitianMatrix (n : ℕ) :=
  ↥(skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))

noncomputable def hermitianSkewEquiv (n : ℕ) :
    HermitianMatrix n ≃ₗ[ℝ] SkewHermitianMatrix n where
  toFun H := ⟨Complex.I • (H : Matrix (Fin n) (Fin n) ℂ), by
    change (Complex.I • (H : Matrix (Fin n) (Fin n) ℂ))ᴴ =
      -(Complex.I • (H : Matrix (Fin n) (Fin n) ℂ))
    have hH : (H : Matrix (Fin n) (Fin n) ℂ)ᴴ = H := H.property
    rw [Matrix.conjTranspose_smul, hH]
    simp⟩
  invFun K := ⟨(-Complex.I) • (K : Matrix (Fin n) (Fin n) ℂ), by
    change ((-Complex.I) • (K : Matrix (Fin n) (Fin n) ℂ))ᴴ =
      (-Complex.I) • (K : Matrix (Fin n) (Fin n) ℂ)
    have hK : (K : Matrix (Fin n) (Fin n) ℂ)ᴴ = -K := K.property
    rw [Matrix.conjTranspose_smul, hK]
    simp⟩
  left_inv H := by
    apply Subtype.ext
    change (-Complex.I) • (Complex.I • (H : Matrix (Fin n) (Fin n) ℂ)) = H
    simp [smul_smul]
  right_inv K := by
    apply Subtype.ext
    change Complex.I • ((-Complex.I) • (K : Matrix (Fin n) (Fin n) ℂ)) = K
    simp [smul_smul]
  map_add' H K := by
    apply Subtype.ext
    exact smul_add Complex.I (H : Matrix (Fin n) (Fin n) ℂ) K
  map_smul' r H := by
    apply Subtype.ext
    exact smul_comm Complex.I r (H : Matrix (Fin n) (Fin n) ℂ)

theorem complexMatrix_finrank_real (n m : ℕ) :
    Module.finrank ℝ (Matrix (Fin n) (Fin m) ℂ) = 2 * n * m := by
  simp only [Matrix, Module.finrank_pi_fintype, Complex.finrank_real_complex,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem hermitianMatrix_finrank (n : ℕ) : Module.finrank ℝ (HermitianMatrix n) = n * n := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] HermitianMatrix n × SkewHermitianMatrix n :=
    StarModule.decomposeProdAdjoint ℝ _
  have hd := e.finrank_eq
  rw [Module.finrank_prod, complexMatrix_finrank_real, ← (hermitianSkewEquiv n).finrank_eq] at hd
  nlinarith

theorem skewHermitianMatrix_finrank (n : ℕ) :
    Module.finrank ℝ (SkewHermitianMatrix n) = n * n := by
  rw [← (hermitianSkewEquiv n).finrank_eq, hermitianMatrix_finrank]

namespace Realization

theorem ambient_finrank_real (n m p : ℕ) :
    Module.finrank ℝ (Ambient n m p) = 2 * (n * n + n * m + p * n) := by
  simp only [Ambient, Module.finrank_prod, complexMatrix_finrank_real]
  ring

theorem momentDerivative_kernel_finrank {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Controllable) :
    Module.finrank ℝ (LinearMap.ker v.momentDerivative) = n * n + 2 * n * (m + p) := by
  have hd := LinearMap.finrank_range_add_finrank_ker
    (v.momentDerivative : Ambient n m p →ₗ[ℝ] HermitianMatrix n)
  have hr : LinearMap.range (v.momentDerivative : Ambient n m p →ₗ[ℝ] HermitianMatrix n) = ⊤ :=
    LinearMap.range_eq_top.mpr (momentDerivative_surjective v hv)
  rw [hr, finrank_top,
    hermitianMatrix_finrank, ambient_finrank_real] at hd
  change n * n + Module.finrank ℝ (LinearMap.ker v.momentDerivative) =
    2 * (n * n + n * m + p * n) at hd
  nlinarith

end Realization
end KempfNess
