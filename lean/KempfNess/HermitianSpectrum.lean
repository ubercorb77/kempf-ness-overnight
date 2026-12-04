import KempfNess.SymmetricExistence
import KempfNess.SymmetricParts
import Mathlib.FieldTheory.Separable

/-!
# The simple-spectrum hypothesis in the CM converse

The Hermitian part is `(A + Aᴴ) / 2`. Simplicity means separability of its
characteristic polynomial. Unitary conjugation preserves this condition,
and on a real diagonal matrix it is exactly distinctness of the entries.
-/

namespace KempfNess

open Matrix
open scoped Polynomial

theorem charpoly_conjugate_of_mul_eq_one {R : Type*} [CommRing R] {n : ℕ}
    (P Q A : Matrix (Fin n) (Fin n) R) (hPQ : P * Q = 1) :
    (P * A * Q).charpoly = A.charpoly := by
  let f : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) R[X] :=
    (Polynomial.C : R →+* R[X]).mapMatrix
  have hpq : f P * f Q = 1 := by rw [← map_mul, hPQ, map_one]
  have hc : (P * A * Q).charmatrix = f P * A.charmatrix * f Q := by
    change Matrix.scalar (Fin n) Polynomial.X - f (P * A * Q) =
      f P * (Matrix.scalar (Fin n) Polynomial.X - f A) * f Q
    rw [map_mul, map_mul, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc
      Matrix.scalar (Fin n) Polynomial.X =
          Matrix.scalar (Fin n) Polynomial.X * (f P * f Q) := by
        rw [hpq, Matrix.mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc,
          (Matrix.scalar_commute Polynomial.X (fun _ => Commute.all _ _) (f P)).eq]
  rw [Matrix.charpoly, hc, Matrix.det_mul, Matrix.det_mul]
  calc
    (f P).det * A.charmatrix.det * (f Q).det =
        ((f P).det * (f Q).det) * A.charmatrix.det := by ring
    _ = A.charpoly := by rw [← Matrix.det_mul, hpq, Matrix.det_one, one_mul]; rfl

noncomputable def hermitianPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (A + Aᴴ)

theorem hermitianPart_hermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianPart A).IsHermitian := by
  change (hermitianPart A)ᴴ = hermitianPart A
  simp [hermitianPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

theorem hermitianPart_unitary_conjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    hermitianPart (Realization.conjugate g A) = Realization.conjugate g (hermitianPart A) := by
  have hui : (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g := by
    rw [← hu, Matrix.conjTranspose_conjTranspose]
  simp only [hermitianPart, Realization.conjugate, Matrix.conjTranspose_mul, hu, hui,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    Matrix.mul_assoc]

theorem hermitianPart_symmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : Aᵀ = A) : hermitianPart A = complexify (A.map Complex.re) := by
  have hs : ∀ i j, A j i = A i j := fun i j =>
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hA
  ext i j : 2
  apply Complex.ext <;>
    simp [hermitianPart, Matrix.conjTranspose_apply, hs i, complexify]
  ring

theorem diagonal_simple_spectrum_iff {n : ℕ} (x : Fin n → ℝ) :
    (complexify (Matrix.diagonal x)).charpoly.Separable ↔ Function.Injective x := by
  rw [complexify_diagonal, Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
  constructor
  · intro h i j hij
    exact h (congrArg Complex.ofReal hij)
  · intro h i j hij
    exact h (Complex.ofReal_injective hij)

theorem hermitianPart_simple_iff_injective_eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianPart A).charpoly.Separable ↔
      Function.Injective (hermitianPart_hermitian A).eigenvalues := by
  let hH := hermitianPart_hermitian A
  have hp : hH.eigenvectorUnitary.val * hH.eigenvectorUnitary.valᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hc : (hermitianPart A).charpoly =
      (complexify (Matrix.diagonal hH.eigenvalues)).charpoly := by
    calc
      (hermitianPart A).charpoly =
          (hH.eigenvectorUnitary.val * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) *
            hH.eigenvectorUnitary.valᴴ).charpoly := congrArg Matrix.charpoly hH.spectral_theorem
      _ = (Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues)).charpoly :=
        charpoly_conjugate_of_mul_eq_one _ _ _ hp
      _ = _ := by rw [complexify_diagonal]; rfl
  rw [hc, diagonal_simple_spectrum_iff]

namespace Realization

def SimpleHermitianSpectrum {n m p : ℕ} (v : KempfNess.Realization n m p) : Prop :=
  (hermitianPart v.A).charpoly.Separable

theorem simpleHermitianSpectrum_iff_injective_eigenvalues {n m p : ℕ}
    (v : KempfNess.Realization n m p) : v.SimpleHermitianSpectrum ↔
      Function.Injective (hermitianPart_hermitian v.A).eigenvalues :=
  hermitianPart_simple_iff_injective_eigenvalues v.A

theorem simpleHermitianSpectrum_gauge_iff {n m p : ℕ}
    (v : KempfNess.Realization n m p) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹) :
    (gauge g v).SimpleHermitianSpectrum ↔ v.SimpleHermitianSpectrum := by
  change (hermitianPart (conjugate g v.A)).charpoly.Separable ↔
    (hermitianPart v.A).charpoly.Separable
  rw [hermitianPart_unitary_conjugate v.A g hu]
  unfold conjugate
  rw [charpoly_conjugate_of_mul_eq_one _ _ _ (Units.mul_inv g)]

end Realization
end KempfNess
