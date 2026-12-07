import KempfNess.PolynomialInvariantFamily

/-! A checked evaluation certificate proves independence of the fifteen moment polynomials. -/

namespace KempfNess.PolynomialInvariants

open Matrix Realization

def sampleParameters : Matrix (Fin 15) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
    0, 0, 0, 1;
    0, 0, 0, 2;
    0, 1, 0, 0;
    0, 1, 0, 1;
    0, 1, 0, -1;
    0, 1, 0, 2;
    0, 1, 1, 0;
    0, 1, 1, 1;
    0, 1, 1, -1;
    0, 1, -1, 0;
    0, 2, 0, 0;
    0, 2, 0, 1;
    0, 2, 1, 0;
    1, 0, 0, 1]

def sample (i : Fin 15) : Realization 2 1 1 :=
  witness (sampleParameters i 0) (sampleParameters i 1)
    (sampleParameters i 2) (sampleParameters i 3)

def evaluationMatrix : Matrix (Fin 15) (Fin 15) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    1, 0, -4, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0;
    1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, -1, 0, -1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1;
    1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 0, -1, 0, 0, 1;
    1, -1, -4, 0, -2, 1, 4, 0, 2, 16, 0, 8, 0, 0, 4;
    1, -1, -1, -1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0;
    1, -1, -2, -1, -1, 1, 2, 1, 1, 4, 2, 2, 1, 1, 1;
    1, -1, -2, -1, 1, 1, 2, 1, -1, 4, 2, -2, 1, -1, 1;
    1, -1, -1, 1, 0, 1, 1, -1, 0, 1, -1, 0, 1, 0, 0;
    1, -4, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -4, -1, 0, -2, 16, 4, 0, 8, 1, 0, 2, 0, 0, 4;
    1, -4, -1, -2, 0, 16, 4, 8, 0, 1, 2, 0, 4, 0, 0;
    1, 1, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0]

noncomputable def inverseCertificate : Matrix (Fin 15) (Fin 15) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (5 / 4), 0, 0, (-4 / 3), 0, 0, 0, 0, 0, 0, 0, (1 / 12), 0, 0, 0;
    (5 / 4), (-4 / 3), (1 / 12), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, (7 / 6), (-1 / 6), (5 / 3), (-1 / 2), (-1 / 2), 0, -2, (1 / 2), (1 / 2), (1 / 3), (-1 / 6), 0, (1 / 6), 0;
    -1, (7 / 6), (-1 / 6), (7 / 6), (-3 / 2), (1 / 6), (1 / 6), 0, 0, 0, 0, (-1 / 6), (1 / 6), 0, 0;
    (1 / 4), 0, 0, (-1 / 3), 0, 0, 0, 0, 0, 0, 0, (1 / 12), 0, 0, 0;
    (3 / 2), 1, 0, (-5 / 3), 0, 0, 0, 0, 0, 0, 0, (1 / 6), 0, 0, -1;
    (-1 / 2), (1 / 2), 0, (2 / 3), 0, 0, 0, (-1 / 2), 0, 0, (-1 / 6), (-1 / 6), 0, (1 / 6), 0;
    (-1 / 2), (1 / 2), 0, (2 / 3), (-1 / 2), (-1 / 6), 0, 0, 0, 0, 0, (-1 / 6), (1 / 6), 0, 0;
    (1 / 4), (-1 / 3), (1 / 12), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1 / 2), (2 / 3), (-1 / 6), 1, (-1 / 2), (-1 / 2), 0, -1, (1 / 2), (1 / 2), 0, 0, 0, 0, 0;
    (-1 / 2), (2 / 3), (-1 / 6), (1 / 2), (-1 / 2), (-1 / 6), (1 / 6), 0, 0, 0, 0, 0, 0, 0, 0;
    (-1 / 2), -2, 0, (2 / 3), 0, 0, 0, (1 / 2), 0, 0, (1 / 2), (-1 / 6), 0, 0, 1;
    (1 / 2), (-2 / 3), (1 / 6), (-1 / 2), 0, (2 / 3), (-1 / 6), 0, (1 / 2), (-1 / 2), 0, 0, 0, 0, 0;
    (-1 / 2), -2, 0, (2 / 3), (1 / 2), (1 / 2), 0, 0, 0, 0, 0, (-1 / 6), 0, 0, 1]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem evaluation_eq_family (i j : Fin 15) :
    evaluationMatrix i j = family j (sample i) := by
  simp only [family, sample, witness_moments]
  fin_cases i <;> fin_cases j <;>
    norm_num [evaluationMatrix, sampleParameters, features,
      Matrix.cons_val_two, Matrix.cons_val_three]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem inverseCertificate_mul : inverseCertificate * evaluationMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ,
      inverseCertificate, evaluationMatrix, Matrix.one_apply]

theorem family_linearIndependent : LinearIndependent ℝ family := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have he : evaluationMatrix *ᵥ g = 0 := by
    ext i
    have hi := congrFun hg (sample i)
    simpa [Matrix.mulVec, dotProduct, evaluation_eq_family,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  have hz : g = 0 := by
    calc
      g = (1 : Matrix (Fin 15) (Fin 15) ℝ) *ᵥ g := (Matrix.one_mulVec g).symm
      _ = (inverseCertificate * evaluationMatrix) *ᵥ g := by rw [inverseCertificate_mul]
      _ = inverseCertificate *ᵥ (evaluationMatrix *ᵥ g) :=
        (Matrix.mulVec_mulVec g inverseCertificate evaluationMatrix).symm
      _ = 0 := by rw [he, Matrix.mulVec_zero]
  exact congrFun hz j

end KempfNess.PolynomialInvariants
