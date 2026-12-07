import KempfNess.SymmetricGradient

/-!
# The complex adjoint of the Calogero–Moser parameter variation

Source: `scripts/scale_cm.py:1-25`. These are exact-arithmetic identities.
The source parameter arrays and returned real gradient are connected in the
dependent implementation modules. Distinct coordinates are explicit wherever
differentiating an inverse gap requires them.
-/

namespace KempfNess.CMAdjoint

theorem sum_row_scalar {n : ℕ} (M : Fin n → Fin n → ℂ) (a : Fin n → ℂ) :
    (∑ i, ∑ j, M i j * a i) = ∑ i, (∑ j, M i j) * a i := by
  simp only [Finset.sum_mul]

theorem sum_column_scalar {n : ℕ} (M : Fin n → Fin n → ℂ) (a : Fin n → ℂ) :
    (∑ i, ∑ j, M i j * a j) = ∑ i, (∑ j, M j i) * a i := by
  rw [Finset.sum_comm]
  exact sum_row_scalar (fun i j => M j i) a

theorem difference_adjoint {n : ℕ} (M : Fin n → Fin n → ℂ) (a : Fin n → ℂ) :
    (∑ i, ∑ j, M i j * (a i - a j)) =
      ∑ i, ((∑ j, M i j) - ∑ j, M j i) * a i := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_row_scalar, sum_column_scalar]
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem sum_row_product {n : ℕ} (M : Fin n → Fin n → ℂ) (b a : Fin n → ℂ) :
    (∑ i, ∑ j, M i j * (a i * b j)) = ∑ i, (∑ j, M i j * b j) * a i := by
  calc
    _ = ∑ i, ∑ j, (M i j * b j) * a i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := sum_row_scalar (fun i j => M i j * b j) a

theorem sum_column_product {n : ℕ} (M : Fin n → Fin n → ℂ) (b a : Fin n → ℂ) :
    (∑ i, ∑ j, M i j * (b i * a j)) = ∑ i, (∑ j, M j i * b j) * a i := by
  calc
    _ = ∑ j, ∑ i, M i j * (b i * a j) := Finset.sum_comm
    _ = ∑ j, ∑ i, M i j * (a j * b i) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := sum_row_product (fun i j => M j i) b a

theorem wedge_adjoint {n : ℕ} (M : Fin n → Fin n → ℂ) (u v du dv : Fin n → ℂ) :
    (∑ i, ∑ j, M i j *
      (dv i * u j + v i * du j - du i * v j - u i * dv j)) =
      (∑ i, ((∑ j, M j i * v j) - ∑ j, M i j * v j) * du i) +
      ∑ i, ((∑ j, M i j * u j) - ∑ j, M j i * u j) * dv i := by
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_row_product M u dv, sum_column_product M v du,
    sum_row_product M v du, sum_column_product M u dv]
  simp only [sub_mul, Finset.sum_sub_distrib]
  abel

noncomputable def stateVariation {n : ℕ} (D W : Matrix (Fin n) (Fin n) ℂ)
    (u v dx dy du dv : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal dx + Complex.I • Matrix.diagonal dy +
    Matrix.of (fun i j => Complex.I *
      (D i j * (dv i * u j + v i * du j - du i * v j - u i * dv j) -
        W i j * D i j ^ 2 * (dx i - dx j)))

noncomputable def denominatorCoefficient {n : ℕ}
    (G D W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => Complex.I * star (G i j) * (-W i j * D i j ^ 2)

noncomputable def numeratorCoefficient {n : ℕ}
    (G D : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => Complex.I * star (G i j) * D i j

theorem frobenius_diagonal_right {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    KempfNess.frobenius G (Matrix.diagonal z) = ∑ i, star (G i i) * z i := by
  simp [KempfNess.frobenius, Matrix.diagonal_apply]

theorem frobenius_I_smul_right {n : ℕ} (G N : Matrix (Fin n) (Fin n) ℂ) :
    KempfNess.frobenius G (Complex.I • N) = Complex.I * KempfNess.frobenius G N := by
  simp only [KempfNess.frobenius, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem off_diagonal_pairing {n : ℕ} (G D W : Matrix (Fin n) (Fin n) ℂ)
    (u v dx du dv : Fin n → ℂ) :
    KempfNess.frobenius G (Matrix.of (fun i j => Complex.I *
      (D i j * (dv i * u j + v i * du j - du i * v j - u i * dv j) -
        W i j * D i j ^ 2 * (dx i - dx j)))) =
      (∑ i, ∑ j, numeratorCoefficient G D i j *
        (dv i * u j + v i * du j - du i * v j - u i * dv j)) +
      ∑ i, ∑ j, denominatorCoefficient G D W i j * (dx i - dx j) := by
  rw [← Finset.sum_add_distrib]
  unfold KempfNess.frobenius
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [denominatorCoefficient, numeratorCoefficient]
  ring

theorem state_and_port_adjoint {n : ℕ}
    (G D W : Matrix (Fin n) (Fin n) ℂ) (b u v dx dy du dv : Fin n → ℂ) :
    let M := denominatorCoefficient G D W
    let S := numeratorCoefficient G D
    KempfNess.frobenius G (stateVariation D W u v dx dy du dv) +
      (∑ i, star (b i) * (du i + Complex.I * dv i)) =
      ∑ i : Fin n, ((star (G i i) + (∑ j, M i j) - ∑ j, M j i) * dx i +
        (Complex.I * star (G i i)) * dy i +
        ((∑ j, S j i * v j) - (∑ j, S i j * v j) + star (b i)) * du i +
        ((∑ j, S i j * u j) - (∑ j, S j i * u j) + Complex.I * star (b i)) * dv i) := by
  dsimp only
  rw [stateVariation, KempfNess.frobenius_add_right, KempfNess.frobenius_add_right,
    frobenius_I_smul_right, frobenius_diagonal_right, frobenius_diagonal_right,
    off_diagonal_pairing, wedge_adjoint, difference_adjoint]
  rw [Finset.mul_sum]
  repeat rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end KempfNess.CMAdjoint
