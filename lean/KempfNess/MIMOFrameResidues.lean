import KempfNess.MIMOFrame

/-! The four parameters are the pole and three independent rank-one residue entries, with their actual transfer and derivatives. -/

namespace KempfNess.MIMOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def base : Fin 4 → ℂ := ![0, 4, 0, 0]

noncomputable def family (z : Fin 4 → ℂ) : KempfNess.Realization 1 2 2 :=
  ⟨!![z 0], !![2, 2 * z 2 / z 1], !![z 1 / 2; z 3 / 2]⟩

theorem family_base : family base = witness := by
  norm_num [family, base, witness, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

noncomputable def residueData (z : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 1, z 2; z 3, z 3 * z 2 / z 1]

theorem family_residue (z : Fin 4 → ℂ) (hz : z 1 ≠ 0) :
    Conformal.modalResidue (family z) 0 = residueData z := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Conformal.modalResidue, family, residueData] <;>
    field_simp [hz] <;> ring

theorem residueData_det (z : Fin 4 → ℂ) (hz : z 1 ≠ 0) : (residueData z).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [residueData, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hz]
  ring

theorem residueData_reconstruction (R : Matrix (Fin 2) (Fin 2) ℂ)
    (hR : R.det = 0) (h00 : R 0 0 ≠ 0) (l : ℂ) :
    residueData ![l, R 0 0, R 0 1, R 1 0] = R := by
  have he : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 0 := by simpa [Matrix.det_fin_two] using hR
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [residueData, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  apply (div_eq_iff h00).mpr
  linear_combination -he

theorem family_minimal (z : Fin 4 → ℂ) (hz : z 1 ≠ 0) : (family z).Minimal := by
  apply diagonal_minimal_of_nonzero_ports (family z) (fun _ => z 0)
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j _
    exact Subsingleton.elim i j
  · intro i
    fin_cases i
    exact ⟨0, by norm_num [family]⟩
  · intro i
    fin_cases i
    exact ⟨0, div_ne_zero hz (by norm_num)⟩

theorem family_transfer (z : Fin 4 → ℂ) (hz : z 1 ≠ 0) (i j : Fin 2) :
    (family z).rationalTransfer i j =
      RatFunc.C (residueData z i j) / (RatFunc.X - RatFunc.C (z 0)) := by
  have h := Conformal.diagonal_transfer_residues (family z) (fun _ => z 0)
    (by ext a b; fin_cases a <;> fin_cases b <;> rfl) i j
  simpa only [Fin.sum_univ_one, family_residue z hz] using h

theorem family_line (k : Fin 4) (t : ℂ) :
    family (base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ)) = witness.add ((lift k).smul t) := by
  apply vector_injective
  funext a
  rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  all_goals fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [vector, family, base, Pi.single_apply, witness, lift,
      Realization.add, Realization.smul, smul_eq_mul, Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem family_line_hasDerivAt (k : Fin 4) :
    HasDerivAt (fun t : ℂ => (family (base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ))).coordinates)
      (lift k).coordinates 0 := by
  have hd := ((hasDerivAt_id (0 : ℂ)).smul_const (lift k).coordinates).const_add witness.coordinates
  have he : (fun t : ℂ => (family (base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ))).coordinates) =
      fun t => witness.coordinates + t • (lift k).coordinates := by
    funext t
    rw [family_line]
    rfl
  rw [he]
  simpa using hd

theorem pole_vandermonde : (Matrix.vandermonde (fun _ : Fin 1 => (0 : ℂ))).det = 1 := by
  norm_num [Matrix.det_fin_one, Matrix.vandermonde_apply]

theorem determinant_product_ne_vandermonde :
    (witness.orbitMatrixᴴ * witness.orbitMatrix).det * metricGram.det ≠
      ((‖(Matrix.vandermonde (fun _ : Fin 1 => (0 : ℂ))).det‖ ^ 4 : ℝ) : ℂ) := by
  rw [pole_vandermonde]
  simpa using determinant_product_ne_one

end KempfNess.MIMOFrame
