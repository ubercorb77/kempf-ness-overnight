import KempfNess.MIMOFrameCharts

/-! A normalized residue-factor chart gives product one at the same witness; both coordinate charts and native metrics are identified. -/

namespace KempfNess.MIMOFrame

open Matrix Realization
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def factorToResidue (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![z 0, z 1, z 1 * z 2, z 3]

noncomputable def residueToFactor (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![z 0, z 1, z 2 / z 1, z 3]

theorem factorToResidue_base : factorToResidue base = base := by
  norm_num [factorToResidue, base, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]

theorem residueToFactor_left (z : Fin 4 → ℂ) (hz : z 1 ≠ 0) :
    residueToFactor (factorToResidue z) = z := by
  funext i
  fin_cases i <;>
    simp [residueToFactor, factorToResidue, hz, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]

theorem factorToResidue_left (z : Fin 4 → ℂ) (hz : z 1 ≠ 0) :
    factorToResidue (residueToFactor z) = z := by
  funext i
  fin_cases i <;>
    simp [residueToFactor, factorToResidue, hz, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> field_simp [hz]

theorem factorToResidue_contDiff : ContDiff ℂ ⊤ factorToResidue := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · change ContDiff ℂ ⊤ (fun z : Fin 4 → ℂ => z 0)
    fun_prop
  · change ContDiff ℂ ⊤ (fun z : Fin 4 → ℂ => z 1)
    fun_prop
  · change ContDiff ℂ ⊤ (fun z : Fin 4 → ℂ => z 1 * z 2)
    fun_prop
  · change ContDiff ℂ ⊤ (fun z : Fin 4 → ℂ => z 3)
    fun_prop

theorem residueToFactor_contDiffOn :
    ContDiffOn ℂ ⊤ residueToFactor {z | z 1 ≠ 0} := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.2
  intro i
  fin_cases i
  · change ContDiffAt ℂ ⊤ (fun w : Fin 4 → ℂ => w 0) z
    fun_prop
  · change ContDiffAt ℂ ⊤ (fun w : Fin 4 → ℂ => w 1) z
    fun_prop
  · change ContDiffAt ℂ ⊤ (fun w : Fin 4 → ℂ => w 2 / w 1) z
    fun_prop (disch := exact hz)
  · change ContDiffAt ℂ ⊤ (fun w : Fin 4 → ℂ => w 3) z
    fun_prop

noncomputable def factorCoordinateChange : PartialHomeomorph (Fin 4 → ℂ) (Fin 4 → ℂ) where
  toFun := factorToResidue
  invFun := residueToFactor
  source := {z | z 1 ≠ 0}
  target := {z | z 1 ≠ 0}
  map_source' z hz := hz
  map_target' z hz := hz
  left_inv' z hz := residueToFactor_left z hz
  right_inv' z hz := factorToResidue_left z hz
  open_source := isOpen_ne_fun (continuous_apply 1) continuous_const
  open_target := isOpen_ne_fun (continuous_apply 1) continuous_const
  continuousOn_toFun := factorToResidue_contDiff.continuous.continuousOn
  continuousOn_invFun := residueToFactor_contDiffOn.continuousOn

theorem exists_factor_quotient_chart :
    ∃ e : PartialHomeomorph (Fin 4 → ℂ) (TransferQuotient 1 2 2),
      base ∈ e.source ∧ (∀ z ∈ e.source, z 1 ≠ 0) ∧
      (∀ z ∈ e.source, ∀ hz : z 1 ≠ 0,
        e z = transferQuotientMk (familyPoint (factorToResidue z) hz)) ∧
      ContMDiffOn (𝓘(ℂ, Fin 4 → ℂ)) (𝓘(ℂ, TransferModel 1 2 2)) ⊤ e e.source ∧
      ContMDiffOn (𝓘(ℂ, TransferModel 1 2 2)) (𝓘(ℂ, Fin 4 → ℂ)) ⊤ e.symm e.target := by
  obtain ⟨e₀, hb₀, hsource, he₀, hf, hi⟩ := exists_residue_quotient_chart
  let e := factorCoordinateChange.trans e₀
  have hbase : base ∈ e.source := by
    refine ⟨by norm_num [factorCoordinateChange, base], ?_⟩
    change factorToResidue base ∈ e₀.source
    rw [factorToResidue_base]
    exact hb₀
  refine ⟨e, hbase, fun _ hz => hz.1, ?_, ?_, ?_⟩
  · intro z hz hzn
    exact he₀ (factorToResidue z) hz.2 hzn
  · exact hf.comp (factorToResidue_contDiff.contMDiff.contMDiffOn) (fun _ hz => hz.2)
  · exact residueToFactor_contDiffOn.contMDiffOn.comp
      (hi.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)

noncomputable def factorFamily (z : Fin 4 → ℂ) : KempfNess.Realization 1 2 2 :=
  ⟨!![z 0], !![2, 2 * z 2], !![z 1 / 2; z 3 / 2]⟩

theorem factorFamily_eq (z : Fin 4 → ℂ) (hz : z 1 ≠ 0) :
    factorFamily z = family (factorToResidue z) := by
  apply vector_injective
  funext a
  rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [vector, factorFamily, family, factorToResidue, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;>
    field_simp [hz] <;> ring

noncomputable def factorLift : Fin 4 → KempfNess.Realization 1 2 2 :=
  ![⟨!![1], 0, 0⟩, ⟨0, 0, !![1/2; 0]⟩,
    ⟨0, !![0, 2], 0⟩, ⟨0, 0, !![0; 1/2]⟩]

theorem factorFamily_line (k : Fin 4) (t : ℂ) :
    factorFamily (base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ)) =
      witness.add ((factorLift k).smul t) := by
  apply vector_injective
  funext a
  rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  all_goals fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [vector, factorFamily, base, Pi.single_apply, witness, factorLift,
      Realization.add, Realization.smul, smul_eq_mul, Fin.ext_iff, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem factorFamily_line_hasDerivAt (k : Fin 4) :
    HasDerivAt (fun t : ℂ =>
      (factorFamily (base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ))).coordinates)
      (factorLift k).coordinates 0 := by
  have hd := ((hasDerivAt_id (0 : ℂ)).smul_const (factorLift k).coordinates).const_add witness.coordinates
  have he : (fun t : ℂ =>
      (factorFamily (base + t • (Pi.single k (1 : ℂ) : Fin 4 → ℂ))).coordinates) =
      fun t => witness.coordinates + t • (factorLift k).coordinates := by
    funext t
    rw [factorFamily_line]
    rfl
  rw [he]
  simpa using hd

noncomputable def factorHorizontalLift : Fin 4 → KempfNess.Realization 1 2 2 :=
  ![⟨!![1], 0, 0⟩, ⟨0, !![1/4, 0], !![1/4; 0]⟩,
    ⟨0, !![0, 2], 0⟩, ⟨0, 0, !![0; 1/2]⟩]

theorem factorProjection (k : Fin 4) :
    witness.horizontalProjection witness_minimal.1 (factorLift k) = factorHorizontalLift k := by
  refine horizontalProjection_unique witness witness_minimal.1 (factorLift k)
    (factorHorizontalLift k) ?_ (verticalGenerator k) ?_
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [orbitAdjoint, witness, factorHorizontalLift, Matrix.mul_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, Complex.star_def, map_ofNat]
  · apply vector_injective
    funext a
    rcases a with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
    all_goals fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [vector, factorLift, factorHorizontalLift, verticalGenerator, witness,
        Realization.add, orbitTangent, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two]

noncomputable def factorMetricGram : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  (witness.horizontalProjection witness_minimal.1 (factorLift i)).frobenius
    (witness.horizontalProjection witness_minimal.1 (factorLift j))

theorem factorMetricGram_diagonal :
    factorMetricGram = Matrix.diagonal ![1, 1/8, 4, 1/4] := by
  ext i j
  simp only [factorMetricGram, factorProjection]
  fin_cases i <;> fin_cases j <;>
    norm_num [factorHorizontalLift, Realization.frobenius, KempfNess.frobenius,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.diagonal, Complex.star_def, map_ofNat]

theorem factorMetricGram_det : factorMetricGram.det = 1/8 := by
  rw [factorMetricGram_diagonal, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem factor_determinant_product :
    (witness.orbitMatrixᴴ * witness.orbitMatrix).det * factorMetricGram.det = 1 := by
  rw [orbitGram_det, factorMetricGram_det]
  norm_num

theorem factor_native_quotient_metric (i j : Fin 4) :
    quotientMetricForm (balancedProjection balancedPoint)
      (quotientDerivative (balancedToMinimal balancedPoint) (factorLift i).coordinates)
      (quotientDerivative (balancedToMinimal balancedPoint) (factorLift j).coordinates) =
      (factorMetricGram i j).re := by
  rw [quotientMetricForm_eq_balanced]
  exact (quotientRealPairing_apply (balancedToMinimal balancedPoint)
    (quotientDerivative (balancedToMinimal balancedPoint) (factorLift i).coordinates)
    (quotientDerivative (balancedToMinimal balancedPoint) (factorLift j).coordinates)).trans (by
      rw [quotientHorizontalLift_eq_projection, quotientHorizontalLift_eq_projection]
      rfl)

theorem factor_coordinate_metric_scaling : factorMetricGram.det = 16 * metricGram.det := by
  rw [factorMetricGram_det, metricGram_det]
  norm_num

end KempfNess.MIMOFrame
