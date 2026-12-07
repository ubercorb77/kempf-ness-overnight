import KempfNess.CayleyCritical
import KempfNess.CayleyPolynomial
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Algebra.BigOperators.Intervals

/-! The actual upper-triangle coordinates and their saturated polynomial system characterize chart criticality. -/

namespace KempfNess.Cayley
open Matrix MvPolynomial Filter
open scoped Topology Matrix.Norms.Operator

abbrev Coordinate (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}

def skewEntries {n : ℕ} {R : Type*} [AddCommGroup R] (k : Coordinate n → R) :
    Matrix (Fin n) (Fin n) R := fun i j =>
  if h : i < j then k ⟨(i,j),h⟩ else if h : j < i then -k ⟨(j,i),h⟩ else 0

theorem skewEntries_transpose {n : ℕ} {R : Type*} [AddCommGroup R]
    (k : Coordinate n → R) : (skewEntries k)ᵀ = -skewEntries k := by
  ext i j
  by_cases hij : i < j
  · simp [skewEntries, hij, not_lt_of_ge (le_of_lt hij)]
  · by_cases hji : j < i
    · simp [skewEntries, hij, hji]
    · simp [skewEntries, hij, hji]

noncomputable def parameterMatrix {n : ℕ} (k : Coordinate n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Complex.I • skewEntries k

theorem parameterMatrix_skew {n : ℕ} (k : Coordinate n → ℂ) :
    (parameterMatrix k)ᵀ = -parameterMatrix k := by
  rw [parameterMatrix, Matrix.transpose_smul, skewEntries_transpose, smul_neg]

noncomputable def parameterLinear (n : ℕ) :
    (Coordinate n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := parameterMatrix
  map_add' k h := by
    ext i j
    simp only [parameterMatrix, skewEntries, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' z k := by
    ext i j
    simp only [parameterMatrix, skewEntries, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

theorem parameterMatrix_injective (n : ℕ) : Function.Injective (@parameterMatrix n) := by
  intro k h he
  funext a
  have hh := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X a.val.1 a.val.2) he
  have hh' : Complex.I * k a = Complex.I * h a := by
    simpa [parameterMatrix, skewEntries, a.property] using hh
  exact mul_left_cancel₀ Complex.I_ne_zero hh'

theorem parameterMatrix_surjective_skew {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᵀ = -X) :
    ∃ k : Coordinate n → ℂ, parameterMatrix k = X := by
  refine ⟨fun a => -Complex.I * X a.val.1 a.val.2,?_⟩
  ext i j
  have hs := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) hX
  change X j i = -X i j at hs
  by_cases hij : i < j
  · simp [parameterMatrix, skewEntries, hij, ← mul_assoc]
  · by_cases hji : j < i
    · simp [parameterMatrix, skewEntries, hij, hji, hs, ← mul_assoc]
    · have he : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      have hz : X i i = 0 := by linear_combination (1/2 : ℂ) * hs
      simp [parameterMatrix, skewEntries, hz]

theorem parameter_update_hasDerivAt_entry {n : ℕ} (k : Coordinate n → ℂ)
    (a : Coordinate n) (i j : Fin n) :
    HasDerivAt (fun z : ℂ => parameterMatrix (Function.update k a z) i j)
      (parameterMatrix (Pi.single a 1) i j) (k a) := by
  have hd := (parameterLinear n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (k a) (hasDerivAt_update k a (k a))
  let e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (k a) hd

noncomputable def criticalFunctionalLinear {n : ℕ} (u v : Fin n → ℂ)
    (b X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun := criticalFunctional u v b X
  map_add' H J := by
    simp only [criticalFunctional, forwardDerivative, Matrix.mul_add, Matrix.add_mul,
      smul_add, Matrix.trace_add]
  map_smul' z H := by
    simp only [criticalFunctional, forwardDerivative, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]
    ring

theorem finite_linear_zero_of_coordinate_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] ℂ) (hL : ∀ a, L (Pi.single a 1) = 0) (k : ι → ℂ) : L k = 0 := by
  have he : (∑ a, k a • (Pi.single a (1 : ℂ) : ι → ℂ)) = k := by
    funext j
    simp [Pi.single_apply]
  rw [← he, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul, hL, smul_zero]

theorem isCritical_parameter_iff {n : ℕ} (u v : Fin n → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) (k : Coordinate n → ℂ)
    (ha : IsUnit (1-parameterMatrix k).det) :
    Brockett.IsCritical u v b (forward (parameterMatrix k)) ↔
      ∀ a : Coordinate n, HasDerivAt
        (fun z : ℂ => Brockett.value u v b (forward (parameterMatrix (Function.update k a z))))
        0 (k a) := by
  rw [isCritical_forward_iff u v b (parameterMatrix k) (parameterMatrix_skew k) ha]
  have hd (a : Coordinate n) := value_forward_hasDerivAt u v b
    (fun z => parameterMatrix (Function.update k a z)) (parameterMatrix (Pi.single a 1))
    (k a) (parameter_update_hasDerivAt_entry k a) (by simpa using ha)
  simp only [Function.update_eq_self] at hd
  constructor
  · intro hh a
    simpa only [hh _ (parameterMatrix_skew _)] using hd a
  · intro hp H hH
    obtain ⟨h,he⟩ := parameterMatrix_surjective_skew H hH
    let L := (criticalFunctionalLinear u v b (parameterMatrix k)).comp (parameterLinear n)
    have hz (a : Coordinate n) : L (Pi.single a 1) = 0 := (hd a).unique (hp a)
    have hl := finite_linear_zero_of_coordinate_zero L hz h
    change criticalFunctional u v b (parameterMatrix k) (parameterMatrix h) = 0 at hl
    rwa [he] at hl

noncomputable def polynomialParameter (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Coordinate n) ℂ) :=
  (C Complex.I : MvPolynomial (Coordinate n) ℂ) •
    skewEntries (fun a : Coordinate n => (MvPolynomial.X a : MvPolynomial (Coordinate n) ℂ))

theorem polynomialParameter_eval {n : ℕ} (k : Coordinate n → ℂ) :
    (eval k).mapMatrix (polynomialParameter n) = parameterMatrix k := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polynomialParameter, parameterMatrix,
    Matrix.smul_apply, smul_eq_mul, map_mul, eval_C, skewEntries]
  split_ifs <;> simp

theorem rational_source_update_iff {n : ℕ} {ι : Type*} [DecidableEq ι]
    (u v : Fin n → ℂ) (b : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (k : ι → ℂ) (a : ι)
    (hden : eval k (polynomialDenominator M) ≠ 0) :
    HasDerivAt (fun z : ℂ =>
      eval (Function.update k a z) (polynomialNumerator u v b c M) /
      eval (Function.update k a z) (polynomialDenominator M) ^ 2) 0 (k a) ↔
    HasDerivAt (fun z : ℂ => Brockett.value u v b
      (forward ((eval (Function.update k a z)).mapMatrix M))) 0 (k a) := by
  have hd := (polynomial_update_hasDerivAt (polynomialDenominator M) k a).continuousAt
  have he : (fun z : ℂ =>
      eval (Function.update k a z) (polynomialNumerator u v b c M) /
      eval (Function.update k a z) (polynomialDenominator M) ^ 2) =ᶠ[𝓝 (k a)]
      (fun z => Brockett.value u v b (forward ((eval (Function.update k a z)).mapMatrix M))-c) := by
    filter_upwards [hd.eventually_ne (by simpa using hden)] with z hz
    exact polynomial_rational_energy u v b c M (Function.update k a z) hz
  constructor
  · intro h
    have hs := (h.congr_of_eventuallyEq he.symm).add_const c
    simpa only [sub_add_cancel] using hs
  · intro h
    exact (h.sub_const c).congr_of_eventuallyEq he

theorem source_saturated_equations_iff_critical {n : ℕ}
    (u v : Fin n → ℂ) (b : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (k : Coordinate n → ℂ) :
    (∃ t : ℂ, t * eval k (polynomialDenominator (polynomialParameter n)) - 1 = 0 ∧
      ∀ a, eval k (polynomialEquation (polynomialNumerator u v b c (polynomialParameter n))
        (polynomialDenominator (polynomialParameter n)) a) = 0) ↔
    IsUnit (1-parameterMatrix k).det ∧
      Brockett.IsCritical u v b (forward (parameterMatrix k)) := by
  rw [saturated_equations_iff_native_partials]
  have he : eval k (polynomialDenominator (polynomialParameter n)) =
      (1-parameterMatrix k).det := by
    rw [polynomialDenominator_eval, polynomialParameter_eval]
    rfl
  constructor
  · rintro ⟨hd,hp⟩
    have ha : IsUnit (1-parameterMatrix k).det := isUnit_iff_ne_zero.mpr (he ▸ hd)
    refine ⟨ha,(isCritical_parameter_iff u v b k ha).mpr ?_⟩
    intro a
    have hh := (rational_source_update_iff u v b c (polynomialParameter n) k a hd).mp (hp a)
    simpa only [polynomialParameter_eval] using hh
  · rintro ⟨ha,hc⟩
    have hd : eval k (polynomialDenominator (polynomialParameter n)) ≠ 0 :=
      he.symm ▸ isUnit_iff_ne_zero.mp ha
    refine ⟨hd,?_⟩
    intro a
    apply (rational_source_update_iff u v b c (polynomialParameter n) k a hd).mpr
    simpa only [polynomialParameter_eval] using (isCritical_parameter_iff u v b k ha).mp hc a

end KempfNess.Cayley


namespace KempfNess.Cayley

def coordinateEquivSigma (n : ℕ) : Coordinate n ≃ Σ j : Fin n, Fin j.val where
  toFun a := ⟨a.val.2, ⟨a.val.1.val,a.property⟩⟩
  invFun a := ⟨(⟨a.2.val,lt_trans a.2.isLt a.1.isLt⟩,a.1),a.2.isLt⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext (Fin.ext rfl) rfl
  right_inv a := by
    rcases a with ⟨j,i⟩
    rfl

theorem coordinate_card (n : ℕ) : Fintype.card (Coordinate n) = n*(n-1)/2 := by
  rw [Fintype.card_congr (coordinateEquivSigma n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ i : Fin n, (fun j : ℕ => j) i.val) = n*(n-1)/2
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j) n]
  exact Finset.sum_range_id n

end KempfNess.Cayley

