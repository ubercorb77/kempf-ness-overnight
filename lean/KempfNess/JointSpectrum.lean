import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-!
# Simultaneous orthogonal diagonalization

The common orthonormal eigenbasis is constructed from the actual joint
eigenspaces of commuting real symmetric matrices.
-/

namespace KempfNess

open Matrix

theorem commuting_symmetric_orthogonal_diagonalization {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (hXY : X * Y = Y * X) :
    ∃ O : Matrix.orthogonalGroup (Fin n) ℝ, ∃ x y : Fin n → ℝ,
      X = O.val * Matrix.diagonal x * O.valᵀ ∧
      Y = O.val * Matrix.diagonal y * O.valᵀ := by
  classical
  have hsX : (Matrix.toEuclideanLin X).IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp hX
  have hsY : (Matrix.toEuclideanLin Y).IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp hY
  have hcomm : Commute (Matrix.toEuclideanLin X) (Matrix.toEuclideanLin Y) := by
    change Commute (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℝ (Fin n)) X)
      (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℝ (Fin n)) Y)
    exact (show Commute X Y from hXY).map _
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let J := Module.End.Eigenvalues (Matrix.toEuclideanLin X) ×
    Module.End.Eigenvalues (Matrix.toEuclideanLin Y)
  let V := fun i : J => Module.End.eigenspace (Matrix.toEuclideanLin X) i.1.val ⊓
    Module.End.eigenspace (Matrix.toEuclideanLin Y) i.2.val
  have horth : OrthogonalFamily ℝ (fun i => V i) (fun i => (V i).subtypeₗᵢ) := by
    apply (hsX.orthogonalFamily_eigenspace_inf_eigenspace hsY).comp
      (f := fun i : J => (i.2.val, i.1.val))
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg Prod.snd h)) (Subtype.ext (congrArg Prod.fst h))
  have htop : (⨆ i, V i) = ⊤ := by
    apply le_antisymm le_top
    rw [← hsX.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hsY hcomm]
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    by_cases ha : Module.End.eigenspace (Matrix.toEuclideanLin X) a = ⊥
    · simp [ha]
    by_cases hb : Module.End.eigenspace (Matrix.toEuclideanLin Y) b = ⊥
    · simp [hb]
    exact le_iSup V (⟨a, ha⟩, ⟨b, hb⟩)
  have hV : DirectSum.IsInternal V :=
    horth.isInternal_iff.mpr (by rw [htop, Submodule.top_orthogonal_eq_bot])
  let b := hV.subordinateOrthonormalBasis hn horth
  let eig := fun i : Fin n => hV.subordinateOrthonormalBasisIndex hn i horth
  let O : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hXe : X * O.val = O.val * Matrix.diagonal (fun i => (eig i).1.val) := by
    ext i j
    have he := Module.End.mem_eigenspace_iff.mp
      (hV.subordinateOrthonormalBasis_subordinate hn j horth).1
    have hei := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) he
    change (X *ᵥ fun k => b j k) i = (eig j).1.val * b j i at hei
    rw [Matrix.mul_diagonal]
    change (X *ᵥ fun k => b j k) i = b j i * (eig j).1.val
    exact hei.trans (mul_comm _ _)
  have hYe : Y * O.val = O.val * Matrix.diagonal (fun i => (eig i).2.val) := by
    ext i j
    have he := Module.End.mem_eigenspace_iff.mp
      (hV.subordinateOrthonormalBasis_subordinate hn j horth).2
    have hei := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) he
    change (Y *ᵥ fun k => b j k) i = (eig j).2.val * b j i at hei
    rw [Matrix.mul_diagonal]
    change (Y *ᵥ fun k => b j k) i = b j i * (eig j).2.val
    exact hei.trans (mul_comm _ _)
  refine ⟨O, (fun i => (eig i).1.val), (fun i => (eig i).2.val), ?_, ?_⟩
  · calc
      X = X * (O.val * O.valᵀ) := by
        rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.property, Matrix.mul_one]
      _ = (X * O.val) * O.valᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hXe]
  · calc
      Y = Y * (O.val * O.valᵀ) := by
        rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.property, Matrix.mul_one]
      _ = (Y * O.val) * O.valᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hYe]

end KempfNess
