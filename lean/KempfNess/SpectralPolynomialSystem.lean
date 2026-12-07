import KempfNess.SpectralClosureGram
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-! Explicit multivariate polynomials evaluate to the cleared master equation and have a unique positive-definite root. -/

namespace KempfNess.SpectralClosure

open Matrix Realization
open scoped ComplexOrder

noncomputable def masterPolynomials {n m p : ℕ} (v : Realization n m p) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
  let X := mvPolynomialX (Fin n) (Fin n) ℂ
  let C := (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n × Fin n) ℂ).mapMatrix
  X*C v.A*X.adjugate*C v.Aᴴ*X - X.det • (C v.Aᴴ*X*C v.A) +
    X.det • (X*C (v.B*v.Bᴴ)*X) - X.det • C (v.Cᴴ*v.C)

theorem masterPolynomials_eval {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) :
    (MvPolynomial.eval (fun k : Fin n × Fin n => G k.1 k.2)).mapMatrix
      (masterPolynomials v) = polynomialMaster v G := by
  let e : MvPolynomial (Fin n × Fin n) ℂ →+* ℂ :=
    MvPolynomial.eval (fun k : Fin n × Fin n => G k.1 k.2)
  let X := mvPolynomialX (Fin n) (Fin n) ℂ
  have hx : e.mapMatrix X = G := mvPolynomialX_mapMatrix_eval G
  have hc (M : Matrix (Fin n) (Fin n) ℂ) :
      e.mapMatrix ((MvPolynomial.C : ℂ →+* MvPolynomial (Fin n × Fin n) ℂ).mapMatrix M) = M := by
    ext i j
    simp [e]
  have hs (a : MvPolynomial (Fin n × Fin n) ℂ)
      (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ)) :
      e.mapMatrix (a • M) = e a • e.mapMatrix M := by
    ext i j
    exact e.map_mul a (M i j)
  have hd : e X.det = G.det := by rw [e.map_det,hx]
  have ha : e.mapMatrix X.adjugate = G.adjugate := by
    rw [e.map_adjugate,hx]
  change e.mapMatrix _ = _
  unfold masterPolynomials
  change e.mapMatrix (X*_ *X.adjugate*_ *X - X.det • (_*X*_) +
    X.det • (X*_ *X) - X.det • _) = _
  simp only [map_sub,map_add,map_mul,hs,hx,hc,hd,ha,polynomialMaster,Matrix.mul_assoc]

theorem masterPolynomials_zero_iff {n m p : ℕ} (v : Realization n m p)
    (G : Matrix (Fin n) (Fin n) ℂ) (hd : G.det ≠ 0) :
    (∀ i j, MvPolynomial.eval (fun k : Fin n × Fin n => G k.1 k.2)
      (masterPolynomials v i j) = 0) ↔ Master.master v G = 0 := by
  rw [← polynomialMaster_zero_iff v G hd,← masterPolynomials_eval v G]
  exact ⟨fun h => Matrix.ext h,fun h i j => congrFun (congrFun h i) j⟩

theorem masterPolynomials_unique_positive_root {n m p : ℕ} (v : Realization n m p)
    (hv : v.Minimal) :
    ∃! G : Matrix (Fin n) (Fin n) ℂ, G.PosDef ∧
      ∀ i j, MvPolynomial.eval (fun k : Fin n × Fin n => G k.1 k.2)
        (masterPolynomials v i j) = 0 := by
  refine ⟨gram v,⟨(gram_spec v hv).1,?_⟩,?_⟩
  · exact (masterPolynomials_zero_iff v _ (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (gram_spec v hv).1.isUnit))).mpr (gram_spec v hv).2
  · rintro G ⟨hG,he⟩
    exact gram_unique v hv G ⟨hG,(masterPolynomials_zero_iff v G (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit))).mp he⟩

end KempfNess.SpectralClosure
