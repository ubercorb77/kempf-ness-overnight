import KempfNess.RealCoordinates
import KempfNess.CalogeroMoser

/-!
# Global unitary coverage by the Calogero–Moser normal form

Source: `RESULTS.md:130-138`, the existence direction of Theorem 2″.
The spectrum condition is imposed on the original Hermitian part and is
transported through the constructed symmetric and orthogonal gauges.
-/

namespace KempfNess

open Matrix

theorem one_port_eq_column {n : ℕ} (U : Matrix (Fin n) (Fin 1) ℝ) :
    U = column (fun i => U i 0) := by
  ext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

theorem unitary_gauge_mul {n : ℕ} (g h : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹)
    (hh : (h : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑h⁻¹) :
    (↑(g * h) : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(g * h)⁻¹ := by
  change ((g : Matrix (Fin n) (Fin n) ℂ) * (h : Matrix (Fin n) (Fin n) ℂ))ᴴ =
    (↑h⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
  rw [Matrix.conjTranspose_mul, hg, hh]

theorem cm_simpleHermitianSpectrum_iff {n : ℕ} (x y u v : Fin n → ℝ) :
    (cmRealization x y u v).SimpleHermitianSpectrum ↔ Function.Injective x := by
  change (hermitianPart (realSymmetricSystem (Matrix.diagonal x)
    (cmY x y u v) (column u) (column v)).A).charpoly.Separable ↔ _
  rw [hermitianPart_realSymmetricSystem _ _ _ _ (Matrix.diagonal_transpose x)
    (cm_symmetric x y u v), diagonal_simple_spectrum_iff]

namespace Realization

theorem symmetric_balanced_cm_normal_form {n : ℕ}
    (w : KempfNess.Realization n 1 1) (hsym : w.transpose = w)
    (hmu : w.MomentZero) (hspec : w.SimpleHermitianSpectrum) :
    ∃ O : Matrix.orthogonalGroup (Fin n) ℝ, ∃ x y u v : Fin n → ℝ,
      Function.Injective x ∧ gauge (realOrthogonalGauge O) w = cmRealization x y u v := by
  obtain ⟨O, x, Y, U, V, hYsym, he, hspec'⟩ := symmetric_orthogonal_diagonal_chart w hsym
  have hx : Function.Injective x := hspec'.mpr hspec
  have hU := one_port_eq_column U
  have hV := one_port_eq_column V
  have hm : (realSymmetricSystem (Matrix.diagonal x) Y U V).MomentZero := by
    rw [← he]
    exact momentZero_gauge_unitary w hmu (realOrthogonalGauge O) (realOrthogonalGauge_unitary O)
  rw [realSymmetricSystem_momentZero_iff _ _ _ _ (Matrix.diagonal_transpose x) hYsym,
    hU, hV, column_outer, column_outer] at hm
  have hY := cmY_unique x (fun i => Y i i) (fun i => U i 0) (fun i => V i 0)
    Y hx (fun _ => rfl) hm
  refine ⟨O, x, (fun i => Y i i), (fun i => U i 0), (fun i => V i 0), hx, ?_⟩
  rw [he]
  change realSymmetricSystem (Matrix.diagonal x) Y U V =
    realSymmetricSystem (Matrix.diagonal x)
      (cmY x (fun i => Y i i) (fun i => U i 0) (fun i => V i 0))
        (column (fun i => U i 0)) (column (fun i => V i 0))
  calc
    _ = realSymmetricSystem (Matrix.diagonal x) Y
        (column (fun i => U i 0)) (column (fun i => V i 0)) := by rw [hU, hV]; rfl
    _ = _ := congrArg (fun Z => realSymmetricSystem (Matrix.diagonal x) Z
      (column (fun i => U i 0)) (column (fun i => V i 0))) hY

theorem balanced_minimal_cm_normal_form {n : ℕ}
    (w : KempfNess.Realization n 1 1) (hw : w.Minimal)
    (hmu : w.MomentZero) (hspec : w.SimpleHermitianSpectrum) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (g : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑g⁻¹ ∧
        ∃ x y u v : Fin n → ℝ, Function.Injective x ∧ gauge g w = cmRealization x y u v := by
  obtain ⟨q, hqu, hqs, hqm⟩ := reciprocal_balanced_exists_symmetric_unitary_gauge
    w hw hmu (siso_rationalReciprocal w)
  have hqspec := (simpleHermitianSpectrum_gauge_iff w q hqu).mpr hspec
  obtain ⟨O, x, y, u, v, hx, he⟩ := symmetric_balanced_cm_normal_form
    (gauge q w) hqs hqm hqspec
  refine ⟨realOrthogonalGauge O * q,
    unitary_gauge_mul _ _ (realOrthogonalGauge_unitary O) hqu, x, y, u, v, hx, ?_⟩
  rw [gauge_mul]
  exact he

end Realization
end KempfNess
