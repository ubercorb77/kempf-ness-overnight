import KempfNess.ReachFrameGauge
import KempfNess.GaugeCalculus
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The complex frame derivative and its transverse dimension

The derivative is the actual complex Frechet derivative of the reachable-frame
map. Gauge covariance determines its value on every gauge tangent. At an
identity frame it is surjective, and its kernel has complex dimension n(m+p).
This is a transverse-space calculation, not yet a quotient-manifold theorem.
-/

namespace KempfNess.Realization

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable def reachFrameCoordinates {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (x : Ambient n m p) :
    Matrix (Fin n) (Fin n) ℂ := ((coordinateEquiv n m p).symm x).reachFrame c

theorem reachFrameCoordinates_contDiff {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) : ContDiff ℂ ⊤ (@reachFrameCoordinates n m p c) :=
  complex_contDiff_reachFrame_coordinates n m p c

noncomputable def reachFrameDerivative {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    Ambient n m p →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  fderiv ℂ (reachFrameCoordinates c) v.coordinates

theorem reachFrame_hasFDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    HasFDerivAt (reachFrameCoordinates c) (v.reachFrameDerivative c) v.coordinates :=
  ((reachFrameCoordinates_contDiff c).differentiable (by simp) v.coordinates).hasFDerivAt

theorem reachFrameDerivative_tangent {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    v.reachFrameDerivative c (v.orbitTangent X).coordinates = X * v.reachFrame c := by
  have hc := ((reachFrame_hasFDerivAt v c).restrictScalars ℝ).comp_hasDerivAt_of_eq 0
    (gauge_coordinates_hasDerivAt v (gaugeLine X) (gaugeLine_zero X) X
      (gaugeLine_hasDerivAt_entry X)) (by simp [gaugeLine_zero])
  have hp : HasDerivAt
      (fun t => (gaugeLine X t : Matrix (Fin n) (Fin n) ℂ) * v.reachFrame c)
      (X * v.reachFrame c) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [Matrix.mul_zero, add_zero] using
      KempfNess.hasDerivAt_matrix_mul
        (fun t => (gaugeLine X t : Matrix (Fin n) (Fin n) ℂ))
        (fun _ => v.reachFrame c) X 0 0 (gaugeLine_hasDerivAt_entry X)
        (fun i j => hasDerivAt_const 0 (v.reachFrame c i j)) i j
  change HasDerivAt (fun t => (gauge (gaugeLine X t) v).reachFrame c)
    (v.reachFrameDerivative c (v.orbitTangent X).coordinates) 0 at hc
  simp only [reachFrame_gauge] at hc
  exact hc.unique hp

theorem reachFrameDerivative_surjective {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    Function.Surjective (v.reachFrameDerivative c) := by
  intro X
  exact ⟨(v.orbitTangent X).coordinates, by rw [reachFrameDerivative_tangent, hc, Matrix.mul_one]⟩

theorem reachFrameDerivative_range {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (hc : v.reachFrame c = 1) :
    LinearMap.range (v.reachFrameDerivative c) = ⊤ :=
  LinearMap.range_eq_top.mpr (reachFrameDerivative_surjective v c hc)

theorem ambient_finrank_complex (n m p : ℕ) :
    Module.finrank ℂ (Ambient n m p) = n * n + n * m + p * n := by
  simp [Ambient, Matrix, Module.finrank_prod, Module.finrank_pi_fintype, Nat.add_assoc]

theorem reachFrameDerivative_kernel_finrank {n m p : ℕ}
    (v : KempfNess.Realization n m p) (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (hc : v.reachFrame c = 1) :
    Module.finrank ℂ (LinearMap.ker (v.reachFrameDerivative c)) = n * (m + p) := by
  have hd := LinearMap.finrank_range_add_finrank_ker
    (v.reachFrameDerivative c : Ambient n m p →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
  have hr : LinearMap.range
      (v.reachFrameDerivative c : Ambient n m p →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) = ⊤ :=
    LinearMap.range_eq_top.mpr (reachFrameDerivative_surjective v c hc)
  rw [hr, finrank_top, ambient_finrank_complex] at hd
  have hm : Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n * n := by
    simp [Matrix, Module.finrank_pi_fintype]
  rw [hm] at hd
  change n * n + Module.finrank ℂ (LinearMap.ker (v.reachFrameDerivative c)) =
    n * n + n * m + p * n at hd
  nlinarith

theorem reachFrame_hasStrictFDerivAt {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    HasStrictFDerivAt (reachFrameCoordinates c) (v.reachFrameDerivative c) v.coordinates :=
  (reachFrameCoordinates_contDiff c).hasStrictFDerivAt (by simp)

end KempfNess.Realization
