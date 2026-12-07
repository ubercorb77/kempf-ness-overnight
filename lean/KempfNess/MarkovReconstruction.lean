import KempfNess.QuotientObservables
import Mathlib.Topology.Instances.Matrix

/-! Exact finite Markov frame formulas reconstruct the original normalized realization. -/

namespace KempfNess.Realization

open Matrix
open scoped Topology

noncomputable def observationFrame {n m p : ℕ} (v : KempfNess.Realization n m p)
    (d : Fin n → (ℕ × Fin p) →₀ ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (d i).sum (fun a z => z * (v.C * v.A ^ a.1) a.2 j)

theorem observationFrame_transpose {n m p : ℕ} (v : KempfNess.Realization n m p)
    (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    v.observationFrame d = (v.transpose.reachFrame d)ᵀ := by
  ext i j
  simp only [observationFrame, reachFrame, reachMap, Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro a _
  change _ = (d i) a * ((v.Aᵀ ^ a.1 * v.Cᵀ) j a.2)
  rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.transpose_apply]

theorem observable_exists_observationFrame_identity {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Observable) :
    ∃ d : Fin n → (ℕ × Fin p) →₀ ℂ, v.observationFrame d = 1 := by
  obtain ⟨d, hd⟩ := controllable_exists_reachFrame_identity v.transpose
    ((observable_iff_transpose_controllable v).mp hv)
  exact ⟨d, by rw [observationFrame_transpose, hd, Matrix.transpose_one]⟩

theorem observationFrame_mulVec {n m p : ℕ} (v : KempfNess.Realization n m p)
    (d : Fin n → (ℕ × Fin p) →₀ ℂ) (x : Fin n → ℂ) (i : Fin n) :
    (v.observationFrame d *ᵥ x) i =
      (d i).sum (fun a z => z * v.observeMap x a.1 a.2) := by
  classical
  simp only [observationFrame, Finsupp.sum, Matrix.mulVec, dotProduct,
    Finset.sum_mul, observeMap_apply, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem observeMap_state_power {n m p : ℕ} (v : KempfNess.Realization n m p)
    (s k : ℕ) (x : Fin n → ℂ) :
    v.observeMap (v.A ^ s *ᵥ x) k = v.observeMap x (k + s) := by
  simp only [observeMap_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_add]

theorem observeMap_reachMap {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : (ℕ × Fin m) →₀ ℂ) (k : ℕ) (a : Fin p) :
    v.observeMap (v.reachMap c) k a =
      c.sum (fun b z => z * v.markov (k + b.1) a b.2) := by
  simp only [reachMap, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    observe_reachable, Matrix.col_apply]

noncomputable def markovOutputFrame {n m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ) (c : Fin n → (ℕ × Fin m) →₀ ℂ)
    (s : ℕ) : Matrix (Fin p) (Fin n) ℂ :=
  fun a j => (c j).sum (fun b z => z * h (s + b.1) a b.2)

noncomputable def markovInputFrame {n m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    Matrix (Fin n) (Fin m) ℂ :=
  fun i b => (d i).sum (fun a z => z * h a.1 a.2 b)

noncomputable def markovFramePair {n m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (s : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (d i).sum (fun a z => z * markovOutputFrame h c (a.1 + s) a.2 j)

theorem markovOutputFrame_eq {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (s : ℕ) :
    markovOutputFrame v.markov c s = v.C * v.A ^ s * v.reachFrame c := by
  ext a j
  change _ = v.observeMap (v.reachMap (c j)) s a
  exact (observeMap_reachMap v (c j) s a).symm

theorem markovInputFrame_eq {n m p : ℕ} (v : KempfNess.Realization n m p)
    (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    markovInputFrame v.markov d = v.observationFrame d * v.B := by
  ext i b
  change _ = (v.observationFrame d *ᵥ v.B.col b) i
  rw [observationFrame_mulVec]
  rfl

theorem markovFramePair_eq {n m p : ℕ} (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (s : ℕ) :
    markovFramePair v.markov c d s = v.observationFrame d * v.A ^ s * v.reachFrame c := by
  ext i j
  change _ = ((v.observationFrame d * v.A ^ s) *ᵥ v.reachMap (c j)) i
  rw [← Matrix.mulVec_mulVec, observationFrame_mulVec]
  simp only [markovFramePair, markovOutputFrame, observeMap_state_power, observeMap_reachMap]

theorem markovOutputFrame_continuous {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (s : ℕ) :
    Continuous (fun h : ℕ → Matrix (Fin p) (Fin m) ℂ => markovOutputFrame h c s) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro j
  simp only [markovOutputFrame, Finsupp.sum]
  exact continuous_finset_sum _ (fun b _ => continuous_const.mul
    ((continuous_apply b.2).comp ((continuous_apply a).comp (continuous_apply (s + b.1)))))

theorem markovInputFrame_continuous {n m p : ℕ}
    (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    Continuous (fun h : ℕ → Matrix (Fin p) (Fin m) ℂ => markovInputFrame h d) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro b
  simp only [markovInputFrame, Finsupp.sum]
  exact continuous_finset_sum _ (fun a _ => continuous_const.mul
    ((continuous_apply b).comp ((continuous_apply a.2).comp (continuous_apply a.1))))

theorem markovFramePair_continuous {n m p : ℕ}
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) (s : ℕ) :
    Continuous (fun h : ℕ → Matrix (Fin p) (Fin m) ℂ => markovFramePair h c d s) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [markovFramePair, Finsupp.sum]
  exact continuous_finset_sum _ (fun a _ => continuous_const.mul
    ((markovOutputFrame_continuous c (a.1 + s)).matrix_elem a.2 j))

noncomputable def markovReconstruction {n m p : ℕ}
    (h : ℕ → Matrix (Fin p) (Fin m) ℂ)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ) :
    KempfNess.Realization n m p :=
  ⟨(markovFramePair h c d 0)⁻¹ * markovFramePair h c d 1,
    (markovFramePair h c d 0)⁻¹ * markovInputFrame h d,
    markovOutputFrame h c 0⟩

theorem markovReconstruction_eq_normalize {n m p : ℕ}
    (v : KempfNess.Realization n m p)
    (c : Fin n → (ℕ × Fin m) →₀ ℂ) (d : Fin n → (ℕ × Fin p) →₀ ℂ)
    (h : (markovFramePair v.markov c d 0).det ≠ 0) :
    markovReconstruction v.markov c d = v.frameNormalize c := by
  have hdet : (v.observationFrame d).det ≠ 0 ∧ (v.reachFrame c).det ≠ 0 := by
    simpa only [markovFramePair_eq, pow_zero, Matrix.mul_one, Matrix.det_mul,
      mul_ne_zero_iff] using h
  simp only [markovReconstruction, markovFramePair_eq, markovInputFrame_eq,
    markovOutputFrame_eq, pow_zero, pow_one, Matrix.mul_one, Matrix.mul_inv_rev,
    frameNormalize]
  have hi := Matrix.nonsing_inv_mul (v.observationFrame d)
    (isUnit_iff_ne_zero.mpr hdet.1)
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (v.observationFrame d)⁻¹
    (v.observationFrame d), hi, Matrix.one_mul]

end KempfNess.Realization
