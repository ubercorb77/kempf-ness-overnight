import KempfNess.GramianGaugeFlow
import KempfNess.GramianKrylovFlow
import KempfNess.ReachFrameDerivative

/-! Constructing the local gauge curve and deriving the infinite Gramian laws from the source flow equations. -/

namespace KempfNess.GramianFlow
open Matrix Realization
open scoped Topology Matrix.Norms.Elementwise

theorem inputGramian_gauge_hasDerivAt_at {n m p : ℕ} (v : Realization n m p)
    (h : Summable (inputTerm v)) (X : Matrix (Fin n) (Fin n) ℂ)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (t : ℝ) (hg : g t = 1)
    (hd : ∀ i j, HasDerivAt (fun s => (↑(g s) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) t)
    (i j : Fin n) : HasDerivAt (fun s => inputGramian (gauge (g s) v) i j)
      ((X * inputGramian v + inputGramian v * Xᴴ) i j) t := by
  let q : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ := fun s => g (s+t)
  have hq : ∀ a b, HasDerivAt (fun s => (↑(q s) : Matrix (Fin n) (Fin n) ℂ) a b) (X a b) 0 := by
    intro a b
    simpa only [Function.comp_def, id_eq, one_smul, q] using
      (hd a b).scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).add_const t) (by simp)
  have hz := inputGramian_gauge_hasDerivAt v h X q (by simpa [q] using hg) hq i j
  simpa only [Function.comp_def, id_eq, q, sub_add_cancel, one_smul] using
    hz.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)

theorem outputGramian_gauge_hasDerivAt_at {n m p : ℕ} (v : Realization n m p)
    (h : Summable (outputTerm v)) (X : Matrix (Fin n) (Fin n) ℂ)
    (g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (t : ℝ) (hg : g t = 1)
    (hd : ∀ i j, HasDerivAt (fun s => (↑(g s) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) t)
    (i j : Fin n) : HasDerivAt (fun s => outputGramian (gauge (g s) v) i j)
      (-(Xᴴ * outputGramian v + outputGramian v * X) i j) t := by
  let q : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ := fun s => g (s+t)
  have hq : ∀ a b, HasDerivAt (fun s => (↑(q s) : Matrix (Fin n) (Fin n) ℂ) a b) (X a b) 0 := by
    intro a b
    simpa only [Function.comp_def, id_eq, one_smul, q] using
      (hd a b).scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).add_const t) (by simp)
  have hz := outputGramian_gauge_hasDerivAt v h X q (by simpa [q] using hg) hq i j
  simpa only [Function.comp_def, id_eq, q, sub_add_cancel, one_smul] using
    hz.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)

theorem local_gauge_curve_of_markov {n m p : ℕ} (v : ℝ → Realization n m p)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (hv : (v t).Minimal)
    (hH : ∀ᶠ s in 𝓝 t, ∀ k, (v t).markov k = (v s).markov k)
    (hA : ∀ i j, HasDerivAt (fun s => (v s).A i j) (((v t).orbitTangent X).A i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => (v s).B i j) (((v t).orbitTangent X).B i j) t)
    (hC : ∀ i j, HasDerivAt (fun s => (v s).C i j) (((v t).orbitTangent X).C i j) t) :
    ∃ g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ,
      g t = 1 ∧
      (∀ i j, HasDerivAt (fun s => (↑(g s) : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) t) ∧
      ∀ᶠ s in 𝓝 t, gauge (g s) (v t) = v s := by
  classical
  obtain ⟨c,hc⟩ := controllable_exists_reachFrame_identity (v t) hv.1
  let g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ := fun s =>
    if h : ∀ k, (v t).markov k = (v s).markov k then
      Classical.choose (existsUnique_gauge_of_minimal_markov_eq (v t) (v s) hv h)
    else 1
  have hgt : g t = 1 := by
    dsimp only [g]
    rw [dif_pos (fun _ => rfl)]
    exact ((Classical.choose_spec
      (existsUnique_gauge_of_minimal_markov_eq (v t) (v t) hv (fun _ => rfl))).2 1
        (gauge_one (v t))).symm
  have he : ∀ᶠ s in 𝓝 t, gauge (g s) (v t) = v s := by
    filter_upwards [hH] with s hs
    dsimp only [g]
    rw [dif_pos hs]
    exact (Classical.choose_spec (existsUnique_gauge_of_minimal_markov_eq (v t) (v s) hv hs)).1
  have hframe : ∀ᶠ s in 𝓝 t,
      (↑(g s) : Matrix (Fin n) (Fin n) ℂ) = (v s).reachFrame c := by
    filter_upwards [he] with s hs
    have hf := reachFrame_gauge (v t) (g s) c
    rw [hs, hc, Matrix.mul_one] at hf
    exact hf.symm
  have hdv : HasDerivAt (fun s => (v s).coordinates) ((v t).orbitTangent X).coordinates t :=
    (hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hA i))).prodMk
      ((hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hB i))).prodMk
        (hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (hC i))))
  have hf := ((reachFrame_hasFDerivAt (v t) c).restrictScalars ℝ).comp_hasDerivAt t hdv
  change HasDerivAt (fun s => (v s).reachFrame c)
    ((v t).reachFrameDerivative c ((v t).orbitTangent X).coordinates) t at hf
  rw [reachFrameDerivative_tangent, hc, Matrix.mul_one] at hf
  refine ⟨g,hgt,?_,he⟩
  intro i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j).congr_of_eventuallyEq
    (hframe.mono (fun s hs => congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hs))

theorem infinite_gramians_flow_hasDerivAt {n m p : ℕ} (v : ℝ → Realization n m p)
    (X : ℝ → Matrix (Fin n) (Fin n) ℂ) (I : Set ℝ) (hI : IsOpen I) (hconv : Convex ℝ I)
    (t : ℝ) (ht : t ∈ I) (hv : (v t).Minimal)
    (hP : Summable (inputTerm (v t))) (hQ : Summable (outputTerm (v t)))
    (hA : ∀ s ∈ I, ∀ i j, HasDerivAt (fun u => (v u).A i j)
      (((v s).orbitTangent (X s)).A i j) s)
    (hB : ∀ s ∈ I, ∀ i j, HasDerivAt (fun u => (v u).B i j)
      (((v s).orbitTangent (X s)).B i j) s)
    (hC : ∀ s ∈ I, ∀ i j, HasDerivAt (fun u => (v u).C i j)
      (((v s).orbitTangent (X s)).C i j) s) :
    (∀ i j, HasDerivAt (fun s => inputGramian (v s) i j)
      ((X t * inputGramian (v t) + inputGramian (v t) * (X t)ᴴ) i j) t) ∧
    (∀ i j, HasDerivAt (fun s => outputGramian (v s) i j)
      (-((X t)ᴴ * outputGramian (v t) + outputGramian (v t) * X t) i j) t) := by
  have hH : ∀ᶠ s in 𝓝 t, ∀ k, (v t).markov k = (v s).markov k := by
    filter_upwards [hI.mem_nhds ht] with s hs
    intro k
    exact gauge_markov_constant v X I hconv hA hB hC k t s ht hs
  obtain ⟨g,hgt,hd,he⟩ := local_gauge_curve_of_markov v (X t) t hv hH
    (hA t ht) (hB t ht) (hC t ht)
  constructor
  · intro i j
    apply (inputGramian_gauge_hasDerivAt_at (v t) hP (X t) g t hgt hd i j).congr_of_eventuallyEq
    filter_upwards [he] with s hs
    rw [hs]
  · intro i j
    apply (outputGramian_gauge_hasDerivAt_at (v t) hQ (X t) g t hgt hd i j).congr_of_eventuallyEq
    filter_upwards [he] with s hs
    rw [hs]

end KempfNess.GramianFlow
