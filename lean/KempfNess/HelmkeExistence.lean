import KempfNess.CompactFlow
import KempfNess.HelmkeFlow
import KempfNess.MinimalOpen

/-! Every minimal realization has a global forward solution staying in its compact orbit-energy set. -/

namespace KempfNess.HelmkeFlow

open Matrix Realization Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable def invariantSet {n m p : ℕ} (v : Realization n m p) : Set (Ambient n m p) :=
  orbitSet v ∩ {x | energyCoordinates x ≤ v.energy}

theorem invariantSet_compact {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal) :
    IsCompact (invariantSet v) :=
  (energy_sublevel_isCompact n m p v.energy).inter_left (minimal_closed_orbit v hv)

theorem invariantSet_minimal {n m p : ℕ} (v : Realization n m p) (hv : v.Minimal)
    {x : Ambient n m p} (hx : x ∈ invariantSet v) :
    ((coordinateEquiv n m p).symm x).Minimal := by
  rcases hx.1 with ⟨g,rfl⟩
  exact minimal_gauge v hv g

noncomputable def scaledGenerator {n m p : ℕ} (v : Realization n m p) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℂ := by
  classical
  exact if hc : v.Controllable then (a : ℂ) • v.helmkeGenerator hc else 0

theorem scaled_field_tangent {n m p : ℕ} (v : Realization n m p) (a : ℝ)
    (ha : ¬v.Controllable → a = 0) :
    a • field v.coordinates = (v.orbitTangent (scaledGenerator v a)).coordinates := by
  classical
  by_cases hc : v.Controllable
  · rw [scaledGenerator,dif_pos hc,orbitTangent_smul,field_eq v hc]
    ext <;> simp [coordinates,Realization.smul,Complex.real_smul,helmkeField]
  · rw [scaledGenerator,dif_neg hc,ha hc,zero_smul]
    simp [orbitTangent,coordinates]
    rfl

theorem scaled_energy_derivative {n m p : ℕ} (v : ℝ → Realization n m p) (t a : ℝ)
    (hc : (v t).Controllable)
    (hd : HasDerivAt (fun s => (v s).coordinates) (a • field (v t).coordinates) t) :
    HasDerivAt (fun s => (v s).energy) (-2*a*((v t).helmkeField hc).energy) t := by
  have hw : a • field (v t).coordinates = (((v t).helmkeField hc).smul (a : ℂ)).coordinates := by
    rw [field_eq (v t) hc]
    ext <;> simp [coordinates,Realization.smul,Complex.real_smul]
  rw [hw] at hd
  have he := energy_hasDerivAt v (((v t).helmkeField hc).smul (a : ℂ)) t
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.fst i) j)
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.snd.fst i) j)
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.snd.snd i) j)
  rw [Realization.frobenius_smul_left,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,helmkeField,
    orbit_energy_pairing (v t) _ (helmkeGenerator_equation (v t) hc)] at he
  convert he using 1
  unfold helmkeField
  ring

theorem global_solution {n m p : ℕ} (v₀ : Realization n m p) (hv₀ : v₀.Minimal) :
    ∃ v : ℝ → Realization n m p, v 0 = v₀ ∧ IsSolutionOn v (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici 0, (v t).coordinates ∈ invariantSet v₀ := by
  classical
  let U : Set (Ambient n m p) := {x | ((coordinateEquiv n m p).symm x).Controllable}
  obtain ⟨φ,hφpos,hφK,hφU,hφsmooth,hφcompact⟩ := CompactFlow.smooth_cutoff (@field n m p)
    (invariantSet_compact v₀ hv₀) (isOpen_controllable_coordinates n m p)
    (fun x hx => (invariantSet_minimal v₀ hv₀ hx).1)
    (fun x hx => (field_contDiffAt ((coordinateEquiv n m p).symm x) hx).of_le le_top)
  obtain ⟨x,hx0,hx⟩ := CompactFlow.global_solution_of_smooth_compact
    (fun x => φ x • field x) v₀.coordinates hφcompact hφsmooth
  let v : ℝ → Realization n m p := fun t => (coordinateEquiv n m p).symm (x t)
  have hinit : v 0 = v₀ := (coordinateEquiv n m p).injective hx0
  have hnative (t : ℝ) : HasDerivAt (fun s => (v s).coordinates)
      ((v t).orbitTangent (scaledGenerator (v t) (φ (x t)))).coordinates t := by
    have hd := hx t
    change HasDerivAt (fun s => (v s).coordinates) (φ (x t) • field (v t).coordinates) t at hd
    rw [scaled_field_tangent (v t) (φ (x t)) (fun hn => hφU (x t) hn)] at hd
    exact hd
  have hm (t : ℝ) (k : ℕ) : v₀.markov k = (v t).markov k := by
    rw [← hinit]
    exact gauge_markov_constant v (fun t => scaledGenerator (v t) (φ (x t))) Set.univ
      convex_univ
      (fun s _ i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hnative s).fst i) j)
      (fun s _ i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hnative s).snd.fst i) j)
      (fun s _ i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hnative s).snd.snd i) j)
      k 0 t (Set.mem_univ _) (Set.mem_univ _)
  have hmin (t : ℝ) : (v t).Minimal := minimal_of_markov_eq v₀ (v t) hv₀ (hm t)
  have he : Antitone (fun t => (v t).energy) := by
    apply antitone_of_hasDerivAt_nonpos
      (fun t => scaled_energy_derivative v t (φ (x t)) (hmin t).1 (hx t))
    intro t
    have hp := (hφpos (x t)).1
    have hn := energy_nonneg ((v t).helmkeField (hmin t).1)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp) hn
  have hK (t : ℝ) (ht : 0 ≤ t) : (v t).coordinates ∈ invariantSet v₀ := by
    refine ⟨(mem_orbitSet_iff_markov_eq v₀ (v t) hv₀).mpr (hm t),?_⟩
    change (v t).energy ≤ v₀.energy
    rw [← hinit]
    exact he ht
  refine ⟨v,hinit,?_,hK⟩
  intro t ht
  refine ⟨(hmin t).1,?_⟩
  have hd := hx t
  rw [hφK (x t) (hK t ht),one_smul] at hd
  exact hd

end KempfNess.HelmkeFlow
