import KempfNess.BrockettPermutation
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Index

/-! A bijection with the determinant-character kernel gives the exact native critical-point count in every dimension. -/

namespace KempfNess.Brockett
open Matrix
open scoped Matrix.Norms.Operator

theorem intUnit_complex_sq (a : ℤˣ) : (a : ℂ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> norm_num

theorem intUnit_complex_ne_zero (a : ℤˣ) : (a : ℂ) ≠ 0 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> norm_num

theorem complex_square_one_intUnit (z : ℂ) (hz : z ^ 2 = 1) :
    ∃ a : ℤˣ, (a : ℂ) = z := by
  rcases sq_eq_one_iff.mp hz with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

theorem complexSignedPermutation_unique {n : ℕ}
    (sigma tau : Equiv.Perm (Fin n)) (s t : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0)
    (h : complexSignedPermutation sigma s = complexSignedPermutation tau t) :
    sigma = tau ∧ s = t := by
  have hp : sigma = tau := by
    apply Equiv.ext
    intro i
    by_contra hn
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i (sigma i)) h
    change (if sigma i = sigma i then s i else 0) =
      (if tau i = sigma i then t i else 0) at hi
    simp [Ne.symm hn] at hi
    exact hs i hi
  refine ⟨hp,?_⟩
  subst tau
  funext i
  have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i (sigma i)) h
  simpa only [complexSignedPermutation, if_pos rfl] using hi

def signedOrientation (n : ℕ) :
    (Equiv.Perm (Fin n) × (Fin n → ℤˣ)) →* ℤˣ where
  toFun p := Equiv.Perm.sign p.1 * ∏ i, p.2 i
  map_one' := by simp
  map_mul' := by
    intro a b
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Pi.mul_apply, Finset.prod_mul_distrib]
    ac_rfl

theorem signedOrientation_cast {n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ℤˣ)) :
    (signedOrientation n p : ℂ) =
      (Equiv.Perm.sign p.1 : ℂ) * ∏ i, (p.2 i : ℂ) := by
  simp [signedOrientation, Units.coe_prod]

theorem signedOrientation_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (signedOrientation n) := by
  intro a
  refine ⟨(1, Function.update (fun _ : Fin n => (1 : ℤˣ)) ⟨0,hn⟩ a),?_⟩
  change Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) *
    (∏ i, Function.update (fun _ : Fin n => (1 : ℤˣ)) ⟨0,hn⟩ a i) = a
  rw [map_one, one_mul, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

theorem signedOrientation_kernel_card_succ (k : ℕ) :
    Nat.card (signedOrientation (k+1)).ker = (k+1).factorial * 2 ^ k := by
  have hr : Nat.card (signedOrientation (k+1)).range = 2 := by
    rw [(signedOrientation (k+1)).range_eq_top_of_surjective
      (signedOrientation_surjective (k+1) (Nat.succ_pos k))]
    simp [Nat.card_eq_fintype_card]
  have h := (signedOrientation (k+1)).ker.card_mul_index
  rw [Subgroup.index_ker, hr] at h
  have hh : Nat.card (signedOrientation (k+1)).ker * 2 = (k+1).factorial * 2^(k+1) := by
    simpa [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_perm] using h
  rw [pow_succ, ← Nat.mul_assoc] at hh
  omega

def UnperturbedCritical {n : ℕ} (u v : Fin n → ℂ) :=
  {E : Matrix (Fin n) (Fin n) ℂ //
    E ∈ Matrix.specialOrthogonalGroup (Fin n) ℂ ∧ IsCritical u v 0 E}

def orientedSignedToCritical {n : ℕ} (u v : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (p : (signedOrientation n).ker) : UnperturbedCritical u v := by
  refine ⟨complexSignedPermutation p.val.1 (fun i => (p.val.2 i : ℂ)),?_⟩
  apply (critical_zero_classification u v hu hv _).mpr
  refine ⟨p.val.1,(fun i => (p.val.2 i : ℂ)),fun i => intUnit_complex_sq _,?_,rfl⟩
  rw [← signedOrientation_cast]
  have hp : signedOrientation n p.val = 1 := p.property
  rw [hp]
  norm_num

theorem orientedSignedToCritical_injective {n : ℕ} (u v : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Function.Injective (orientedSignedToCritical u v hu hv) := by
  intro p q h
  have he := congrArg Subtype.val h
  change complexSignedPermutation p.val.1 (fun i => (p.val.2 i : ℂ)) =
    complexSignedPermutation q.val.1 (fun i => (q.val.2 i : ℂ)) at he
  obtain ⟨hperm,hsgn⟩ := complexSignedPermutation_unique _ _ _ _
    (fun i => intUnit_complex_ne_zero _) he
  apply Subtype.ext
  refine Prod.ext hperm ?_
  funext i
  apply Units.ext
  exact_mod_cast congrFun hsgn i

theorem orientedSignedToCritical_surjective {n : ℕ} (u v : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Function.Surjective (orientedSignedToCritical u v hu hv) := by
  intro E
  obtain ⟨sigma,s,hs,hdet,he⟩ := (critical_zero_classification u v hu hv E.val).mp E.property
  choose a ha using fun i => complex_square_one_intUnit (s i) (hs i)
  have hpa : signedOrientation n (sigma,a) = 1 := by
    have hcast : (signedOrientation n (sigma,a) : ℂ) = (1 : ℂ) := by
      rw [signedOrientation_cast]
      simpa only [ha] using hdet
    rcases Int.units_eq_one_or (signedOrientation n (sigma,a)) with h | h
    · exact h
    · rw [h] at hcast
      norm_num at hcast
  refine ⟨⟨(sigma,a),hpa⟩,?_⟩
  apply Subtype.ext
  change complexSignedPermutation sigma (fun i => (a i : ℂ)) = E.val
  simpa only [ha] using he.symm

noncomputable def unperturbedCriticalEquiv {n : ℕ} (u v : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (signedOrientation n).ker ≃ UnperturbedCritical u v :=
  Equiv.ofBijective (orientedSignedToCritical u v hu hv)
    ⟨orientedSignedToCritical_injective u v hu hv,
      orientedSignedToCritical_surjective u v hu hv⟩

theorem unperturbed_critical_count_succ (k : ℕ) (u v : Fin (k+1) → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Nat.card (UnperturbedCritical u v) = 2 ^ k * (k+1).factorial := by
  rw [← Nat.card_congr (unperturbedCriticalEquiv u v hu hv),
    signedOrientation_kernel_card_succ, Nat.mul_comm]

end KempfNess.Brockett


namespace KempfNess.Brockett

theorem unperturbed_critical_count_zero (u v : Fin 0 → ℂ) :
    Nat.card (UnperturbedCritical u v) = 1 := by
  have hu : Function.Injective u := Function.injective_of_subsingleton u
  have hv : Function.Injective v := Function.injective_of_subsingleton v
  rw [← Nat.card_congr (unperturbedCriticalEquiv u v hu hv)]
  exact Nat.card_unique

theorem unperturbed_critical_count (n : ℕ) (u v : Fin n → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Nat.card (UnperturbedCritical u v) = 2 ^ (n-1) * n.factorial := by
  cases n with
  | zero => simpa using unperturbed_critical_count_zero u v
  | succ k => simpa using unperturbed_critical_count_succ k u v hu hv

end KempfNess.Brockett

