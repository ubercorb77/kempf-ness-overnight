import KempfNess.PolynomialInvariantParity
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.List.Sym

/-! Complete duplicate-free monomial lists and exact expansions of the even and odd polynomial parts. -/

namespace KempfNess.PolynomialInvariants

open MvPolynomial

theorem symmetric_finRange_complete (n d : ℕ) (s : Sym (Fin n) d) :
    s ∈ (List.finRange n).sym d := by
  have he : ((List.finRange n).sym d).toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, List.toFinset_card_of_nodup ((List.nodup_finRange n).sym d),
      List.length_sym, List.length_finRange, Sym.card_sym_fin_eq_multichoose]
  exact List.mem_toFinset.mp (he.symm ▸ Finset.mem_univ s)

def degreeExponents (n d : ℕ) : List (Fin n →₀ ℕ) :=
  ((List.finRange n).sym d).map (fun s => (Sym.equivNatSum (Fin n) d s).1)

theorem degreeExponents_mem (n d : ℕ) (m : Fin n →₀ ℕ) :
    m ∈ degreeExponents n d ↔ m.degree = d := by
  constructor
  · intro h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    exact (Sym.equivNatSum (Fin n) d s).2
  · intro h
    let a : {m : Fin n →₀ ℕ // m.sum (fun _ => id) = d} := ⟨m, h⟩
    refine List.mem_map.mpr ⟨(Sym.equivNatSum (Fin n) d).symm a,
      symmetric_finRange_complete n d _, ?_⟩
    exact congrArg Subtype.val ((Sym.equivNatSum (Fin n) d).apply_symm_apply a)

theorem degreeExponents_nodup (n d : ℕ) : (degreeExponents n d).Nodup := by
  apply List.Nodup.map _ ((List.nodup_finRange n).sym d)
  intro s t h
  apply (Sym.equivNatSum (Fin n) d).injective
  exact Subtype.ext h

theorem degreeExponents_length (n d : ℕ) :
    (degreeExponents n d).length = Nat.multichoose n d := by
  simp only [degreeExponents, List.length_map, List.length_sym, List.length_finRange]

def quadraticExponents : List (Fin 16 →₀ ℕ) := degreeExponents 16 1 ++ degreeExponents 16 2

def oddExponents : List (Fin 16 →₀ ℕ) := degreeExponents 16 1 ++ degreeExponents 16 3

def evenExponents : List (Fin 16 →₀ ℕ) := degreeExponents 16 2 ++ degreeExponents 16 4

theorem quadraticExponents_mem (m : Fin 16 →₀ ℕ) :
    m ∈ quadraticExponents ↔ m.degree = 1 ∨ m.degree = 2 := by
  simp only [quadraticExponents, List.mem_append, degreeExponents_mem]

theorem oddExponents_mem (m : Fin 16 →₀ ℕ) :
    m ∈ oddExponents ↔ m.degree = 1 ∨ m.degree = 3 := by
  simp only [oddExponents, List.mem_append, degreeExponents_mem]

theorem evenExponents_mem (m : Fin 16 →₀ ℕ) :
    m ∈ evenExponents ↔ m.degree = 2 ∨ m.degree = 4 := by
  simp only [evenExponents, List.mem_append, degreeExponents_mem]

theorem degreeExponents_disjoint (n d e : ℕ) (hde : d ≠ e) :
    List.Disjoint (degreeExponents n d) (degreeExponents n e) := by
  intro m hd he
  exact hde ((degreeExponents_mem n d m).mp hd |>.symm.trans ((degreeExponents_mem n e m).mp he))

theorem quadraticExponents_nodup : quadraticExponents.Nodup :=
  List.Nodup.append (degreeExponents_nodup 16 1) (degreeExponents_nodup 16 2)
    (degreeExponents_disjoint 16 1 2 (by decide))

theorem oddExponents_nodup : oddExponents.Nodup :=
  List.Nodup.append (degreeExponents_nodup 16 1) (degreeExponents_nodup 16 3)
    (degreeExponents_disjoint 16 1 3 (by decide))

theorem evenExponents_nodup : evenExponents.Nodup :=
  List.Nodup.append (degreeExponents_nodup 16 2) (degreeExponents_nodup 16 4)
    (degreeExponents_disjoint 16 2 4 (by decide))

theorem quadraticExponents_length : quadraticExponents.length = 152 := by
  simp only [quadraticExponents, List.length_append, degreeExponents_length]
  norm_num [Nat.multichoose_eq, Nat.choose]

theorem oddExponents_length : oddExponents.length = 832 := by
  simp only [oddExponents, List.length_append, degreeExponents_length]
  norm_num [Nat.multichoose_eq, Nat.choose]

theorem evenExponents_length : evenExponents.length = 4012 := by
  simp only [evenExponents, List.length_append, degreeExponents_length]
  norm_num [Nat.multichoose_eq, Nat.choose]

theorem polynomial_expand_on_list {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (L : List (Fin n →₀ ℕ)) (hL : ∀ m, coeff m p ≠ 0 → m ∈ L) :
    p = ∑ m ∈ L.toFinset, monomial m (coeff m p) := by
  apply p.as_sum.trans
  apply Finset.sum_subset
  · intro m hm
    exact List.mem_toFinset.mpr (hL m (mem_support_iff.mp hm))
  · intro m _ hm
    have hz := notMem_support_iff.mp hm
    rw [hz, monomial_zero]

theorem evenPart_expansion (p : CoordinatePolynomial ℝ) :
    evenPart p = ∑ m ∈ evenExponents.toFinset, monomial m (coeff m p) := by
  rw [polynomial_expand_on_list (evenPart p) evenExponents (by
    intro m hm
    apply (evenExponents_mem m).mpr
    by_contra h
    exact hm (by simp [evenPart_coeff, h]))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [evenPart_coeff, if_pos ((evenExponents_mem m).mp (List.mem_toFinset.mp hm))]

theorem oddPart_expansion (p : CoordinatePolynomial ℝ) :
    oddPart p = ∑ m ∈ oddExponents.toFinset, monomial m (coeff m p) := by
  rw [polynomial_expand_on_list (oddPart p) oddExponents (by
    intro m hm
    apply (oddExponents_mem m).mpr
    by_contra h
    exact hm (by simp [oddPart_coeff, h]))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [oddPart_coeff, if_pos ((oddExponents_mem m).mp (List.mem_toFinset.mp hm))]

end KempfNess.PolynomialInvariants
