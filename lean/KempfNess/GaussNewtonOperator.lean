import KempfNess.GaussNewtonPacking

/-!
# The actual packed damped Gauss–Newton operator

The source JVP/VJP composition is complex linear and self-adjoint for the
flat-array pairing. Positive damping gives a strictly positive quadratic
form and a unique normal-equation solution in every finite horizon.
No CG stopping, iteration-cap or operation-count claim is made here.
-/

namespace KempfNess.GaussNewton

open PackedTridiagonal

noncomputable def dot {N : ℕ} (x y : Fin N → ℂ) : ℂ := ∑ i, star (x i) * y i

theorem dot_add_left {N : ℕ} (x y z : Fin N → ℂ) :
    dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_smul_left {N : ℕ} (a : ℂ) (x y : Fin N → ℂ) :
    dot (a • x) y = star a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_star_swap {N : ℕ} (x y : Fin N → ℂ) : star (dot x y) = dot y x := by
  simp [dot, mul_comm]

theorem dot_re_swap {N : ℕ} (x y : Fin N → ℂ) : (dot x y).re = (dot y x).re := by
  have h := congrArg Complex.re (dot_star_swap x y)
  simpa using h

theorem star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re]

theorem dot_self_re {N : ℕ} (x : Fin N → ℂ) :
    (dot x x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dot, Complex.re_sum, star_mul_self_re]

theorem dot_self_nonneg {N : ℕ} (x : Fin N → ℂ) : 0 ≤ (dot x x).re := by
  rw [dot_self_re]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem dot_self_pos {N : ℕ} (x : Fin N → ℂ) (hx : x ≠ 0) : 0 < (dot x x).re := by
  rw [dot_self_re]
  have he : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := he
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
    sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

noncomputable def direction {n : ℕ} (x : Fin (length n) → ℂ) : PackedTridiagonal n :=
  ⟨(unpack x).1, (unpack x).2.1, (unpack x).2.2.1⟩

noncomputable def jv {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (x : Fin (length n) → ℂ) (k : ℕ) : ℂ :=
  d.jvp (direction x) B C (unpack x).2.2.2.1 (unpack x).2.2.2.2 k

noncomputable def sourceAdjoint {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (u : ℕ → ℂ) (K : ℕ) : Fin (length n) → ℂ :=
  let g := PackedGradient.vjp d B C u K
  pack (g.diagonals.parameters g.input g.output)

theorem sourceAdjoint_pairing {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (u : ℕ → ℂ) (K : ℕ) (x : Fin (length n) → ℂ) :
    dot (sourceAdjoint d B C u K) x = ∑ k ∈ Finset.range K, star (u k) * jv d B C x k := by
  have hp := pack_gradient_pairing (PackedGradient.vjp d B C u K)
    (direction x) (unpack x).2.2.2.1 (unpack x).2.2.2.2
  change dot (sourceAdjoint d B C u K) (pack (unpack x)) = _ at hp
  rw [pack_unpack, PackedGradient.vjp_adjoint] at hp
  exact hp

noncomputable def sourceNormal {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (x : Fin (length n) → ℂ) :
    Fin (length n) → ℂ := sourceAdjoint d B C (jv d B C x) K + (lam : ℂ) • x

theorem sourceNormal_pairing {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (x y : Fin (length n) → ℂ) :
    dot (sourceNormal d B C K lam x) y =
      (∑ k ∈ Finset.range K, star (jv d B C x k) * jv d B C y k) +
        (lam : ℂ) * dot x y := by
  simp only [sourceNormal, dot_add_left, dot_smul_left, sourceAdjoint_pairing,
    Complex.star_def, Complex.conj_ofReal]

theorem sourceNormal_quadratic {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (x : Fin (length n) → ℂ) :
    (dot x (sourceNormal d B C K lam x)).re =
      (∑ k ∈ Finset.range K, ‖jv d B C x k‖ ^ 2) + lam * (dot x x).re := by
  rw [dot_re_swap, sourceNormal_pairing, Complex.add_re, Complex.mul_re]
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    star_mul_self_re]

theorem sourceNormal_positive {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (x : Fin (length n) → ℂ) (hx : x ≠ 0) :
    0 < (dot x (sourceNormal d B C K lam x)).re := by
  rw [sourceNormal_quadratic]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => sq_nonneg _)
    (mul_pos hlam (dot_self_pos x hx))

theorem sourceNormal_selfAdjoint {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (x y : Fin (length n) → ℂ) :
    dot (sourceNormal d B C K lam x) y = dot x (sourceNormal d B C K lam y) := by
  rw [← dot_star_swap (sourceNormal d B C K lam y) x,
    sourceNormal_pairing, sourceNormal_pairing]
  simp [star_add, star_mul, mul_comm, dot_star_swap]

theorem unpack_add {n : ℕ} (x y : Fin (length n) → ℂ) :
    unpack (x + y) = unpack x + unpack y := rfl

theorem unpack_smul {n : ℕ} (a : ℂ) (x : Fin (length n) → ℂ) :
    unpack (a • x) = a • unpack x := rfl

theorem jv_eq_jacobian {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (x : Fin (length n) → ℂ) (k : ℕ) :
    jv d B C x k = d.jacobian B C (k + 1) (unpack x) ⟨k, Nat.lt_succ_self k⟩ 0 0 :=
  (jacobian_apply d (direction x) B C (unpack x).2.2.2.1 (unpack x).2.2.2.2
    (k + 1) ⟨k, Nat.lt_succ_self k⟩).symm

theorem jv_add {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (x y : Fin (length n) → ℂ) (k : ℕ) :
    jv d B C (x + y) k = jv d B C x k + jv d B C y k := by
  rw [jv_eq_jacobian, jv_eq_jacobian, jv_eq_jacobian, unpack_add, map_add]
  rfl

theorem jv_smul {n : ℕ} (d : PackedTridiagonal n) (B C : Fin (n + 1) → ℂ)
    (a : ℂ) (x : Fin (length n) → ℂ) (k : ℕ) :
    jv d B C (a • x) k = a * jv d B C x k := by
  rw [jv_eq_jacobian, jv_eq_jacobian, unpack_smul, map_smul]
  rfl

theorem dot_left_ext {N : ℕ} (x y : Fin N → ℂ)
    (h : ∀ z : Fin N → ℂ, dot x z = dot y z) : x = y := by
  funext i
  have hi : star (x i) = star (y i) := by
    simpa [dot, Pi.single_apply, mul_ite] using h (Pi.single i 1)
  simpa using congrArg star hi

theorem sourceNormal_add {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (x y : Fin (length n) → ℂ) :
    sourceNormal d B C K lam (x + y) =
      sourceNormal d B C K lam x + sourceNormal d B C K lam y := by
  apply dot_left_ext
  intro z
  simp only [sourceNormal_pairing, dot_add_left, jv_add, star_add, add_mul,
    Finset.sum_add_distrib, mul_add]
  ring

theorem sourceNormal_smul {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (a : ℂ) (x : Fin (length n) → ℂ) :
    sourceNormal d B C K lam (a • x) = a • sourceNormal d B C K lam x := by
  apply dot_left_ext
  intro y
  simp only [sourceNormal_pairing, dot_smul_left]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [jv_smul, star_mul]
    ring
  · ring

noncomputable def sourceNormalLinear {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) :
    (Fin (length n) → ℂ) →ₗ[ℂ] (Fin (length n) → ℂ) where
  toFun := sourceNormal d B C K lam
  map_add' := sourceNormal_add d B C K lam
  map_smul' := sourceNormal_smul d B C K lam

theorem sourceNormal_bijective {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    Function.Bijective (sourceNormal d B C K lam) := by
  have hi : Function.Injective (sourceNormalLinear d B C K lam) := by
    intro x y h
    by_contra hxy
    have hp := sourceNormal_positive d B C K lam hlam (x - y) (sub_ne_zero.mpr hxy)
    have hz : sourceNormal d B C K lam (x - y) = 0 := by
      change sourceNormalLinear d B C K lam (x - y) = 0
      rw [map_sub, h, sub_self]
    rw [hz] at hp
    simp [dot] at hp
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem sourceNormal_existsUnique_solution {n : ℕ} (d : PackedTridiagonal n)
    (B C : Fin (n + 1) → ℂ) (K : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (rhs : Fin (length n) → ℂ) : ∃! x, sourceNormal d B C K lam x = rhs := by
  have hb := sourceNormal_bijective d B C K lam hlam
  obtain ⟨x, hx⟩ := hb.2 rhs
  exact ⟨x, hx, fun y hy => hb.1 (hy.trans hx.symm)⟩

end KempfNess.GaussNewton
