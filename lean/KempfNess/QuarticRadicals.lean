import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit radicals for arbitrary complex quartics

Cardano gives a cubic root, with a separate vanishing depressed-coefficient
branch. Ferrari then gives a list of four candidates, with a biquadratic
branch when its linear coefficient vanishes. The list contains exactly all
roots, allowing multiplicities. Every candidate belongs to mathlib's radical
extension of any field containing the coefficients. No external solver is used.
-/

namespace KempfNess.Radicals

noncomputable def squareRoot (a : ℂ) : ℂ := a ^ (2⁻¹ : ℂ)

noncomputable def cubeRoot (a : ℂ) : ℂ := a ^ (3⁻¹ : ℂ)

theorem squareRoot_sq (a : ℂ) : squareRoot a ^ 2 = a :=
  Complex.cpow_nat_inv_pow a (by decide : (2 : ℕ) ≠ 0)

theorem cubeRoot_cube (a : ℂ) : cubeRoot a ^ 3 = a :=
  Complex.cpow_nat_inv_pow a (by decide : (3 : ℕ) ≠ 0)

noncomputable def cardanoBase (p q : ℂ) : ℂ :=
  -q / 2 + squareRoot ((q / 2) ^ 2 + (p / 3) ^ 3)

noncomputable def cardanoCube (p q : ℂ) : ℂ := cubeRoot (cardanoBase p q)

theorem cardanoBase_ne_zero (p q : ℂ) (hp : p ≠ 0) : cardanoBase p q ≠ 0 := by
  intro he
  have hs := squareRoot_sq ((q / 2) ^ 2 + (p / 3) ^ 3)
  have hv : squareRoot ((q / 2) ^ 2 + (p / 3) ^ 3) = q / 2 := by
    unfold cardanoBase at he
    linear_combination he
  rw [hv] at hs
  have hp3 : p ^ 3 = 0 := by linear_combination -27 * hs
  exact pow_ne_zero 3 hp hp3

theorem cardanoCube_ne_zero (p q : ℂ) (hp : p ≠ 0) : cardanoCube p q ≠ 0 := by
  intro he
  have hc := cubeRoot_cube (cardanoBase p q)
  change cardanoCube p q ^ 3 = _ at hc
  rw [he, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hc
  exact cardanoBase_ne_zero p q hp hc.symm

theorem cardano_certificate (p q : ℂ) :
    cardanoCube p q ^ 6 + q * cardanoCube p q ^ 3 - (p / 3) ^ 3 = 0 := by
  have hu := cubeRoot_cube (cardanoBase p q)
  change cardanoCube p q ^ 3 = cardanoBase p q at hu
  unfold cardanoBase at hu
  have hs := squareRoot_sq ((q / 2) ^ 2 + (p / 3) ^ 3)
  linear_combination
    (cardanoCube p q ^ 3 + q / 2 + squareRoot ((q / 2) ^ 2 + (p / 3) ^ 3)) * hu + hs

noncomputable def depressedCubicRoot (p q : ℂ) : ℂ :=
  if p = 0 then cubeRoot (-q) else cardanoCube p q - p / (3 * cardanoCube p q)

theorem depressedCubicRoot_equation (p q : ℂ) :
    depressedCubicRoot p q ^ 3 + p * depressedCubicRoot p q + q = 0 := by
  by_cases hp : p = 0
  · simp only [depressedCubicRoot, hp, if_true, zero_mul, add_zero, cubeRoot_cube, neg_add_cancel]
  · rw [depressedCubicRoot, if_neg hp]
    have hu := cardanoCube_ne_zero p q hp
    have hc := cardano_certificate p q
    field_simp [hu]
    linear_combination 81 * cardanoCube p q * hc

noncomputable def cubicRoot (a b c : ℂ) : ℂ :=
  depressedCubicRoot (b - a ^ 2 / 3) (2 * a ^ 3 / 27 - a * b / 3 + c) - a / 3

theorem cubicRoot_equation (a b c : ℂ) :
    cubicRoot a b c ^ 3 + a * cubicRoot a b c ^ 2 + b * cubicRoot a b c + c = 0 := by
  have he := depressedCubicRoot_equation (b - a ^ 2 / 3) (2 * a ^ 3 / 27 - a * b / 3 + c)
  unfold cubicRoot
  linear_combination he


noncomputable def quadraticCandidates (b c : ℂ) : List ℂ :=
  [(-b + squareRoot (b ^ 2 - 4 * c)) / 2, (-b - squareRoot (b ^ 2 - 4 * c)) / 2]

theorem quadratic_factorization (b c y : ℂ) :
    y ^ 2 + b * y + c =
      (y - (-b + squareRoot (b ^ 2 - 4 * c)) / 2) *
      (y - (-b - squareRoot (b ^ 2 - 4 * c)) / 2) := by
  have hs := squareRoot_sq (b ^ 2 - 4 * c)
  linear_combination (1 / 4 : ℂ) * hs

theorem quadratic_iff_mem (b c y : ℂ) :
    y ^ 2 + b * y + c = 0 ↔ y ∈ quadraticCandidates b c := by
  rw [quadratic_factorization, mul_eq_zero]
  simp [quadraticCandidates, sub_eq_zero]

theorem biquadratic_factorization (p r y : ℂ) :
    (y ^ 2 + (p - squareRoot (p ^ 2 - 4 * r)) / 2) *
      (y ^ 2 + (p + squareRoot (p ^ 2 - 4 * r)) / 2) = y ^ 4 + p * y ^ 2 + r := by
  have hs := squareRoot_sq (p ^ 2 - 4 * r)
  linear_combination (-1 / 4 : ℂ) * hs

noncomputable def ferrariResolvent (p q r : ℂ) : ℂ :=
  cubicRoot (2 * p) (p ^ 2 - 4 * r) (-q ^ 2)

theorem ferrariResolvent_equation (p q r : ℂ) :
    ferrariResolvent p q r ^ 3 + 2 * p * ferrariResolvent p q r ^ 2 +
      (p ^ 2 - 4 * r) * ferrariResolvent p q r - q ^ 2 = 0 := by
  simpa only [sub_eq_add_neg] using cubicRoot_equation (2 * p) (p ^ 2 - 4 * r) (-q ^ 2)

theorem ferrariResolvent_ne_zero (p q r : ℂ) (hq : q ≠ 0) : ferrariResolvent p q r ≠ 0 := by
  intro he
  have h := ferrariResolvent_equation p q r
  rw [he] at h
  norm_num at h
  exact hq h

theorem ferrari_squareRoot_ne_zero (p q r : ℂ) (hq : q ≠ 0) :
    squareRoot (ferrariResolvent p q r) ≠ 0 := by
  intro he
  have h := squareRoot_sq (ferrariResolvent p q r)
  rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact ferrariResolvent_ne_zero p q r hq h.symm

theorem ferrari_constant_product (p q r z s : ℂ) (hs : s ^ 2 = z) (hs0 : s ≠ 0)
    (hz : z ^ 3 + 2 * p * z ^ 2 + (p ^ 2 - 4 * r) * z - q ^ 2 = 0) :
    ((p + z - q / s) / 2) * ((p + z + q / s) / 2) = r := by
  field_simp [hs0]
  linear_combination hz + ((p + z) ^ 2 - 4 * r) * hs

theorem ferrari_factorization (p q r z s y : ℂ) (hs : s ^ 2 = z) (hs0 : s ≠ 0)
    (hz : z ^ 3 + 2 * p * z ^ 2 + (p ^ 2 - 4 * r) * z - q ^ 2 = 0) :
    (y ^ 2 + s * y + (p + z - q / s) / 2) *
      (y ^ 2 + (-s) * y + (p + z + q / s) / 2) = y ^ 4 + p * y ^ 2 + q * y + r := by
  let A := (p + z - q / s) / 2
  let B := (p + z + q / s) / 2
  have hsum : A + B = p + z := by dsimp [A, B]; ring
  have hdiff : s * (B - A) = q := by dsimp [A, B]; field_simp [hs0]; ring
  have hprod : A * B = r := ferrari_constant_product p q r z s hs hs0 hz
  change (y ^ 2 + s * y + A) * (y ^ 2 + (-s) * y + B) = _
  calc
    _ = y ^ 4 + (A + B - s ^ 2) * y ^ 2 + s * (B - A) * y + A * B := by ring
    _ = _ := by rw [hsum, hs, hdiff, hprod]; ring

noncomputable def depressedQuarticCandidates (p q r : ℂ) : List ℂ :=
  if q = 0 then
    quadraticCandidates 0 ((p - squareRoot (p ^ 2 - 4 * r)) / 2) ++
      quadraticCandidates 0 ((p + squareRoot (p ^ 2 - 4 * r)) / 2)
  else
    let z := ferrariResolvent p q r
    let s := squareRoot z
    quadraticCandidates s ((p + z - q / s) / 2) ++
      quadraticCandidates (-s) ((p + z + q / s) / 2)

theorem depressedQuartic_iff_mem (p q r y : ℂ) :
    y ^ 4 + p * y ^ 2 + q * y + r = 0 ↔ y ∈ depressedQuarticCandidates p q r := by
  by_cases hq : q = 0
  · rw [depressedQuarticCandidates, if_pos hq, List.mem_append,
      ← quadratic_iff_mem, ← quadratic_iff_mem]
    rw [hq]
    simp only [zero_mul, add_zero]
    rw [← mul_eq_zero, biquadratic_factorization]
  · rw [depressedQuarticCandidates, if_neg hq, List.mem_append,
      ← quadratic_iff_mem, ← quadratic_iff_mem, ← mul_eq_zero,
      ferrari_factorization p q r _ _ y (squareRoot_sq _)
        (ferrari_squareRoot_ne_zero p q r hq) (ferrariResolvent_equation p q r)]



noncomputable def depressedP (a b : ℂ) : ℂ := b - 3 * a ^ 2 / 8

noncomputable def depressedQ (a b c : ℂ) : ℂ := c - a * b / 2 + a ^ 3 / 8

noncomputable def depressedR (a b c d : ℂ) : ℂ :=
  d - a * c / 4 + a ^ 2 * b / 16 - 3 * a ^ 4 / 256

theorem quartic_shift_identity (a b c d x : ℂ) :
    x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d =
      (x + a / 4) ^ 4 + depressedP a b * (x + a / 4) ^ 2 +
        depressedQ a b c * (x + a / 4) + depressedR a b c d := by
  unfold depressedP depressedQ depressedR
  ring

noncomputable def quarticCandidates (a b c d : ℂ) : List ℂ :=
  (depressedQuarticCandidates (depressedP a b) (depressedQ a b c) (depressedR a b c d)).map
    (fun y => y - a / 4)

theorem quartic_iff_mem (a b c d x : ℂ) :
    x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ x ∈ quarticCandidates a b c d := by
  constructor
  · intro hx
    rw [quartic_shift_identity] at hx
    have hm := (depressedQuartic_iff_mem _ _ _ _).mp hx
    exact List.mem_map.mpr ⟨x + a / 4, hm, by ring⟩
  · intro hx
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
    have hz := (depressedQuartic_iff_mem _ _ _ _).mpr hy
    rw [← he, quartic_shift_identity]
    simpa only [sub_add_cancel] using hz

theorem quarticCandidates_length (a b c d : ℂ) : (quarticCandidates a b c d).length = 4 := by
  unfold quarticCandidates depressedQuarticCandidates
  split_ifs <;> simp [quadraticCandidates]

theorem squareRoot_mem (F : Type*) [Field F] [Algebra F ℂ]
    (a : ℂ) (ha : a ∈ solvableByRad F ℂ) : squareRoot a ∈ solvableByRad F ℂ := by
  apply IsSolvableByRad.rad _ 2 (by decide)
  simpa only [squareRoot_sq] using ha

theorem cubeRoot_mem (F : Type*) [Field F] [Algebra F ℂ]
    (a : ℂ) (ha : a ∈ solvableByRad F ℂ) : cubeRoot a ∈ solvableByRad F ℂ := by
  apply IsSolvableByRad.rad _ 3 (by decide)
  simpa only [cubeRoot_cube] using ha

theorem depressedCubicRoot_mem (F : Type*) [Field F] [Algebra F ℂ]
    (p q : ℂ) (hp : p ∈ solvableByRad F ℂ) (hq : q ∈ solvableByRad F ℂ) :
    depressedCubicRoot p q ∈ solvableByRad F ℂ := by
  have h2 := (solvableByRad F ℂ).natCast_mem 2
  have h3 := (solvableByRad F ℂ).natCast_mem 3
  have hbase : cardanoBase p q ∈ solvableByRad F ℂ :=
    add_mem (div_mem (neg_mem hq) h2)
      (squareRoot_mem F _ (add_mem (pow_mem (div_mem hq h2) 2) (pow_mem (div_mem hp h3) 3)))
  have hu : cardanoCube p q ∈ solvableByRad F ℂ := cubeRoot_mem F _ hbase
  unfold depressedCubicRoot
  split_ifs
  · exact cubeRoot_mem F _ (neg_mem hq)
  · exact sub_mem hu (div_mem hp (mul_mem h3 hu))

theorem cubicRoot_mem (F : Type*) [Field F] [Algebra F ℂ]
    (a b c : ℂ) (ha : a ∈ solvableByRad F ℂ) (hb : b ∈ solvableByRad F ℂ)
    (hc : c ∈ solvableByRad F ℂ) : cubicRoot a b c ∈ solvableByRad F ℂ := by
  have h2 := (solvableByRad F ℂ).natCast_mem 2
  have h3 := (solvableByRad F ℂ).natCast_mem 3
  have h27 := (solvableByRad F ℂ).natCast_mem 27
  exact sub_mem (depressedCubicRoot_mem F _ _ (sub_mem hb (div_mem (pow_mem ha 2) h3))
    (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem ha 3)) h27)
      (div_mem (mul_mem ha hb) h3)) hc)) (div_mem ha h3)

theorem quadraticCandidates_mem (F : Type*) [Field F] [Algebra F ℂ]
    (b c x : ℂ) (hb : b ∈ solvableByRad F ℂ) (hc : c ∈ solvableByRad F ℂ)
    (hx : x ∈ quadraticCandidates b c) : x ∈ solvableByRad F ℂ := by
  have h2 := (solvableByRad F ℂ).natCast_mem 2
  have h4 := (solvableByRad F ℂ).natCast_mem 4
  have hs := squareRoot_mem F _ (sub_mem (pow_mem hb 2) (mul_mem h4 hc))
  simp only [quadraticCandidates, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact div_mem (add_mem (neg_mem hb) hs) h2
  · exact div_mem (sub_mem (neg_mem hb) hs) h2

theorem depressedQuarticCandidates_mem (F : Type*) [Field F] [Algebra F ℂ]
    (p q r x : ℂ) (hp : p ∈ solvableByRad F ℂ) (hq : q ∈ solvableByRad F ℂ)
    (hr : r ∈ solvableByRad F ℂ) (hx : x ∈ depressedQuarticCandidates p q r) :
    x ∈ solvableByRad F ℂ := by
  have h2 := (solvableByRad F ℂ).natCast_mem 2
  have h4 := (solvableByRad F ℂ).natCast_mem 4
  unfold depressedQuarticCandidates at hx
  split_ifs at hx with hzero
  · have hs := squareRoot_mem F _ (sub_mem (pow_mem hp 2) (mul_mem h4 hr))
    rcases List.mem_append.mp hx with hx | hx
    · exact quadraticCandidates_mem F _ _ _ (zero_mem _) (div_mem (sub_mem hp hs) h2) hx
    · exact quadraticCandidates_mem F _ _ _ (zero_mem _) (div_mem (add_mem hp hs) h2) hx
  · have hz : ferrariResolvent p q r ∈ solvableByRad F ℂ :=
      cubicRoot_mem F _ _ _ (mul_mem h2 hp) (sub_mem (pow_mem hp 2) (mul_mem h4 hr))
        (neg_mem (pow_mem hq 2))
    have hs := squareRoot_mem F _ hz
    rcases List.mem_append.mp hx with hx | hx
    · exact quadraticCandidates_mem F _ _ _ hs
        (div_mem (sub_mem (add_mem hp hz) (div_mem hq hs)) h2) hx
    · exact quadraticCandidates_mem F _ _ _ (neg_mem hs)
        (div_mem (add_mem (add_mem hp hz) (div_mem hq hs)) h2) hx

theorem quarticCandidates_mem (F : Type*) [Field F] [Algebra F ℂ]
    (a b c d x : ℂ) (ha : a ∈ solvableByRad F ℂ) (hb : b ∈ solvableByRad F ℂ)
    (hc : c ∈ solvableByRad F ℂ) (hd : d ∈ solvableByRad F ℂ)
    (hx : x ∈ quarticCandidates a b c d) : x ∈ solvableByRad F ℂ := by
  have h2 := (solvableByRad F ℂ).natCast_mem 2
  have h3 := (solvableByRad F ℂ).natCast_mem 3
  have h4 := (solvableByRad F ℂ).natCast_mem 4
  have h8 := (solvableByRad F ℂ).natCast_mem 8
  have h16 := (solvableByRad F ℂ).natCast_mem 16
  have h256 := (solvableByRad F ℂ).natCast_mem 256
  have hp : depressedP a b ∈ solvableByRad F ℂ :=
    sub_mem hb (div_mem (mul_mem h3 (pow_mem ha 2)) h8)
  have hq : depressedQ a b c ∈ solvableByRad F ℂ :=
    add_mem (sub_mem hc (div_mem (mul_mem ha hb) h2)) (div_mem (pow_mem ha 3) h8)
  have hr : depressedR a b c d ∈ solvableByRad F ℂ :=
    sub_mem (add_mem (sub_mem hd (div_mem (mul_mem ha hc) h4))
      (div_mem (mul_mem (pow_mem ha 2) hb) h16))
      (div_mem (mul_mem h3 (pow_mem ha 4)) h256)
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
  rw [← he]
  exact sub_mem (depressedQuarticCandidates_mem F _ _ _ y hp hq hr hy) (div_mem ha h4)

end KempfNess.Radicals
