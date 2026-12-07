import KempfNess.PolynomialMomentLie
import KempfNess.TransposeGradients
import KempfNess.DenseGradientImplementation

/-! The source first-integral criterion, native gradient correspondence and trajectory conservation. -/

namespace KempfNess.PolynomialInvariants

open Matrix Realization MvPolynomial
open scoped Matrix.Norms.Elementwise

theorem polynomial_eval_contDiff {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ ⊤ (fun x : σ → ℝ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : σ → ℝ => a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (contDiff_apply ℝ ℝ i)

theorem polynomial_eval_fderiv_apply {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (x u : σ → ℝ) :
    fderiv ℝ (fun y => eval y p) x u = ∑ i, eval x (pderiv i p) * u i := by
  have hline : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hn := ((polynomial_eval_contDiff p).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  exact hn.unique (by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    polynomial_line_hasDerivAt_zero p x u)

theorem encoded_gradient_eq (K : ℕ) (target : ℕ → ℂ) (v G : Realization 2 1 1)
    (hG : IsFrobeniusGradient
      (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k)) v G) :
    encode G = fun i => eval (encode v) (pderiv i (lossPolynomial K target)) := by
  have hp := polynomialGradient_isFrobeniusGradient K target (encode v)
  rw [decode_encode] at hp
  rw [hG.unique hp, polynomialGradient, encode_decode]

theorem polynomialGradient_eq_source (K : ℕ) (target : ℕ → ℂ) (v : Realization 2 1 1) :
    polynomialGradient K target (encode v) =
      (DenseMarkov.sourceGradient v (fun k => v.markov k 0 0 - target k) K).smul 2 := by
  have hp := polynomialGradient_isFrobeniusGradient K target (encode v)
  rw [decode_encode] at hp
  exact hp.unique (DenseMarkov.sourceGradient_is_halfGradient v target K)

/-- A pointwise first integral of the actual native Frobenius gradient. -/
def IsPolynomialFirstIntegral (K : ℕ) (target : ℕ → ℂ) (p : CoordinatePolynomial ℝ) : Prop :=
  ∀ (v G : Realization 2 1 1),
    IsFrobeniusGradient (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k)) v G →
    fderiv ℝ (fun x => eval x p) (encode v) (encode G) = 0

theorem firstIntegral_iff_lie_zero (K : ℕ) (target : ℕ → ℂ) (p : CoordinatePolynomial ℝ) :
    IsPolynomialFirstIntegral K target p ↔ liePolynomial p (lossPolynomial K target) = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero, eval_liePolynomial]
    have he := h (decode x) (polynomialGradient K target x)
      (polynomialGradient_isFrobeniusGradient K target x)
    simpa only [polynomial_eval_fderiv_apply, polynomialGradient, encode_decode] using he
  · intro h v G hG
    rw [polynomial_eval_fderiv_apply, encoded_gradient_eq K target v G hG]
    rw [← eval_liePolynomial, h, map_zero]

theorem firstIntegral_constant (K : ℕ) (target : ℕ → ℂ) (p : CoordinatePolynomial ℝ)
    (hp : IsPolynomialFirstIntegral K target p)
    (x : ℝ → Fin 16 → ℝ) (G : ℝ → Realization 2 1 1)
    (I : Set ℝ) (hI : Convex ℝ I)
    (hG : ∀ t ∈ I, IsFrobeniusGradient
      (markovFitLoss K (fun k (_ : Fin 1) (_ : Fin 1) => target k)) (decode (x t)) (G t))
    (hx : ∀ t ∈ I, HasDerivAt x (-encode (G t)) t)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) : eval (x a) p = eval (x b) p := by
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s => eval (x s) p) 0 t := by
    have hz := hp (decode (x t)) (G t) (hG t ht)
    rw [encode_decode] at hz
    have hn := ((polynomial_eval_contDiff p).differentiable (by simp) (x t)).hasFDerivAt.comp_hasDerivAt
      t (hx t ht)
    simpa only [map_neg, hz, neg_zero] using hn
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun _ _ => (show ‖(0 : ℝ)‖ ≤ (0 : ℝ) by simp)) hI ha hb
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))).symm

theorem familyPolynomial_isFirstIntegral (K : ℕ) (target : ℕ → ℂ) (j : Fin 15) :
    IsPolynomialFirstIntegral K target (familyPolynomial j) :=
  (firstIntegral_iff_lie_zero K target _).mpr (familyPolynomial_lie_zero K target j)

end KempfNess.PolynomialInvariants
