import KempfNess.DualBalance
import KempfNess.DualTransfer
import KempfNess.QuotientRiemannianMetric
import Mathlib.Tactic

/-!
# Smooth duality on the actual rational-transfer quotient

Reference notes Corollary 8.7. The map interchanges the input and output dimensions.
-/

namespace KempfNess.Realization

open Matrix
open scoped Topology Manifold Matrix.Norms.Elementwise

noncomputable def dualCoordinatesEquiv (n m p : ℕ) :
    Ambient n m p ≃L[ℝ] Ambient n p m :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (x.1ᴴ, x.2.2ᴴ, x.2.1ᴴ)
    invFun := fun x => (x.1ᴴ, x.2.2ᴴ, x.2.1ᴴ)
    left_inv := fun x => by simp only [Matrix.conjTranspose_conjTranspose]
    right_inv := fun x => by simp only [Matrix.conjTranspose_conjTranspose]
    map_add' := fun x y => by simp [Matrix.conjTranspose_add]
    map_smul' := fun a x => by simp [Matrix.conjTranspose_smul] }

theorem dualCoordinatesEquiv_apply {n m p : ℕ} (v : KempfNess.Realization n m p) :
    dualCoordinatesEquiv n m p v.coordinates = v.dual.coordinates := rfl

theorem dualCoordinatesEquiv_twice {n m p : ℕ} (x : Ambient n m p) :
    dualCoordinatesEquiv n p m (dualCoordinatesEquiv n m p x) = x :=
  (dualCoordinatesEquiv n m p).symm_apply_apply x

theorem dualCoordinatesEquiv_pairing {n m p : ℕ} (x y : Ambient n m p) :
    ambientRealPairing n p m (dualCoordinatesEquiv n m p x) (dualCoordinatesEquiv n m p y) =
      ambientRealPairing n m p x y := by
  let v := (coordinateEquiv n m p).symm x
  let w := (coordinateEquiv n m p).symm y
  change ambientRealPairing n p m v.dual.coordinates w.dual.coordinates =
    ambientRealPairing n m p v.coordinates w.coordinates
  rw [ambientRealPairing_apply, ambientRealPairing_apply, frobenius_dual]
  rfl

theorem orbitAdjoint_dual {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.dual.orbitAdjoint w.dual = -(v.orbitAdjoint w)ᴴ := by
  simp only [orbitAdjoint, dual, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  noncomm_ring

theorem orbitAdjoint_dual_zero_iff {n m p : ℕ} (v w : KempfNess.Realization n m p) :
    v.dual.orbitAdjoint w.dual = 0 ↔ v.orbitAdjoint w = 0 := by
  rw [orbitAdjoint_dual, neg_eq_zero]
  constructor
  · intro h
    have he := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using he
  · intro h
    rw [h, Matrix.conjTranspose_zero]

noncomputable def minimalDual {n m p : ℕ} (v : MinimalLocus n m p) : MinimalLocus n p m :=
  ⟨dualCoordinatesEquiv n m p v.val, (minimal_dual_iff (minimalRealization v)).mpr v.property⟩

theorem minimalRealization_dual {n m p : ℕ} (v : MinimalLocus n m p) :
    minimalRealization (minimalDual v) = (minimalRealization v).dual := rfl

theorem minimalDual_twice {n m p : ℕ} (v : MinimalLocus n m p) :
    minimalDual (minimalDual v) = v :=
  Subtype.ext (dualCoordinatesEquiv_twice v.val)

theorem minimalDual_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, Ambient n m p)) (𝓘(ℝ, Ambient n p m)) ⊤ (@minimalDual n m p) := by
  apply (KempfNess.contMDiff_intoOpen_iff (𝓘(ℝ, Ambient n m p))
    (minimalOpenSet n p m) _).mpr
  exact (dualCoordinatesEquiv n m p).contDiff.contMDiff.comp
    (contMDiff_subtype_val (U := minimalOpenSet n m p))

noncomputable def quotientDual {n m p : ℕ} : TransferQuotient n m p → TransferQuotient n p m :=
  Quotient.lift (fun v => transferQuotientMk (minimalDual v)) (by
    intro v w h
    apply (transferQuotientMk_eq_iff (minimalDual v) (minimalDual w)).mpr
    rw [minimalRealization_dual, minimalRealization_dual, rationalTransfer_dual,
      rationalTransfer_dual, (minimal_orbitRel_iff_transfer_eq v w).mp h])

theorem quotientDual_mk {n m p : ℕ} (v : MinimalLocus n m p) :
    quotientDual (transferQuotientMk v) = transferQuotientMk (minimalDual v) := rfl

theorem quotientDual_twice {n m p : ℕ} (q : TransferQuotient n m p) :
    quotientDual (quotientDual q) = q := by
  induction q using Quotient.inductionOn with
  | _ v =>
    change quotientDual (quotientDual (transferQuotientMk v)) = _
    rw [quotientDual_mk, quotientDual_mk, minimalDual_twice]
    rfl

theorem quotientTransfer_dual {n m p : ℕ} (q : TransferQuotient n m p) :
    quotientTransfer (quotientDual q) = ((quotientTransfer q).map KempfNess.rationalConjugation)ᵀ := by
  induction q using Quotient.inductionOn with
  | _ v => exact rationalTransfer_dual (minimalRealization v)

theorem quotientDual_continuous (n m p : ℕ) : Continuous (@quotientDual n m p) :=
  (((transferQuotientMk_isOpenQuotientMap n p m).continuous).comp
    (minimalDual_contMDiff n m p).continuous).quotient_lift _

noncomputable def quotientDualHomeomorph (n m p : ℕ) :
    TransferQuotient n m p ≃ₜ TransferQuotient n p m where
  toFun := quotientDual
  invFun := quotientDual
  left_inv := quotientDual_twice
  right_inv := quotientDual_twice
  continuous_toFun := quotientDual_continuous n m p
  continuous_invFun := quotientDual_continuous n p m

theorem quotientDual_frame_contMDiff {n m p : ℕ} (c : Fin n → (ℕ × Fin m) →₀ ℂ) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n p m)) ⊤
      (fun q : quotientFrameDomain (p := p) c => quotientDual q.val) := by
  have h := (transferQuotientMk_real_contMDiff n p m).comp
    ((minimalDual_contMDiff n m p).comp (quotientSection_real_contMDiff (p := p) c))
  simpa only [Function.comp_def, ← quotientDual_mk, quotientSection_rightInverse] using h

theorem quotientDual_contMDiff (n m p : ℕ) :
    ContMDiff (𝓘(ℝ, TransferModel n m p)) (𝓘(ℝ, TransferModel n p m)) ⊤
      (@quotientDual n m p) := by
  intro q
  let c := (quotientFramedPoint q).1
  have hq : q ∈ quotientFrameDomain (p := p) c :=
    ⟨(quotientFramedPoint q).2, quotientFramedPoint_spec q⟩
  exact contMDiffAt_subtype_iff.mp ((quotientDual_frame_contMDiff c) ⟨q, hq⟩)

end KempfNess.Realization
