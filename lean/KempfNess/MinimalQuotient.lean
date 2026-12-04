import KempfNess.FrameNormalization
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The topological quotient of minimal realizations

The quotient is by the actual general linear gauge action on the open minimal
locus with its inherited topology. The projection is open and the quotient
is second countable. Its rational-transfer map is injective; its continuous
Markov map separates points, proving that the quotient is Hausdorff.
-/

namespace KempfNess.Realization

open scoped Matrix.Norms.Elementwise

abbrev MinimalLocus (n m p : ℕ) :=
  {x : Ambient n m p // ((coordinateEquiv n m p).symm x).Minimal}

def minimalRealization {n m p : ℕ} (v : MinimalLocus n m p) :
    KempfNess.Realization n m p := (coordinateEquiv n m p).symm v.val

noncomputable def minimalGaugeAction (n m p : ℕ) :
    MulAction (Matrix (Fin n) (Fin n) ℂ)ˣ (MinimalLocus n m p) where
  smul g v := ⟨(gauge g (minimalRealization v)).coordinates,
    minimal_gauge (minimalRealization v) v.property g⟩
  one_smul v := Subtype.ext (congrArg coordinates (gauge_one (minimalRealization v)))
  mul_smul g h v := Subtype.ext (congrArg coordinates (gauge_mul g h (minimalRealization v)))

attribute [instance] minimalGaugeAction

theorem minimalRealization_smul {n m p : ℕ}
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (v : MinimalLocus n m p) :
    minimalRealization (g • v) = gauge g (minimalRealization v) := rfl

theorem minimalGauge_continuous (n m p : ℕ) :
    ContinuousConstSMul (Matrix (Fin n) (Fin n) ℂ)ˣ (MinimalLocus n m p) := by
  constructor
  intro g
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun v : MinimalLocus n m p =>
    ((g : Matrix (Fin n) (Fin n) ℂ) * v.val.1 * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ),
      (g : Matrix (Fin n) (Fin n) ℂ) * v.val.2.1,
      v.val.2.2 * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)))
  exact ((continuous_const.matrix_mul continuous_subtype_val.fst).matrix_mul
    continuous_const).prodMk
    ((continuous_const.matrix_mul continuous_subtype_val.snd.fst).prodMk
      (continuous_subtype_val.snd.snd.matrix_mul continuous_const))

attribute [instance] minimalGauge_continuous

abbrev TransferQuotient (n m p : ℕ) :=
  Quotient (MulAction.orbitRel (Matrix (Fin n) (Fin n) ℂ)ˣ (MinimalLocus n m p))

def transferQuotientMk {n m p : ℕ} (v : MinimalLocus n m p) : TransferQuotient n m p :=
  Quotient.mk _ v

theorem minimal_orbitRel_iff_transfer_eq {n m p : ℕ} (v w : MinimalLocus n m p) :
    MulAction.orbitRel (Matrix (Fin n) (Fin n) ℂ)ˣ (MinimalLocus n m p) v w ↔
      (minimalRealization v).rationalTransfer = (minimalRealization w).rationalTransfer := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact rationalTransfer_gauge (minimalRealization w) g
  · intro h
    obtain ⟨g, hg, _⟩ := existsUnique_gauge_of_rationalTransfer_eq
      (minimalRealization w) (minimalRealization v) w.property h.symm
    exact ⟨g, Subtype.ext (congrArg coordinates hg)⟩

theorem transferQuotientMk_eq_iff {n m p : ℕ} (v w : MinimalLocus n m p) :
    transferQuotientMk v = transferQuotientMk w ↔
      (minimalRealization v).rationalTransfer = (minimalRealization w).rationalTransfer := by
  exact Quotient.eq.trans (minimal_orbitRel_iff_transfer_eq v w)

theorem transferQuotientMk_surjective (n m p : ℕ) :
    Function.Surjective (@transferQuotientMk n m p) := Quotient.mk_surjective

theorem transferQuotientMk_isOpenQuotientMap (n m p : ℕ) :
    IsOpenQuotientMap (@transferQuotientMk n m p) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem transferQuotient_secondCountable (n m p : ℕ) :
    SecondCountableTopology (TransferQuotient n m p) := by
  letI : SecondCountableTopology (MinimalLocus n m p) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact ContinuousConstSMul.secondCountableTopology

attribute [instance] transferQuotient_secondCountable

noncomputable def quotientTransfer {n m p : ℕ} :
    TransferQuotient n m p → Matrix (Fin p) (Fin m) (RatFunc ℂ) :=
  Quotient.lift (fun v => (minimalRealization v).rationalTransfer)
    (fun v w h => (minimal_orbitRel_iff_transfer_eq v w).mp h)

theorem quotientTransfer_mk {n m p : ℕ} (v : MinimalLocus n m p) :
    quotientTransfer (transferQuotientMk v) = (minimalRealization v).rationalTransfer := rfl

theorem quotientTransfer_injective (n m p : ℕ) :
    Function.Injective (@quotientTransfer n m p) := by
  intro q r
  induction q using Quotient.inductionOn with | _ v =>
    induction r using Quotient.inductionOn with | _ w =>
      exact (transferQuotientMk_eq_iff v w).mpr

noncomputable def quotientMarkov {n m p : ℕ} :
    TransferQuotient n m p → ℕ → Matrix (Fin p) (Fin m) ℂ :=
  Quotient.lift (fun v => (minimalRealization v).markov)
    (fun v w h => funext ((rationalTransfer_eq_iff_markov_eq _ _).mp
      ((minimal_orbitRel_iff_transfer_eq v w).mp h)))

theorem quotientMarkov_mk {n m p : ℕ} (v : MinimalLocus n m p) :
    quotientMarkov (transferQuotientMk v) = (minimalRealization v).markov := rfl

theorem quotientMarkov_injective (n m p : ℕ) :
    Function.Injective (@quotientMarkov n m p) := by
  intro q r
  induction q using Quotient.inductionOn with | _ v =>
    induction r using Quotient.inductionOn with | _ w =>
      intro h
      exact (transferQuotientMk_eq_iff v w).mpr
        ((rationalTransfer_eq_iff_markov_eq _ _).mpr (congrFun h))

theorem quotientMarkov_continuous (n m p : ℕ) :
    Continuous (@quotientMarkov n m p) := by
  apply (transferQuotientMk_isOpenQuotientMap n m p).isQuotientMap.continuous_iff.mpr
  exact continuous_pi (fun k =>
    (continuous_markov_coordinates n m p k).comp continuous_subtype_val)

theorem transferQuotient_t2 (n m p : ℕ) : T2Space (TransferQuotient n m p) :=
  T2Space.of_injective_continuous (quotientMarkov_injective n m p)
    (quotientMarkov_continuous n m p)

attribute [instance] transferQuotient_t2

end KempfNess.Realization
