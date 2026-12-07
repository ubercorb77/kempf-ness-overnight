import KempfNess.ProfileSmooth
import KempfNess.ReachFrameGauge

/-! The entire fixed-dimension rational-transfer fiber and its exact unitary-orbit relation. -/

namespace KempfNess.Master

open Matrix Realization
open scoped Matrix.Norms.Elementwise ComplexOrder Topology Manifold

abbrev FixedTransferFiber {n m p : ℕ} (v : KempfNess.Realization n m p) :=
  {x : Ambient n m p // v.rationalTransfer = ((coordinateEquiv n m p).symm x).rationalTransfer}

def fiberRealization {n m p : ℕ} {v : KempfNess.Realization n m p}
    (w : FixedTransferFiber v) : KempfNess.Realization n m p :=
  (coordinateEquiv n m p).symm w.val

noncomputable def fiberGauge {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (w : FixedTransferFiber v) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  Classical.choose (existsUnique_gauge_of_rationalTransfer_eq v (fiberRealization w) hv w.property)

theorem fiberGauge_spec {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (w : FixedTransferFiber v) : gauge (fiberGauge v hv w) v = fiberRealization w :=
  (Classical.choose_spec
    (existsUnique_gauge_of_rationalTransfer_eq v (fiberRealization w) hv w.property)).1

noncomputable def fiberOfGauge {n m p : ℕ} (v : KempfNess.Realization n m p)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : FixedTransferFiber v :=
  ⟨(gauge g v).coordinates, (rationalTransfer_gauge v g).symm⟩

theorem fiberGauge_ofGauge {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : fiberGauge v hv (fiberOfGauge v g) = g := by
  exact ((Classical.choose_spec
    (existsUnique_gauge_of_rationalTransfer_eq v (fiberRealization (fiberOfGauge v g)) hv
      (fiberOfGauge v g).property)).2 g rfl).symm

theorem fiberOfGauge_gauge {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (w : FixedTransferFiber v) : fiberOfGauge v (fiberGauge v hv w) = w := by
  apply Subtype.ext
  exact congrArg coordinates (fiberGauge_spec v hv w)

noncomputable def fiberGaugeEquiv {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    FixedTransferFiber v ≃ (Matrix (Fin n) (Fin n) ℂ)ˣ where
  toFun := fiberGauge v hv
  invFun := fiberOfGauge v
  left_inv := fiberOfGauge_gauge v hv
  right_inv := fiberGauge_ofGauge v hv

noncomputable def fiberGram {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (w : FixedTransferFiber v) : PositiveGram n :=
  ⟨⟨(fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ)ᴴ *
    (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ), (gauge_gram_posDef _).isHermitian⟩,
    gauge_gram_posDef _⟩

theorem fiberGram_surjective {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Function.Surjective (fiberGram v hv) := by
  intro G
  obtain ⟨g, _, hg⟩ := exists_gauge_with_gram (G.val : Matrix (Fin n) (Fin n) ℂ) G.property
  refine ⟨fiberOfGauge v g, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  simpa only [fiberGram, fiberGauge_ofGauge] using hg

theorem fiberGram_eq_iff_unitary {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal)
    (w z : FixedTransferFiber v) : fiberGram v hv w = fiberGram v hv z ↔
      ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) ∧
        gauge u (fiberRealization w) = fiberRealization z := by
  constructor
  · intro h
    have hg : (fiberGauge v hv z : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (fiberGauge v hv z : Matrix (Fin n) (Fin n) ℂ) =
        (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (fiberGauge v hv w : Matrix (Fin n) (Fin n) ℂ) :=
      (congrArg (fun G : PositiveGram n => (G.val : Matrix (Fin n) (Fin n) ℂ)) h).symm
    refine ⟨fiberGauge v hv z * (fiberGauge v hv w)⁻¹, unitary_of_same_gram _ _ hg, ?_⟩
    rw [← fiberGauge_spec v hv w, ← gauge_mul, mul_assoc, inv_mul_cancel, mul_one,
      fiberGauge_spec]
  · rintro ⟨u, hu, he⟩
    have he' : gauge (u * fiberGauge v hv w) v = fiberRealization z := by
      rw [gauge_mul, fiberGauge_spec, he]
    have hg : u * fiberGauge v hv w = fiberGauge v hv z :=
      (Classical.choose_spec
        (existsUnique_gauge_of_rationalTransfer_eq v (fiberRealization z) hv z.property)).2 _ he'
    have hquot : fiberGauge v hv z * (fiberGauge v hv w)⁻¹ = u := by
      rw [← hg, mul_assoc, mul_inv_cancel, mul_one]
    have hgram := gram_eq_of_unitary_quotient (fiberGauge v hv z) (fiberGauge v hv w)
      (by simpa only [hquot] using hu)
    apply Subtype.ext
    apply Subtype.ext
    exact hgram.symm

def fiberUnitarySetoid {n m p : ℕ} (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Setoid (FixedTransferFiber v) := Setoid.ker (fiberGram v hv)

noncomputable def fiberUnitaryQuotientEquiv {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) :
    Quotient (fiberUnitarySetoid v hv) ≃ PositiveGram n :=
  Setoid.quotientKerEquivOfSurjective _ (fiberGram_surjective v hv)

theorem fiberUnitaryQuotientEquiv_mk {n m p : ℕ}
    (v : KempfNess.Realization n m p) (hv : v.Minimal) (w : FixedTransferFiber v) :
    fiberUnitaryQuotientEquiv v hv (Quotient.mk (fiberUnitarySetoid v hv) w) = fiberGram v hv w := rfl

end KempfNess.Master
