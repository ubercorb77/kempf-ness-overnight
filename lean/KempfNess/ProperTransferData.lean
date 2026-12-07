import KempfNess.RationalMarkov

/-! Native rational Laurent coefficients determine strictly-proper transfer matrices. -/

namespace KempfNess

open Matrix
open scoped PowerSeries LaurentSeries

def StrictlyProperInfinity {m p : ℕ} (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) : Prop :=
  ∃ S : Matrix (Fin p) (Fin m) ℂ⟦X⟧,
    H.map rationalInfinityHom = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) •
      S.map (HahnSeries.ofPowerSeries ℤ ℂ)

noncomputable def rationalCoefficientData {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) : ℕ → Matrix (Fin p) (Fin m) ℂ :=
  fun k a b => (rationalInfinityHom (H a b)).coeff ((k + 1 : ℕ) : ℤ)

theorem rationalCoefficientData_of_expansion {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (S : Matrix (Fin p) (Fin m) ℂ⟦X⟧)
    (hS : H.map rationalInfinityHom =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X : ℂ⟦X⟧) •
        S.map (HahnSeries.ofPowerSeries ℤ ℂ)) (k : ℕ) :
    rationalCoefficientData H k = S.map (PowerSeries.coeff ℂ k) := by
  ext a b
  have h := congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M a b) hS
  change rationalInfinityHom (H a b) =
    HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X * HahnSeries.ofPowerSeries ℤ ℂ (S a b) at h
  change (rationalInfinityHom (H a b)).coeff ((k + 1 : ℕ) : ℤ) = _
  rw [h, ← map_mul, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_succ_X_mul]
  rfl

theorem rationalCoefficientData_injective_on_proper {m p : ℕ}
    {H K : Matrix (Fin p) (Fin m) (RatFunc ℂ)}
    (hH : StrictlyProperInfinity H) (hK : StrictlyProperInfinity K)
    (h : rationalCoefficientData H = rationalCoefficientData K) : H = K := by
  obtain ⟨S, hS⟩ := hH
  obtain ⟨T, hT⟩ := hK
  have hST : S = T := by
    ext a b k
    have hk := congrFun h k
    rw [rationalCoefficientData_of_expansion H S hS,
      rationalCoefficientData_of_expansion K T hT] at hk
    exact congrArg (fun M : Matrix (Fin p) (Fin m) ℂ => M a b) hk
  have he : H.map rationalInfinityHom = K.map rationalInfinityHom := by rw [hS, hT, hST]
  ext a b
  exact rationalInfinityHom_injective (congrArg (fun M : Matrix (Fin p) (Fin m) ℂ⸨X⸩ => M a b) he)

namespace Realization

theorem rationalTransfer_strictlyProperInfinity {n m p : ℕ} (v : KempfNess.Realization n m p) :
    StrictlyProperInfinity v.rationalTransfer := ⟨v.markovSeries, rationalTransfer_infinity v⟩

theorem rationalTransfer_coefficientData {n m p : ℕ} (v : KempfNess.Realization n m p) :
    rationalCoefficientData v.rationalTransfer = v.markov := by
  funext k
  rw [rationalCoefficientData_of_expansion v.rationalTransfer v.markovSeries
    (rationalTransfer_infinity v) k, markovSeries_coeff]

theorem rationalTransfer_eq_of_proper_data {n m p : ℕ} (v : KempfNess.Realization n m p)
    (H : Matrix (Fin p) (Fin m) (RatFunc ℂ)) (hH : StrictlyProperInfinity H)
    (h : v.markov = rationalCoefficientData H) : v.rationalTransfer = H := by
  apply rationalCoefficientData_injective_on_proper (rationalTransfer_strictlyProperInfinity v) hH
  rw [rationalTransfer_coefficientData, h]

end Realization
end KempfNess
