import KempfNess.CirculantSum

/-! The source regular-polygon Laplacian is circulant with its stated full DFT diagonalization. -/

namespace KempfNess.Circulant

open Finset Complex Matrix Module

variable {n : ℕ} [NeZero n]

def reflect (i : ZMod n) : ZMod n ≃ ZMod n where
  toFun j := i-j
  invFun j := i-j
  left_inv j := sub_sub_cancel i j
  right_inv j := sub_sub_cancel i j

theorem sum_reflect (f : ZMod n → ℂ) (i : ZMod n) :
    ∑ j, f (i-j) = ∑ j, f j :=
  Fintype.sum_equiv (reflect i) _ _ (fun _ => rfl)

noncomputable def mode (m i : ZMod n) : ℂ := ZMod.stdAddChar (-(m*i))

noncomputable def fourierBasis (n : ℕ) [NeZero n] :
    Basis (ZMod n) ℂ (ZMod n → ℂ) :=
  (Pi.basisFun ℂ (ZMod n)).map (ZMod.dft (N := n) (E := ℂ))

theorem fourierBasis_apply (m i : ZMod n) : fourierBasis n m i = mode m i := by
  simp [fourierBasis, Basis.map_apply, ZMod.dft_apply, mode, smul_eq_mul, Pi.single_apply]

theorem circulant_mode (w : ZMod n → ℂ) (m i : ZMod n) :
    (circulant w *ᵥ mode m) i =
      (∑ k, w k*ZMod.stdAddChar (m*k))*mode m i := by
  change (∑ j, w (i-j)*mode m j) = _
  have hr : (∑ j, w (i-j)*mode m j) = ∑ k, w k*mode m (i-k) := by
    apply Fintype.sum_equiv (reflect i)
    intro j
    simp [reflect]
  rw [hr,sum_mul]
  apply sum_congr rfl
  intro k _
  have harg : -(m*(i-k)) = m*k+ -(m*i) := by ring
  simp only [mode,harg,AddChar.map_add_eq_mul]
  ring

noncomputable def laplacian (n : ℕ) [NeZero n] (q : ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  (2 : ℂ) • (1+(q*∑ k : ZMod n, weight k) • 1-q • circulant weight)

theorem laplacian_is_circulant (q : ℂ) :
    laplacian n q = circulant ((2 : ℂ) •
      ((Pi.single 0 1 : ZMod n → ℂ)+(q*∑ k : ZMod n, weight k) •
        (Pi.single 0 1 : ZMod n → ℂ)-q • weight)) := by
  simp only [circulant_smul,circulant_sub,circulant_add,circulant_single_one,laplacian]

theorem laplacian_mode (q : ℂ) (m : ZMod n) :
    laplacian n q *ᵥ mode m =
      (2+q*(m.val : ℂ)*((n : ℂ)-(m.val : ℂ))) • mode m := by
  have hs : (∑ k : ZMod n, weight k)-(∑ k, weight k*ZMod.stdAddChar (m*k)) =
      (m.val : ℂ)*((n : ℂ)-(m.val : ℂ))/2 := by
    rw [← symbol_closed m.val (le_of_lt (ZMod.val_lt m))]
    simp only [symbol, mul_sub, mul_one, sum_sub_distrib,ZMod.natCast_zmod_val]
  rw [laplacian,smul_mulVec_assoc,sub_mulVec,add_mulVec,one_mulVec,
    smul_mulVec_assoc,one_mulVec,smul_mulVec_assoc]
  ext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  rw [circulant_mode]
  linear_combination 2*q*mode m i*hs

theorem laplacian_fourierBasis (q : ℂ) (m : ZMod n) :
    laplacian n q *ᵥ fourierBasis n m =
      (2+q*(m.val : ℂ)*((n : ℂ)-(m.val : ℂ))) • fourierBasis n m := by
  have hb : fourierBasis n m = mode m := funext (fourierBasis_apply m)
  rw [hb]
  exact laplacian_mode q m

theorem laplacian_toMatrix (q : ℂ) :
    LinearMap.toMatrix (fourierBasis n) (fourierBasis n) (Matrix.toLin' (laplacian n q)) =
      diagonal (fun m : ZMod n => 2+q*(m.val : ℂ)*((n : ℂ)-(m.val : ℂ))) := by
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.toLin'_apply,laplacian_fourierBasis]
  by_cases hij : i=j <;> simp [hij,eq_comm]

noncomputable def regularPole (center : ℂ) (radius : ℝ) (i : ZMod n) : ℂ :=
  center+(radius : ℂ)*ZMod.stdAddChar i

theorem regularPole_power (center : ℂ) (radius : ℝ) (i : ZMod n) :
    regularPole center radius i =
      center+(radius : ℂ)*(Complex.exp (2*Real.pi*Complex.I/(n : ℂ)))^i.val := by
  have h := (ZMod.stdAddChar (N := n)).map_nsmul_eq_pow i.val (1 : ZMod n)
  simp only [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at h
  have he := ZMod.stdAddChar_coe (N := n) (1 : ℤ)
  norm_num only [Int.cast_one,mul_one] at he
  simp only [regularPole,h,he]

theorem regularPole_injective (center : ℂ) {radius : ℝ} (hr : radius ≠ 0) :
    Function.Injective (regularPole (n := n) center radius) := by
  intro i j hij
  apply ZMod.injective_stdAddChar
  apply mul_left_cancel₀ (show (radius : ℂ) ≠ 0 by exact_mod_cast hr)
  exact add_left_cancel hij

theorem regularPole_distance (center : ℂ) (radius : ℝ) (i j : ZMod n) :
    ‖regularPole center radius i-regularPole center radius j‖^2 =
      radius^2*normSq (1-ZMod.stdAddChar (i-j)) := by
  have hchar := (ZMod.stdAddChar (N := n)).map_add_eq_mul (i-j) j
  rw [sub_add_cancel] at hchar
  have he : regularPole center radius i-regularPole center radius j =
      -(radius : ℂ)*ZMod.stdAddChar j*(1-ZMod.stdAddChar (i-j)) := by
    simp only [regularPole,hchar]
    ring
  rw [← normSq_eq_norm_sq,he,normSq_mul,normSq_mul,normSq_neg,normSq_ofReal,char_normSq]
  ring

noncomputable def sourcePhi (poles : ZMod n → ℂ) (sizes : ZMod n → ℝ) :
    Matrix (ZMod n) (ZMod n) ℂ := fun i j =>
  if i=j then 0 else ((Real.sqrt (sizes i*sizes j)/‖poles i-poles j‖^2 : ℝ) : ℂ)

noncomputable def sourceLhat (poles : ZMod n → ℂ) (sizes : ZMod n → ℝ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  (2 : ℂ) • (1+diagonal (fun i => ∑ j, sourcePhi poles sizes i j)-sourcePhi poles sizes)

theorem regularPhi_eq (center : ℂ) (radius sigma : ℝ) (hs : 0 ≤ sigma) :
    sourcePhi (regularPole (n := n) center radius) (fun _ => sigma) =
      ((sigma/radius^2 : ℝ) : ℂ) • circulant weight := by
  ext i j
  by_cases hij : i=j
  · simp [sourcePhi,hij,circulant_apply,weight_zero]
  · simp only [sourcePhi,if_neg hij,Real.sqrt_mul_self hs,regularPole_distance,
      Matrix.smul_apply,smul_eq_mul,circulant_apply,weight]
    push_cast
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring

theorem regularLhat_eq (center : ℂ) (radius sigma : ℝ) (hs : 0 ≤ sigma) :
    sourceLhat (regularPole (n := n) center radius) (fun _ => sigma) =
      laplacian n ((sigma/radius^2 : ℝ) : ℂ) := by
  rw [sourceLhat,regularPhi_eq center radius sigma hs,laplacian,smul_one_eq_diagonal]
  congr 2
  ext i
  simp only [Matrix.smul_apply,smul_eq_mul,circulant_apply,← mul_sum,sum_reflect]

theorem source_circulant_diagonalization (center : ℂ) {radius sigma : ℝ}
    (hr : 0 < radius) (hs : 0 < sigma) :
    Function.Injective (regularPole (n := n) center radius) ∧
    (∃ w : ZMod n → ℂ,
      sourceLhat (regularPole center radius) (fun _ => sigma) = circulant w) ∧
    LinearMap.toMatrix (fourierBasis n) (fourierBasis n)
      (Matrix.toLin' (sourceLhat (regularPole (n := n) center radius) (fun _ => sigma))) =
      diagonal (fun m : ZMod n =>
        2+((sigma/radius^2 : ℝ) : ℂ)*(m.val : ℂ)*((n : ℂ)-(m.val : ℂ))) := by
  refine ⟨regularPole_injective center (ne_of_gt hr),?_,?_⟩
  · rw [regularLhat_eq center radius sigma (le_of_lt hs)]
    exact ⟨_,laplacian_is_circulant _⟩
  · rw [regularLhat_eq center radius sigma (le_of_lt hs)]
    exact laplacian_toMatrix _

end KempfNess.Circulant
