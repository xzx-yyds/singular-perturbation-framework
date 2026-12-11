/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine

/-! # Classical periodic Dirichlet analysis on an interval

This module proves the Fourier inverse, the mixed-jet iteration and limit theorem,
and recovery once the saturated problem has a solution. The proof that the specific
shifted forcing preserves the mixed jets is not included in this checkpoint.
-/ 

namespace M7a1D

open Set Filter Function MeasureTheory
open scoped Topology Interval Real

noncomputable section

/-- The nine continuous mixed jets with space and time orders at most two.
The zeroth jet agrees with the given function, including at the endpoints. -/
structure PeriodicDirichletC22 (D : Domain1D) (T : ℝ) (z : ℝ → ℝ → ℝ) where
  jet : ℕ → ℕ → ℝ → ℝ → ℝ
  val : jet 0 0 = z
  continuous : ∀ j ≤ 2, ∀ m ≤ 2, ContinuousOn (fun p : ℝ × ℝ => jet j m p.1 p.2)
    (D.closed ×ˢ univ)
  space : ∀ j ≤ 2, ∀ m < 2, ∀ x ∈ D.closed, ∀ t,
    HasDerivWithinAt (fun y => jet j m y t) (jet j (m+1) x t) D.closed x
  time : ∀ j < 2, ∀ m ≤ 2, ∀ x ∈ D.closed, ∀ t,
    HasDerivAt (jet j m x) (jet (j+1) m x t) t
  periodic : ∀ x ∈ D.closed, Periodic (z x) T
  boundary : ∀ t, z D.a t = 0 ∧ z D.b t = 0

private theorem continuousOn_space_slice {D : Domain1D} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ)) (t : ℝ) :
    ContinuousOn (fun x => f x t) D.closed :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, trivial⟩)

private theorem continuous_time_slice {D : Domain1D} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ)) {x : ℝ}
    (hx : x ∈ D.closed) : Continuous (f x) :=
  continuousOn_univ.mp <| hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, trivial⟩)

private def PeriodicDirichletC22.spaceSlice {D T z} (J : PeriodicDirichletC22 D T z)
    {j : ℕ} (hj : j ≤ 2) (t : ℝ) : StrongSpaceC2On D (fun x => J.jet j 0 x t) where
  fx x := J.jet j 1 x t
  fxx x := J.jet j 2 x t
  deriv x hx := J.space j hj 0 (by decide) x hx t
  deriv2 x hx := J.space j hj 1 (by decide) x hx t
  continuous_fxx := continuousOn_space_slice (J.continuous j hj 2 le_rfl) t

private def PeriodicDirichletC22.toClassical {D T z} (J : PeriodicDirichletC22 D T z) :
    ParabolicC21PeriodicOn D T z where
  ux := J.jet 0 1
  uxx := J.jet 0 2
  ut := J.jet 1 0
  periodic := J.periodic
  continuous := J.val ▸ J.continuous 0 (by decide) 0 (by decide)
  continuous_ux := J.continuous 0 (by decide) 1 (by decide)
  continuous_uxx := J.continuous 0 (by decide) 2 le_rfl
  continuous_ut := J.continuous 1 (by decide) 0 (by decide)
  space1 x hx t := (J.space 0 (by decide) 0 (by decide) x hx t).congr
    (fun y _ => (congrFun (congrFun J.val y) t).symm) (congrFun (congrFun J.val x) t).symm
  space2 x hx t := J.space 0 (by decide) 1 (by decide) x hx t
  time x hx t := (J.time 0 (by decide) 0 (by decide) x hx t).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (congrFun (congrFun J.val x) s).symm)

private theorem frequency_summable (D : Domain1D) :
    Summable (fun k : ℕ => (dirichletFrequency D k ^ 2)⁻¹) := by
  have h := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective
    (i := Nat.succ) Nat.succ_injective
  convert h.mul_left ((D.length / π) ^ 2) using 1
  ext k
  simp only [dirichletFrequency, Function.comp_apply, Nat.cast_succ]
  field_simp [Real.pi_ne_zero, D.length_pos.ne', show (k : ℝ) + 1 ≠ 0 by positivity]

private def oddInterval (D : Domain1D) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then -h (D.a - y) else h (D.a + y)

private theorem oddInterval_nonneg {D : Domain1D} {h : ℝ → ℝ} (ha : h D.a = 0) {y : ℝ}
    (hy : 0 ≤ y) : oddInterval D h y = h (D.a + y) := by
  rcases eq_or_lt_of_le hy with rfl | hy
  · simp [oddInterval, ha]
  · simp [oddInterval, hy.not_ge]

private theorem oddInterval_neg {D : Domain1D} {h : ℝ → ℝ}
    {y : ℝ} (hy : 0 ≤ y) : oddInterval D h (-y) = -h (D.a + y) := by
  simp [oddInterval, neg_nonpos.mpr hy]

private theorem oddInterval_continuousOn {D : Domain1D} {h : ℝ → ℝ}
    (hc : ContinuousOn h D.closed) (ha : h D.a = 0) :
    ContinuousOn (oddInterval D h) (Icc (-D.length) D.length) := by
  change ContinuousOn ((Iic (0 : ℝ)).piecewise (fun y => -h (D.a-y)) (fun y => h (D.a+y))) _
  apply ContinuousOn.piecewise
  · rw [frontier_Iic]
    rintro y hy
    have he : y = 0 := hy.2
    subst y
    simp [ha]
  · rw [isClosed_Iic.closure_eq]
    apply (hc.comp (continuous_const.sub continuous_id).continuousOn ?_).neg
    rintro y ⟨⟨hy₁, _⟩, hy₂⟩
    change y ≤ 0 at hy₂
    change D.a - y ∈ Icc D.a D.b
    exact ⟨by linarith, by linarith [show D.length = D.b-D.a from rfl]⟩
  · rw [compl_Iic, closure_Ioi]
    apply hc.comp (continuous_const.add continuous_id).continuousOn
    rintro y ⟨⟨_, hy₁⟩, hy₂⟩
    change 0 ≤ y at hy₂
    change D.a + y ∈ Icc D.a D.b
    exact ⟨by linarith, by linarith [show D.length = D.b-D.a from rfl]⟩

private theorem fourier_exp_sin (D : Domain1D) (n : ℤ) (y : ℝ) :
    fourier n (y : AddCircle (2 * D.length)) =
      Complex.exp ((↑((n : ℝ) * π / D.length * y) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  push_cast
  field_simp [D.length_pos.ne']

private theorem sine_integral_translate (D : Domain1D) (h : ℝ → ℝ) (ν : ℝ) :
    (∫ y in 0..D.length, h (D.a + y) * Real.sin (ν * y)) =
      ∫ x in D.a..D.b, h x * Real.sin (ν * (x-D.a)) := by
  let f := fun x => h x * Real.sin (ν * (x-D.a))
  have he : (fun y => h (D.a + y) * Real.sin (ν * y)) = fun y => f (y + D.a) := by
    ext y
    simp [f, add_comm D.a y]
  rw [he, intervalIntegral.integral_comp_add_right]
  simp [Domain1D.length, f]

/-- The Fourier coefficients of the periodic odd extension, in the real sine normalization. -/
private theorem odd_fourier_coeff {D : Domain1D} {h : ℝ → ℝ}
    (hc : ContinuousOn h D.closed) (ha : h D.a = 0) (hb : h D.b = 0)
    (n : ℤ) :
    let L := D.length
    letI : Fact (0 < 2 * L) := ⟨by positivity [D.length_pos]⟩
    let F : AddCircle (2 * L) → ℂ :=
      AddCircle.liftIco (2 * L) (-L) (fun y => (oddInterval D h y : ℂ))
    fourierCoeff F n = -Complex.I *
      (↑((∫ x in D.a..D.b, h x * Real.sin ((n : ℝ) * π / L * (x - D.a))) / L) : ℂ) := by
  dsimp only
  let L := D.length
  let E := fun y : ℝ => (oddInterval D h y : ℂ)
  have hL : 0 < L := D.length_pos
  let _ : Fact (0 < 2 * L) := ⟨by positivity⟩
  let F : AddCircle (2 * L) → ℂ := AddCircle.liftIco (2 * L) (-L) E
  have he : -L + 2 * L = L := by ring
  have he0 : E (-L) = E L := by
    dsimp [E]
    rw [oddInterval_neg hL.le, oddInterval_nonneg ha hL.le,
      show D.a + L = D.b by simp [L, Domain1D.length], hb]
    simp
  have hce : ContinuousOn E (Icc (-L) L) :=
    Complex.continuous_ofReal.comp_continuousOn (oddInterval_continuousOn hc ha)
  have hF (y : ℝ) (hy : y ∈ Icc (-L) L) : F y = E y := by
    rcases eq_or_lt_of_le hy.2 with rfl | hy₂
    · have hcoe : (↑L : AddCircle (2 * L)) = ↑(-L) := by
        exact (congrArg (fun x : ℝ => (x : AddCircle (2 * L))) he).symm.trans
          (AddCircle.coe_add_period (2 * L) (-L))
      rw [hcoe]
      rw [show F (↑(-L) : AddCircle (2 * L)) = E (-L) from
        AddCircle.liftIco_coe_apply (by rw [he]; exact ⟨le_rfl, by linarith⟩), he0]
    · exact AddCircle.liftIco_coe_apply (by rw [he]; exact ⟨hy.1, hy₂⟩)
  let G := fun y : ℝ => fourier (-n) (y : AddCircle (2 * L)) * E y
  have hG : ContinuousOn G (Icc (-L) L) := by
    apply ContinuousOn.mul _ hce
    exact ((map_continuous (fourier (-n) (T := 2 * L))).comp
      (AddCircle.continuous_mk' (2 * L))).continuousOn
  change fourierCoeff F n = _
  rw [fourierCoeff_eq_intervalIntegral F n (-L), he]
  have hsplit : (∫ y in -L..L, fourier (-n) (y : AddCircle (2 * L)) • F y) =
      ∫ y in 0..L, (G (-y) + G y) := by
    have hn : IntervalIntegrable G volume (-L) 0 :=
      (hG.mono (show uIcc (-L) 0 ⊆ Icc (-L) L by
        rw [uIcc_of_le (neg_nonpos.mpr hL.le)]; exact Icc_subset_Icc_right hL.le)).intervalIntegrable
    have hp : IntervalIntegrable G volume 0 L :=
      (hG.mono (show uIcc 0 L ⊆ Icc (-L) L by
        rw [uIcc_of_le hL.le]; exact Icc_subset_Icc_left (neg_nonpos.mpr hL.le))).intervalIntegrable
    have hneg : IntervalIntegrable (fun y => G (-y)) volume 0 L :=
      ((hG.comp continuous_neg.continuousOn (by
        intro y hy
        rw [uIcc_of_le hL.le] at hy
        exact ⟨neg_le_neg hy.2, (neg_nonpos.mpr hy.1).trans hL.le⟩))).intervalIntegrable
    calc
      _ = ∫ y in -L..L, G y := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by linarith : -L ≤ L)] at hy
        change fourier (-n) (y : AddCircle (2 * L)) • F y = _
        rw [smul_eq_mul, hF y hy]
      _ = (∫ y in -L..0, G y) + ∫ y in 0..L, G y :=
        (intervalIntegral.integral_add_adjacent_intervals hn hp).symm
      _ = _ := by
        rw [intervalIntegral.integral_add hneg hp, intervalIntegral.integral_comp_neg, neg_zero]
  rw [hsplit]
  let ν : ℝ := (n : ℝ) * π / L
  have hsin : (∫ y in 0..L, G (-y) + G y) = (-2 * Complex.I) *
      ∫ y in 0..L, (↑(h (D.a+y) * Real.sin (ν*y)) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 : 0 ≤ y := (uIcc_of_le hL.le ▸ hy).1
    dsimp only [G, E]
    rw [oddInterval_neg hy0, oddInterval_nonneg ha hy0, fourier_exp_sin, fourier_exp_sin]
    simp only [Int.cast_neg, neg_mul, neg_div, mul_neg, neg_neg]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_neg, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_mul]
    dsimp [ν, L]
    simp only [Complex.ofReal_sin]
    ring
  rw [hsin, intervalIntegral.integral_ofReal, sine_integral_translate]
  let c : ℝ := ∫ x in D.a..D.b, h x * Real.sin (ν * (x-D.a))
  change ((1 / (2 * L) : ℝ) : ℂ) * ((-2 * Complex.I) * (c : ℂ)) =
    -Complex.I * (↑(c / L) : ℂ)
  push_cast
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp [hL']

/-- The absolutely convergent Dirichlet sine series reconstructs every zero-trace spatial jet. -/
theorem hasSum_dirichletSine {D : Domain1D} {h : ℝ → ℝ}
    (J : StrongSpaceC2On D h) (ha : h D.a = 0) (hb : h D.b = 0) {x : ℝ} (hx : x ∈ D.closed) :
    HasSum (fun k => dirichletSineCoefficient D (fun y (_ : ℝ) => h y) k 0 * dirichletSine D k x)
      (h x) := by
  let L := D.length
  have hL : 0 < L := D.length_pos
  let _ : Fact (0 < 2 * L) := ⟨by positivity⟩
  let E := fun y : ℝ => (oddInterval D h y : ℂ)
  have he : -L + 2 * L = L := by ring
  have hax : D.a + L = D.b := by simp [L, Domain1D.length]
  have he0 : E (-L) = E L := by
    dsimp [E]
    rw [oddInterval_neg hL.le, oddInterval_nonneg ha hL.le, hax, hb]
    simp
  let F : C(AddCircle (2 * L), ℂ) :=
    ⟨AddCircle.liftIco (2 * L) (-L) E, AddCircle.liftIco_continuous (he.symm ▸ he0)
      (he.symm ▸ Complex.continuous_ofReal.comp_continuousOn (oddInterval_continuousOn J.continuousOn ha))⟩
  let c : ℕ → ℝ := fun k => dirichletSineCoefficient D (fun y (_ : ℝ) => h y) k 0
  let ω := dirichletFrequency D
  have hcoeff (n : ℤ) := odd_fourier_coeff J.continuousOn ha hb n
  have hzero : fourierCoeff F 0 = 0 := by
    change fourierCoeff (AddCircle.liftIco (2 * L) (-L) E) 0 = 0
    rw [hcoeff 0]; simp
  have hplus (k : ℕ) : fourierCoeff F ((k : ℤ) + 1) = -Complex.I * (c k / 2) := by
    change fourierCoeff (AddCircle.liftIco (2 * L) (-L) E) ((k : ℤ) + 1) = _
    rw [hcoeff]; push_cast
    change -Complex.I * ((↑(∫ y in D.a..D.b, h y * dirichletSine D k y) : ℂ) / (L : ℂ)) = _
    dsimp [c, dirichletSineCoefficient, L]
    push_cast
    ring
  have hminus (k : ℕ) : fourierCoeff F (-((k : ℤ) + 1)) = Complex.I * (c k / 2) := by
    change fourierCoeff (AddCircle.liftIco (2 * L) (-L) E) (-((k : ℤ) + 1)) = _
    rw [hcoeff]; simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      neg_mul, neg_div, Real.sin_neg, mul_neg, intervalIntegral.integral_neg, Complex.ofReal_div,
      Complex.ofReal_neg]
    change - -(Complex.I * ((↑(∫ y in D.a..D.b, h y * dirichletSine D k y) : ℂ) / (L : ℂ))) = _
    dsimp [c, dirichletSineCoefficient, L]
    push_cast
    ring
  obtain ⟨H, hH⟩ := (show IsCompact D.closed from isCompact_Icc).exists_bound_of_continuousOn J.continuous_fxx
  have hc : Summable c := by
    apply ((frequency_summable D).mul_left (2 * H)).of_norm_bounded
    intro k
    simpa [c, Real.norm_eq_abs, div_eq_mul_inv] using dirichletSineCoefficient_abs_le
      (h := fun y (_ : ℝ) => h y) (t := 0) J ha hb (fun y hy => by simpa using hH y hy) k
  have hp : Summable (fun k : ℕ => fourierCoeff F ((k : ℤ) + 1)) := by
    simpa only [hplus, Complex.ofRealCLM_apply, Function.comp_apply] using ((Complex.ofRealCLM.summable hc).div_const (2 : ℂ)).mul_left (-Complex.I)
  have hn : Summable (fun k : ℕ => fourierCoeff F (-((k : ℤ) + 1))) := by
    simpa only [hminus, Complex.ofRealCLM_apply, Function.comp_apply] using ((Complex.ofRealCLM.summable hc).div_const (2 : ℂ)).mul_left Complex.I
  have hs : Summable (fourierCoeff F) := by
    apply Summable.of_nat_of_neg_add_one _ hn
    exact (summable_nat_add_iff (f := fun k : ℕ => fourierCoeff F k) 1).mp hp
  let y : ℝ := x - D.a
  have hy : y ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.1, sub_le_sub_right hx.2 _⟩
  have hf : F (y : AddCircle (2 * L)) = (h x : ℂ) := by
    rcases eq_or_lt_of_le hy.2 with hyL | hyL
    · have hcoe : (y : AddCircle (2 * L)) = ↑(-L) :=
        (congrArg (fun s : ℝ => (s : AddCircle (2 * L))) (hyL.trans he.symm)).trans
          (AddCircle.coe_add_period (2 * L) (-L))
      rw [hcoe]
      change AddCircle.liftIco (2 * L) (-L) E (↑(-L)) = _
      rw [AddCircle.liftIco_coe_apply (by rw [he]; exact ⟨le_rfl, by linarith⟩), he0]
      dsimp [E]
      have hxb : x = D.b := by linarith [hyL, hax, show y = x-D.a from rfl]
      rw [oddInterval_nonneg ha hL.le, hax, hxb]
    · change AddCircle.liftIco (2 * L) (-L) E (↑y) = _
      rw [AddCircle.liftIco_coe_apply (by rw [he]; exact ⟨by linarith [hy.1], hyL⟩)]
      dsimp [E]
      rw [oddInterval_nonneg ha hy.1, show D.a + y = x by dsimp [y]; ring]
  let U := fun n : ℤ => fourierCoeff F n * fourier n (y : AddCircle (2 * L))
  have hU : HasSum U (h x : ℂ) := by
    simpa only [U, smul_eq_mul, hf] using has_pointwise_sum_fourier_series_of_summable hs
      (y : AddCircle (2 * L))
  have hU0 : U 0 = 0 := by simp [U, hzero]
  have hu : HasSum (fun k : ℕ => U ((k : ℤ)+1) + U (-((k : ℤ)+1))) (h x : ℂ) := by
    have hl : Summable (fun k : ℕ => U k) :=
      hU.summable.comp_injective (i := fun k : ℕ => (k : ℤ)) Nat.cast_injective
    have hr : Summable (fun k : ℕ => U (-((k : ℤ)+1))) :=
      hU.summable.comp_injective (i := fun k : ℕ => -((k : ℤ)+1)) (by
        intro i j hij
        exact Nat.cast_injective (add_right_cancel (neg_injective hij : (i : ℤ) + 1 = (j : ℤ) + 1)))
    have heq : ∑' n : ℤ, U n = (∑' k : ℕ, U ((k : ℤ)+1)) + ∑' k : ℕ, U (-((k : ℤ)+1)) := by
      rw [tsum_of_nat_of_neg_add_one hl hr, hl.tsum_eq_zero_add]
      simp only [Nat.cast_zero, hU0, zero_add, Nat.cast_succ]
    rw [← hU.tsum_eq, heq]
    exact (((summable_nat_add_iff (f := fun k : ℕ => U k) 1).mpr hl).hasSum.add hr.hasSum)
  have hpairs (k : ℕ) : U ((k : ℤ)+1) + U (-((k : ℤ)+1)) = (↑(c k * dirichletSine D k x) : ℂ) := by
    dsimp only [U]
    rw [hplus, hminus, fourier_exp_sin, fourier_exp_sin]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_mul, neg_div,
      Complex.ofReal_neg]
    change -(Complex.I * (c k / 2) * Complex.exp ((↑(ω k * y) : ℂ) * Complex.I)) +
      Complex.I * (c k / 2) * Complex.exp (-((↑(ω k * y) : ℂ) * Complex.I)) = _
    rw [← neg_mul (↑(ω k * y) : ℂ) Complex.I, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, dirichletSine]
    change _ = (c k : ℂ) * (↑(Real.sin (ω k * y)) : ℂ)
    rw [Complex.ofReal_sin, Complex.ofReal_mul]
    linear_combination -(c k : ℂ) * Complex.sin ((ω k : ℂ) * y) * Complex.I_sq
  simpa only [c, hpairs, Complex.reCLM_apply, Complex.ofReal_re, Function.comp_apply] using
    Complex.reCLM.hasSum hu

private theorem periodic_strip_bound {D : Domain1D} {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ))
    (hp : ∀ x ∈ D.closed, Periodic (f x) T) : ∃ C ≥ 0, ∀ x ∈ D.closed, ∀ t, |f x t| ≤ C := by
  have hK : IsCompact (D.closed ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono_right (subset_univ _)))
  refine ⟨max C 0, le_max_right _ _, fun x hx t => ?_⟩
  obtain ⟨r, hr, he⟩ := (hp x hx).exists_mem_Ico₀ hT t
  rw [he, ← Real.norm_eq_abs]
  exact (hC (x,r) ⟨hx, Ico_subset_Icc_self hr⟩).trans (le_max_left _ _)

private theorem periodic_of_time_derivative {T : ℝ} {f g : ℝ → ℝ}
    (hp : Periodic f T) (hd : ∀ t, HasDerivAt f (g t) t) : Periodic g T := by
  intro t
  have h := (hd (t+T)).comp t ((hasDerivAt_id t).add_const T)
  rw [mul_one] at h
  have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun s => (hp s).symm)
  exact h'.unique (hd t)

private theorem zero_of_time_derivative {f g : ℝ → ℝ}
    (hf : ∀ t, f t = 0) (hd : ∀ t, HasDerivAt f (g t) t) : ∀ t, g t = 0 := by
  intro t
  exact (hd t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hf))

private theorem integral_time_derivative {a b t : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ∀ τ, ContinuousOn (f τ) [[a,b]]) (hg : ContinuousOn (g t) [[a,b]])
    {C : ℝ} (hC : ∀ s ∈ [[a,b]], ∀ τ, ‖g τ s‖ ≤ C)
    (hd : ∀ s ∈ [[a,b]], ∀ τ, HasDerivAt (fun v => f v s) (g τ s) τ) :
    HasDerivAt (fun τ => ∫ s in a..b, f τ s) (∫ s in a..b, g t s) t := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (s := univ) (bound := fun _ => C) univ_mem ?_
    ((hf t).intervalIntegrable) ?_ (Eventually.of_forall ?_) (intervalIntegrable_const) (Eventually.of_forall ?_)).2
  · exact Eventually.of_forall fun τ => (hf τ).aestronglyMeasurable measurableSet_uIcc |>.mono_set uIoc_subset_uIcc
  · exact hg.aestronglyMeasurable measurableSet_uIcc |>.mono_set uIoc_subset_uIcc
  · exact fun s hs τ _ => hC s (uIoc_subset_uIcc hs) τ
  · exact fun s hs τ _ => hd s (uIoc_subset_uIcc hs) τ

private theorem sine_coefficient_derivative {D : Domain1D} {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (D.closed ×ˢ univ))
    {C : ℝ} (hC : ∀ x ∈ D.closed, ∀ t, |g x t| ≤ C)
    (hd : ∀ x ∈ D.closed, ∀ t, HasDerivAt (f x) (g x t) t) (k : ℕ) (t : ℝ) :
    HasDerivAt (dirichletSineCoefficient D f k) (dirichletSineCoefficient D g k t) t := by
  have hs : Continuous (dirichletSine D k) := by unfold dirichletSine; fun_prop
  have hab : [[D.a,D.b]] = D.closed := uIcc_of_le D.hab.le
  have H := integral_time_derivative (a := D.a) (b := D.b) (t := t) (C := C)
    (f := fun τ x => f x τ * dirichletSine D k x) (g := fun τ x => g x τ * dirichletSine D k x)
    (fun τ => hab.symm ▸ (continuousOn_space_slice hf τ).mul hs.continuousOn)
    (hab.symm ▸ (continuousOn_space_slice hg t).mul hs.continuousOn)
    (fun x hx τ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
        (by simpa using hC x (hab ▸ hx) τ))
    (fun x hx τ => (hd x (hab ▸ hx) τ).mul_const _)
  exact H.const_mul (2 / D.length)

private theorem sine_coefficient_periodic {D : Domain1D} {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hp : ∀ x ∈ D.closed, Periodic (f x) T) (k : ℕ) : Periodic (dirichletSineCoefficient D f k) T := by
  intro t
  unfold dirichletSineCoefficient
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le D.hab.le] at hx
  exact congrArg (· * dirichletSine D k x) (hp x hx t)

private theorem resolvent_time_derivative {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {f g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ t, |g t| ≤ C)
    (hd : ∀ t, HasDerivAt f (g t) t) (t : ℝ) :
    HasDerivAt (periodicScalarResolvent μ T f) (periodicScalarResolvent μ T g t) t := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have H := integral_time_derivative (a := 0) (b := T) (t := t) (C := C)
    (f := fun τ s => Real.exp (-μ*s) * f (τ-s)) (g := fun τ s => Real.exp (-μ*s) * g (τ-s))
    (fun τ => ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-μ*s))).mul
      (hf.comp (continuous_const.sub continuous_id))).continuousOn)
    (((by fun_prop : Continuous (fun s : ℝ => Real.exp (-μ*s))).mul
      (hg.comp (continuous_const.sub continuous_id))).continuousOn)
    (fun s hs τ => by
      rw [uIcc_of_le hT.le] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-μ*s) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hs.1)
      exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by simpa using hC (τ-s)))
    (fun s _ τ => by
      have hd' := (hd (τ-s)).comp τ ((hasDerivAt_id τ).sub_const s)
      rw [mul_one] at hd'
      exact hd'.const_mul _)
  rw [periodicScalarResolvent_eq μ T g t]
  exact (H.div_const (1 - Real.exp (-μ*T))).congr_of_eventuallyEq
    (Eventually.of_forall (periodicScalarResolvent_eq μ T f))

private theorem sine_coefficient_continuous {D : Domain1D} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ))
    {C : ℝ} (hC : ∀ x ∈ D.closed, ∀ t, |f x t| ≤ C) (k : ℕ) :
    Continuous (dirichletSineCoefficient D f k) := by
  have hs : Continuous (dirichletSine D k) := by unfold dirichletSine; fun_prop
  have hab : [[D.a,D.b]] = D.closed := uIcc_of_le D.hab.le
  have H := intervalIntegral.continuous_of_dominated_interval (μ := volume) (a := D.a) (b := D.b)
    (F := fun t x => f x t * dirichletSine D k x) (bound := fun _ => C)
    (fun t => ((hab.symm ▸ (continuousOn_space_slice hf t).mul hs.continuousOn :
      ContinuousOn _ [[D.a,D.b]])).aestronglyMeasurable measurableSet_uIcc |>.mono_set uIoc_subset_uIcc)
    (fun t => Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
        (by simpa using hC x (hab ▸ uIoc_subset_uIcc hx) t))
    intervalIntegrable_const
    (Eventually.of_forall fun x hx => (continuous_time_slice hf (hab ▸ uIoc_subset_uIcc hx)).mul continuous_const)
  exact H.const_mul (2 / D.length)

private theorem PeriodicDirichletC22.periodic_jet {D T f} (J : PeriodicDirichletC22 D T f)
    {j m : ℕ} (hj : j ≤ 2) (hm : m ≤ 2) {x : ℝ} (hx : x ∈ D.closed) :
    Periodic (J.jet j m x) T := by
  induction j with
  | zero =>
    induction m generalizing x with
    | zero => simpa only [J.val] using J.periodic x hx
    | succ m ih =>
      intro t
      have hm' : m < 2 := by omega
      have H := (J.space 0 (by decide) m hm' x hx (t+T)).congr
        (fun y hy => (ih hm'.le hy t).symm) (ih hm'.le hx t).symm
      exact (uniqueDiffOn_Icc D.hab x hx).eq_deriv D.closed H (J.space 0 (by decide) m hm' x hx t)
  | succ j ih =>
    exact periodic_of_time_derivative (ih (by omega)) (J.time j (by omega) m hm x hx)

private theorem PeriodicDirichletC22.boundary_jet {D T f} (J : PeriodicDirichletC22 D T f)
    {j : ℕ} (hj : j ≤ 2) (x : ℝ) (hx : x = D.a ∨ x = D.b) : ∀ t, J.jet j 0 x t = 0 := by
  induction j with
  | zero =>
    intro t
    rw [J.val]
    rcases hx with rfl | rfl
    · exact (J.boundary t).1
    · exact (J.boundary t).2
  | succ j ih =>
    apply zero_of_time_derivative (ih (by omega))
    exact J.time j (by omega) 0 (by decide) x (by
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, D.hab.le⟩
      · exact ⟨D.hab.le, le_rfl⟩)

private def sineJet (D : Domain1D) (k m : ℕ) (x : ℝ) : ℝ :=
  match m with
  | 0 => dirichletSine D k x
  | 1 => Real.cos (dirichletFrequency D k * (x-D.a)) * dirichletFrequency D k
  | _ => -(dirichletSine D k x * dirichletFrequency D k ^ 2)

private theorem sineJet_continuous (D : Domain1D) (k m : ℕ) : Continuous (sineJet D k m) := by
  cases m with
  | zero => unfold sineJet dirichletSine; fun_prop
  | succ m => cases m <;> (unfold sineJet dirichletSine; fun_prop)

private theorem sineJet_derivative (D : Domain1D) (k : ℕ) {m : ℕ} (hm : m < 2) (x : ℝ) :
    HasDerivAt (sineJet D k m) (sineJet D k (m+1) x) x := by
  have h := ((hasDerivAt_id x).sub_const D.a).const_mul (dirichletFrequency D k)
  rw [mul_one] at h
  interval_cases m
  · exact h.sin
  · change HasDerivAt (fun y => Real.cos (dirichletFrequency D k * (y-D.a)) * dirichletFrequency D k)
      (-(Real.sin (dirichletFrequency D k * (x-D.a)) * dirichletFrequency D k ^ 2)) x
    have he : -(Real.sin (dirichletFrequency D k * (x-D.a)) * dirichletFrequency D k ^ 2) =
        -Real.sin (dirichletFrequency D k * (x-D.a)) * dirichletFrequency D k * dirichletFrequency D k := by ring
    rw [he]
    exact h.cos.mul_const (dirichletFrequency D k)

private theorem sineJet_abs_le (D : Domain1D) (k : ℕ) {m : ℕ} (hm : m ≤ 2) (x : ℝ) :
    |sineJet D k m x| ≤ dirichletFrequency D k ^ m := by
  have hω := dirichletFrequency_pos D k
  interval_cases m
  · simpa only [sineJet, dirichletSine, pow_zero] using Real.abs_sin_le_one (dirichletFrequency D k * (x-D.a))
  · simp only [sineJet, abs_mul, abs_of_pos hω, pow_one]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hω.le
  · simp only [sineJet, dirichletSine, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (dirichletFrequency D k))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg (dirichletFrequency D k))

private theorem freq_le (D : Domain1D) (k : ℕ) : dirichletFrequency D 0 ≤ dirichletFrequency D k := by
  unfold dirichletFrequency
  have hL := D.length_pos
  gcongr
  all_goals positivity

/-- Periodic inverse of `∂ₜ - ν ∂ₓₓ + Λ`, with homogeneous Dirichlet traces. -/
def fourierPeriodicSolver (P : Parabolic1DProblem) (Λ T : ℝ) (h : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑' k, dirichletMode P Λ T h k t * dirichletSine P.dom k x

private def fourierJet (P : Parabolic1DProblem) (Λ T : ℝ) (f : ℝ → ℝ → ℝ)
    (m : ℕ) (x t : ℝ) : ℝ := ∑' k, dirichletMode P Λ T f k t * sineJet P.dom k m x

/-- The linear solve preserves all nine jets. The modal identity also yields the differentiated
PDE for each time jet, with the highest time derivative recovered via the ODE. -/
theorem fourierPeriodicSolver_c22 {P : Parabolic1DProblem} {Λ T : ℝ} {h : ℝ → ℝ → ℝ}
    (hΛ : 0 < Λ) (hT : 0 < T) (J : PeriodicDirichletC22 P.dom T h) :
    ∃ Z : PeriodicDirichletC22 P.dom T (fourierPeriodicSolver P Λ T h),
      ∀ j ≤ 2, ∀ x ∈ P.dom.closed, ∀ t,
        HasDerivAt (Z.jet j 0 x) (J.jet j 0 x t + P.nu * Z.jet j 2 x t - Λ * Z.jet j 0 x t) t := by
  let D := P.dom
  let H := fun j => J.jet j 0
  let ω := dirichletFrequency D
  let μ := fun k => P.nu * ω k ^ 2 + Λ
  let c := fun j => dirichletSineCoefficient D (H j)
  let a := fun j => dirichletMode P Λ T (H j)
  let S := fun j => fourierJet P Λ T (H j)
  have hω (k : ℕ) : 0 < ω k := dirichletFrequency_pos D k
  have hμ (k : ℕ) : 0 < μ k := by dsimp [μ]; positivity [P.hnu, hω k]
  have hper (j : ℕ) (hj : j ≤ 2) (k : ℕ) : Periodic (c j k) T :=
    sine_coefficient_periodic (fun _ hx => J.periodic_jet hj (by decide) hx) k
  have hc (j : ℕ) (hj : j ≤ 2) (k : ℕ) : Continuous (c j k) := by
    obtain ⟨C, _, hC⟩ := periodic_strip_bound hT (J.continuous j hj 0 (by decide))
      (fun _ hx => J.periodic_jet hj (by decide) hx)
    exact sine_coefficient_continuous (J.continuous j hj 0 (by decide)) hC k
  have hcbd (j : ℕ) (hj : j ≤ 2) : ∃ K ≥ 0, ∀ k t, |c j k t| ≤ K / ω k ^ 2 := by
    obtain ⟨K, hK, hKbd⟩ := periodic_strip_bound hT (J.continuous j hj 2 le_rfl)
      (fun _ hx => J.periodic_jet hj le_rfl hx)
    exact ⟨2*K, by positivity, fun k t => dirichletSineCoefficient_abs_le (J.spaceSlice hj t)
      (J.boundary_jet hj D.a (Or.inl rfl) t) (J.boundary_jet hj D.b (Or.inr rfl) t)
      (fun x hx => hKbd x hx t) k⟩
  have hade (j : ℕ) (hj : j ≤ 2) (k : ℕ) (t : ℝ) :
      HasDerivAt (a j k) (c j k t - μ k * a j k t) t :=
    periodicScalarResolvent_hasDerivAt (hμ k) hT (hc j hj k) (hper j hj k) t
  have hcomm (j : ℕ) (hj : j < 2) (k : ℕ) (t : ℝ) :
      HasDerivAt (a j k) (a (j+1) k t) t := by
    have hj₁ : j+1 ≤ 2 := by omega
    obtain ⟨C, _, hC⟩ := periodic_strip_bound hT (J.continuous (j+1) hj₁ 0 (by decide))
      (fun _ hx => J.periodic_jet hj₁ (by decide) hx)
    obtain ⟨K, _, hK⟩ := hcbd (j+1) hj₁
    exact resolvent_time_derivative (hμ k) hT (hc (j+1) hj₁ k) (hK k)
      (sine_coefficient_derivative (J.continuous j hj.le 0 (by decide))
        (J.continuous (j+1) hj₁ 0 (by decide)) hC (J.time j hj 0 (by decide)) k) t
  have habd (j : ℕ) (hj : j ≤ 2) : ∃ K ≥ 0, ∀ k t, |a j k t| ≤ K / (ω k ^ 2 * μ k) := by
    obtain ⟨K, hKn, hK⟩ := hcbd j hj
    exact ⟨K, hKn, fun k t => (periodicScalarResolvent_abs_le (hμ k) hT
      (hc j hj k) (hper j hj k) (hK k) t).trans_eq (div_div _ _ _)⟩
  have hbd (j : ℕ) (hj : j ≤ 2) : ∃ u : ℕ → ℝ, Summable u ∧
      ∀ m ≤ 2, ∀ k x t, ‖a j k t * sineJet D k m x‖ ≤ u k := by
    obtain ⟨K, hKn, hK⟩ := habd j hj
    let C : ℝ := max 1 (max (ω 0)⁻¹ ((ω 0)^2)⁻¹)
    have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
    refine ⟨fun k => (K*C/P.nu) * (ω k ^ 2)⁻¹, (frequency_summable D).mul_left _, ?_⟩
    intro m hm k x t
    have hq : ω k ^ m ≤ C * ω k ^ 2 := by
      have hk0 := freq_le D k
      have h₀ := hω 0
      have hk := hω k
      have h1 : (ω 0)⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : ((ω 0)^2)⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      interval_cases m
      · rw [pow_zero]
        calc
          1 = ((ω 0)^2)⁻¹ * (ω 0)^2 := (inv_mul_cancel₀ (pow_ne_zero _ h₀.ne')).symm
          _ ≤ C * ω k ^ 2 := mul_le_mul h2 (by gcongr) (sq_nonneg _) hC
      · rw [pow_one]
        calc
          ω k = ((ω 0)⁻¹ * ω 0) * ω k := by rw [inv_mul_cancel₀ h₀.ne', one_mul]
          _ ≤ (C * ω k) * ω k := mul_le_mul_of_nonneg_right (mul_le_mul h1 hk0 h₀.le hC) hk.le
          _ = C * ω k ^ 2 := by ring
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 _) (sq_nonneg (ω k))
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (K / (ω k ^ 2 * μ k)) * (C * ω k ^ 2) := mul_le_mul (hK k t)
        ((sineJet_abs_le D k hm x).trans hq) (abs_nonneg _)
        (div_nonneg hKn (mul_nonneg (sq_nonneg _) (hμ k).le))
      _ = K*C / μ k := by field_simp [(hω k).ne', (hμ k).ne']
      _ ≤ K*C / (P.nu * ω k ^ 2) := div_le_div_of_nonneg_left (by positivity)
        (by positivity [P.hnu, hω k]) (by dsimp [μ]; linarith)
      _ = _ := by ring
  have hsum (j : ℕ) (hj : j ≤ 2) (m : ℕ) (hm : m ≤ 2) (x t : ℝ) :
      Summable (fun k => a j k t * sineJet D k m x) := by
    obtain ⟨u, hu, hb⟩ := hbd j hj
    exact hu.of_norm_bounded (fun k => hb m hm k x t)
  have hsSpace (j : ℕ) (hj : j ≤ 2) (m : ℕ) (hm : m < 2) (x t : ℝ) :
      HasDerivAt (fun y => S j m y t) (S j (m+1) x t) x := by
    obtain ⟨u, hu, hb⟩ := hbd j hj
    exact hasDerivAt_tsum hu (fun k y => (sineJet_derivative D k hm y).const_mul _)
      (fun k y => hb (m+1) (by omega) k y t) (hsum j hj m hm.le x t) x
  have hsTime (j : ℕ) (hj : j < 2) (m : ℕ) (hm : m ≤ 2) (x t : ℝ) :
      HasDerivAt (S j m x) (S (j+1) m x t) t := by
    obtain ⟨u, hu, hb⟩ := hbd (j+1) (by omega)
    exact hasDerivAt_tsum hu (fun k s => (hcomm j hj k s).mul_const _)
      (fun k s => hb m hm k x s) (hsum j hj.le m hm x t) t
  let Z : PeriodicDirichletC22 D T (fourierPeriodicSolver P Λ T h) := {
    jet := S
    val := by
      simp only [S, H, J.val]
      rfl
    continuous := fun j hj m hm => by
      obtain ⟨u, hu, hb⟩ := hbd j hj
      apply continuousOn_tsum (u := u) _ hu
      · exact fun k p _ => hb m hm k p.1 p.2
      · intro k
        have ha : Continuous (a j k) := continuous_iff_continuousAt.mpr fun t => (hade j hj k t).continuousAt
        exact ((ha.comp continuous_snd).mul ((sineJet_continuous D k m).comp continuous_fst)).continuousOn
    space := fun j hj m hm x _ t => (hsSpace j hj m hm x t).hasDerivWithinAt
    time := fun j hj m hm x _ t => hsTime j hj m hm x t
    periodic := fun x _ t => by
      unfold fourierPeriodicSolver
      congr 1
      ext k
      rw [show dirichletMode P Λ T h k (t+T) = dirichletMode P Λ T h k t from
        periodicScalarResolvent_periodic (sine_coefficient_periodic J.periodic k) _ t]
    boundary := fun t => by
      constructor
      · change (∑' k, dirichletMode P Λ T h k t * dirichletSine P.dom k P.dom.a) = 0
        simp only [(dirichletSine_endpoints P.dom _).1, mul_zero, tsum_zero]
      · change (∑' k, dirichletMode P Λ T h k t * dirichletSine P.dom k P.dom.b) = 0
        simp only [(dirichletSine_endpoints P.dom _).2, mul_zero, tsum_zero] }
  refine ⟨Z, fun j hj x hx t => ?_⟩
  obtain ⟨K, _, hK⟩ := hcbd j hj
  obtain ⟨B, _, hB⟩ := habd j hj
  have hdBound (k : ℕ) (s : ℝ) : ‖(c j k s - μ k * a j k s) * sineJet D k 0 x‖ ≤
      (K+B) * (ω k ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, abs_mul]
    have HH : |μ k * a j k s| ≤ B / ω k ^ 2 := by
      rw [abs_mul, abs_of_pos (hμ k)]
      exact (mul_le_mul_of_nonneg_left (hB k s) (hμ k).le).trans_eq (by
        field_simp [(hω k).ne', (hμ k).ne'])
    calc
      _ ≤ |c j k s - μ k * a j k s| := by
        simpa only [pow_zero, mul_one] using mul_le_mul_of_nonneg_left
          (sineJet_abs_le D k (show 0 ≤ 2 by decide) x) (abs_nonneg (c j k s - μ k * a j k s))
      _ ≤ _ := (abs_sub _ _).trans ((add_le_add (hK k s) HH).trans_eq (by ring))
  have hd := hasDerivAt_tsum ((frequency_summable D).mul_left (K+B))
    (fun k s => (hade j hj k s).mul_const (sineJet D k 0 x)) hdBound (hsum j hj 0 (by decide) x t) t
  have hh : HasSum (fun k => c j k t * sineJet D k 0 x) (H j x t) :=
    hasSum_dirichletSine (J.spaceSlice hj t) (J.boundary_jet hj D.a (Or.inl rfl) t)
      (J.boundary_jet hj D.b (Or.inr rfl) t) hx
  have hlin := (hh.add ((hsum j hj 2 le_rfl x t).hasSum.mul_left P.nu)).sub
    ((hsum j hj 0 (by decide) x t).hasSum.mul_left Λ)
  have eqsum : (∑' k, (c j k t - μ k * a j k t) * sineJet D k 0 x) =
      H j x t + P.nu * S j 2 x t - Λ * S j 0 x t := by
    refine (hlin.congr_fun ?_).tsum_eq
    intro k
    dsimp only [sineJet, μ, ω]
    change (c j k t - (P.nu * dirichletFrequency D k ^ 2 + Λ) * a j k t) * dirichletSine D k x =
      c j k t * dirichletSine D k x + P.nu * (a j k t * -(dirichletSine D k x * dirichletFrequency D k ^ 2)) -
      Λ * (a j k t * dirichletSine D k x)
    ring
  rw [eqsum] at hd
  exact hd

/-- Each positive derivative of the Hermite saturation through order four is globally bounded. -/
theorem hermiteSaturation_iteratedDeriv_bound {M : ℝ} (hM : 0 ≤ M) {j : ℕ}
    (hj : 0 < j) (hj₄ : j ≤ 4) : ∃ C ≥ 0, ∀ v, |iteratedDeriv j (hermiteSaturation M) v| ≤ C := by
  have hc := (hermiteSaturation_contDiff M).continuous_iteratedDeriv j (by exact_mod_cast hj₄)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(M+1)) (b := M+1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  by_cases hv : v ∈ Icc (-(M+1)) (M+1)
  · exact (Real.norm_eq_abs _ ▸ hC v hv).trans (le_max_left _ _)
  have hz : iteratedDeriv j (hermiteSaturation M) v = 0 := by
    rcases lt_or_ge v (-(M+1)) with hl | hl
    · have he : hermiteSaturation M =ᶠ[𝓝 v] fun _ => -(M+1/2) := by
        filter_upwards [Iio_mem_nhds hl] with y hy
        exact hermiteSaturation_eq_lower_of_le hM hy.le
      rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
      simp [hj.ne']
    · have hu : M+1 < v := lt_of_not_ge (fun h => hv ⟨hl, h⟩)
      have he : hermiteSaturation M =ᶠ[𝓝 v] fun _ => M+1/2 := by
        filter_upwards [Ioi_mem_nhds hu] with y hy
        exact hermiteSaturation_eq_upper_of_ge hM hy.le
      rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
      simp [hj.ne']
  simpa only [hz, abs_zero] using le_max_right C 0

/-- The non-affine part of the truncated reaction is a continuous pullback of a compact box. -/
theorem truncatedReaction_sub_linear_bound {D : Domain1D} {r : ℝ → ℝ → ℝ → ℝ} {M r₀ T : ℝ}
    (hM : 0 ≤ M) (hT : 0 < T)
    (hc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => r p.1.1 p.1.2 p.2)
      ((D.closed ×ˢ Icc 0 T) ×ˢ Icc (-(M+1/2)) (M+1/2)))
    (hp : ∀ x ∈ D.closed, ∀ v ∈ Icc (-(M+1/2)) (M+1/2), Periodic (fun t => r x t v) T) :
    ∃ C ≥ 0, ∀ x ∈ D.closed, ∀ t v, |truncatedReaction r r₀ M x t v - r₀*v| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 0 (C + |r₀| * (M+1/2)), le_max_left _ _, fun x hx t v => ?_⟩
  have hσ := hermiteSaturation_bound hM v
  obtain ⟨s, hs, he⟩ := (hp x hx _ (abs_le.mp hσ)).exists_mem_Ico₀ hT t
  have hr : |r x t (hermiteSaturation M v)| ≤ C := by
    rw [he, ← Real.norm_eq_abs]
    exact hC ((x,s), hermiteSaturation M v) ⟨⟨hx, Ico_subset_Icc_self hs⟩, abs_le.mp hσ⟩
  have h : truncatedReaction r r₀ M x t v - r₀*v = r x t (hermiteSaturation M v) - r₀*hermiteSaturation M v := by
    unfold truncatedReaction
    ring
  rw [h]
  exact (abs_sub _ _).trans ((add_le_add hr (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hσ (abs_nonneg _))).trans
    (le_max_right _ _))

private def constantClassical (D : Domain1D) (T c : ℝ) : ParabolicC21PeriodicOn D T (fun _ _ => c) where
  periodic := fun _ _ _ => rfl
  continuous := continuousOn_const
  ux := fun _ _ => 0
  uxx := fun _ _ => 0
  ut := fun _ _ => 0
  continuous_ux := continuousOn_const
  continuous_uxx := continuousOn_const
  continuous_ut := continuousOn_const
  space1 x _ _ := (hasDerivAt_const x c).hasDerivWithinAt
  space2 x _ _ := (hasDerivAt_const x 0).hasDerivWithinAt
  time _ _ t := hasDerivAt_const t c

private def classicalSub {D T f g} (U : ParabolicC21PeriodicOn D T f) (V : ParabolicC21PeriodicOn D T g) :
    ParabolicC21PeriodicOn D T (fun x t => f x t - g x t) where
  periodic x hx t := congrArg₂ (· - ·) (U.periodic x hx t) (V.periodic x hx t)
  continuous := U.continuous.sub V.continuous
  ux x t := U.ux x t - V.ux x t
  uxx x t := U.uxx x t - V.uxx x t
  ut x t := U.ut x t - V.ut x t
  continuous_ux := U.continuous_ux.sub V.continuous_ux
  continuous_uxx := U.continuous_uxx.sub V.continuous_uxx
  continuous_ut := U.continuous_ut.sub V.continuous_ut
  space1 x hx t := (U.space1 x hx t).sub (V.space1 x hx t)
  space2 x hx t := (U.space2 x hx t).sub (V.space2 x hx t)
  time x hx t := (U.time x hx t).sub (V.time x hx t)

/-- Sup-norm bound for the periodic linear inverse, without imposing any bounds on derivatives. -/
theorem linear_periodic_dirichlet_abs_le {D : Domain1D} {ν Λ T B : ℝ} {u h : ℝ → ℝ → ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T)
    (U : ParabolicC21PeriodicOn D T u) (hbc : ∀ t, u D.a t = 0 ∧ u D.b t = 0)
    (hpde : ∀ x ∈ D.interior, ∀ t, U.ut x t - ν*U.uxx x t + Λ*u x t = h x t)
    (hH : ∀ x ∈ D.interior, ∀ t, |h x t| ≤ B) : ∀ x ∈ D.closed, ∀ t, |u x t| ≤ B / Λ := by
  let x₀ := (D.a + D.b) / 2
  have hx₀ : x₀ ∈ D.interior := ⟨by dsimp [x₀]; linarith [D.hab], by dsimp [x₀]; linarith [D.hab]⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hH x₀ hx₀ 0)
  let P : Parabolic1DProblem := {
    dom := D
    timeMode := .periodic T hT
    eps := ν
    heps := hν
    nu := ν
    hnu := hν
    drift := fun _ => 0
    reaction := fun _ _ v => Λ*v
    source := fun _ _ => 0
    bcLeft := BoundaryOp1D.dirichlet (fun _ => 0)
    bcRight := BoundaryOp1D.dirichlet (fun _ => 0) }
  have hBC : P.bcLeft.IsStrictRobinOrDirichlet ∧ P.bcRight.IsStrictRobinOrDirichlet := by
    simp [P, BoundaryOp1D.dirichlet, BoundaryOp1D.IsStrictRobinOrDirichlet]
  have hnon := div_nonneg hB hΛ.le
  have hres : PeriodicResidualLE (P := P) U.toWeak (constantClassical D T (B/Λ)).toWeak := by
    constructor
    · intro x hx t
      change U.ut x t - ν * U.uxx x t + 0 * U.ux x t + Λ*u x t - 0 ≤
        0 - ν*0 + 0*0 + Λ*(B/Λ) - 0
      simp only [mul_zero, sub_zero, zero_mul, add_zero, zero_add, mul_div_cancel₀ _ hΛ.ne']
      rw [hpde x hx t]
      exact (le_abs_self _).trans (hH x hx t)
    · intro t
      simp [P, BoundaryOp1D.evalLeft, BoundaryOp1D.dirichlet, (hbc t).1, hnon]
    · intro t
      simp [P, BoundaryOp1D.evalRight, BoundaryOp1D.dirichlet, (hbc t).2, hnon]
  have hres' : PeriodicResidualLE (P := P) (constantClassical D T (-(B/Λ))).toWeak U.toWeak := by
    constructor
    · intro x hx t
      change 0 - ν*0 + 0*0 + Λ*(-(B/Λ)) - 0 ≤
        U.ut x t - ν * U.uxx x t + 0 * U.ux x t + Λ*u x t - 0
      simp only [mul_zero, sub_zero, zero_mul, mul_neg, add_zero, zero_add, mul_div_cancel₀ _ hΛ.ne']
      rw [hpde x hx t]
      exact (abs_le.mp (hH x hx t)).1
    · intro t
      simp [P, BoundaryOp1D.evalLeft, BoundaryOp1D.dirichlet, (hbc t).1, hnon]
    · intro t
      simp [P, BoundaryOp1D.evalRight, BoundaryOp1D.dirichlet, (hbc t).2, hnon]
  intro x hx t
  exact abs_le.mpr ⟨parabolic_periodic_comparison hT _ _ hBC.1 hBC.2 hres'
    (fun _ _ _ hlt => mul_lt_mul_of_pos_left hlt hΛ) x hx t,
    parabolic_periodic_comparison hT _ _ hBC.1 hBC.2 hres
    (fun _ _ _ hlt => mul_lt_mul_of_pos_left hlt hΛ) x hx t⟩

private def PeriodicDirichletC22.classicalTimeJet {D T u} (J : PeriodicDirichletC22 D T u)
    {j : ℕ} (hj : j ≤ 2) {ut : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (D.closed ×ˢ univ))
    (hd : ∀ x ∈ D.closed, ∀ t, HasDerivAt (J.jet j 0 x) (ut x t) t) :
    ParabolicC21PeriodicOn D T (J.jet j 0) where
  periodic _ hx := J.periodic_jet hj (by decide) hx
  continuous := J.continuous j hj 0 (by decide)
  ux := J.jet j 1
  uxx := J.jet j 2
  ut := ut
  continuous_ux := J.continuous j hj 1 (by decide)
  continuous_uxx := J.continuous j hj 2 le_rfl
  continuous_ut := hc
  space1 x hx t := J.space j hj 0 (by decide) x hx t
  space2 x hx t := J.space j hj 1 (by decide) x hx t
  time := hd

/-- The same resolvent bound applies to each of the time jets in the Fourier construction. -/
theorem fourierPeriodicSolver_timeJet_abs_le {P : Parabolic1DProblem} {Λ T : ℝ} {h : ℝ → ℝ → ℝ}
    (hΛ : 0 < Λ) (hT : 0 < T) (J : PeriodicDirichletC22 P.dom T h) :
    ∃ Z : PeriodicDirichletC22 P.dom T (fourierPeriodicSolver P Λ T h),
      (∀ j ≤ 2, ∀ x ∈ P.dom.closed, ∀ t,
        HasDerivAt (Z.jet j 0 x) (J.jet j 0 x t + P.nu * Z.jet j 2 x t - Λ * Z.jet j 0 x t) t) ∧
      ∀ j ≤ 2, ∀ B, (∀ x ∈ P.dom.interior, ∀ t, |J.jet j 0 x t| ≤ B) →
        ∀ x ∈ P.dom.closed, ∀ t, |Z.jet j 0 x t| ≤ B / Λ := by
  obtain ⟨Z, hd⟩ := fourierPeriodicSolver_c22 hΛ hT J
  refine ⟨Z, hd, fun j hj B hH => ?_⟩
  let U := Z.classicalTimeJet hj
    ((J.continuous j hj 0 (by decide)).add ((continuousOn_const (c := P.nu)).mul (Z.continuous j hj 2 le_rfl)) |>.sub
      ((continuousOn_const (c := Λ)).mul (Z.continuous j hj 0 (by decide)))) (hd j hj)
  exact linear_periodic_dirichlet_abs_le P.hnu hΛ hT U (fun t =>
    ⟨Z.boundary_jet hj _ (Or.inl rfl) t, Z.boundary_jet hj _ (Or.inr rfl) t⟩)
    (fun x _ t => by dsimp [U, PeriodicDirichletC22.classicalTimeJet]; ring) hH

private def boundedTruncationPart (r : ℝ → ℝ → ℝ → ℝ) (r₀ M : ℝ)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  r p.1.1 p.1.2 (hermiteSaturation M p.2) - r₀ * hermiteSaturation M p.2

/-- The non-affine part has uniformly bounded Fréchet derivatives through order four on the strip.
In particular this bounds every partial derivative with total order at most four. -/
theorem truncatedReaction_sub_linear_derivative_bound {D : Domain1D} {r : ℝ → ℝ → ℝ → ℝ} {M r₀ T : ℝ}
    (hM : 0 ≤ M) (hT : 0 < T)
    (hc : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => r p.1.1 p.1.2 p.2))
    (hp : ∀ x v, Periodic (fun t => r x t v) T) {j : ℕ} (hj : j ≤ 4) :
    ∃ C ≥ 0, ∀ x ∈ D.closed, ∀ t v,
      ‖iteratedFDeriv ℝ j (fun p : (ℝ × ℝ) × ℝ =>
        truncatedReaction r r₀ M p.1.1 p.1.2 p.2 - r₀ * p.2) ((x,t),v)‖ ≤ C := by
  let F := boundedTruncationPart r r₀ M
  have hF : ContDiff ℝ 4 F := by
    change ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ =>
      (fun q : (ℝ × ℝ) × ℝ => r q.1.1 q.1.2 q.2) (p.1, hermiteSaturation M p.2) -
        r₀ * hermiteSaturation M p.2)
    have hs := (hermiteSaturation_contDiff M).comp (contDiff_snd : ContDiff ℝ 4 (Prod.snd : (ℝ × ℝ) × ℝ → ℝ))
    exact (hc.comp (contDiff_fst.prodMk hs)).sub (contDiff_const.mul hs)
  have heF : (fun p : (ℝ × ℝ) × ℝ => truncatedReaction r r₀ M p.1.1 p.1.2 p.2 - r₀ * p.2) = F := by
    ext p
    unfold F boundedTruncationPart truncatedReaction
    ring
  rw [heF]
  let A := M + 2
  let G := iteratedFDeriv ℝ j F
  have hG : Continuous G := hF.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hbox : IsCompact ((D.closed ×ˢ Icc (0 : ℝ) T) ×ˢ Icc (-A) A) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hG.continuousOn
  have hpG (x v : ℝ) : Periodic (fun t => G ((x,t),v)) T := by
    intro t
    let b : (ℝ × ℝ) × ℝ := ((0,T),0)
    have hh : (fun p => F (p + b)) = F := by
      ext p
      change r (p.1.1+0) (p.1.2+T) (hermiteSaturation M (p.2+0)) - r₀ * hermiteSaturation M (p.2+0) = _
      simp only [add_zero, F, boundedTruncationPart]
      exact congrArg (· - r₀ * hermiteSaturation M p.2) (hp p.1.1 (hermiteSaturation M p.2) p.1.2)
    have hh' := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) j b (((x,t),v) : (ℝ × ℝ) × ℝ)
    rw [hh] at hh'
    simpa [G, b] using hh'.symm
  have hout (x t v w : ℝ) (hvw : M+1 < v ∧ M+1 < w ∨ v < -(M+1) ∧ w < -(M+1)) :
      G ((x,t),v) = G ((x,t),w) := by
    let b : (ℝ × ℝ) × ℝ := ((0,0),w-v)
    let p : (ℝ × ℝ) × ℝ := ((x,t),v)
    have hpb : p + b = ((x,t),w) := by ext <;> simp [p,b]
    have he : F =ᶠ[𝓝 p] fun q => F (q+b) := by
      have hh : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.2 + (w-v)) p :=
        (continuous_snd.add continuous_const).continuousAt
      rcases hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hv),
          hh.preimage_mem_nhds (Ioi_mem_nhds (show M+1 < p.2+(w-v) by dsimp [p]; linarith))] with q hq hq'
        change M+1 < q.2 at hq
        change M+1 < q.2 + (w-v) at hq'
        change r q.1.1 q.1.2 (hermiteSaturation M q.2) - r₀*hermiteSaturation M q.2 =
          r (q.1.1+0) (q.1.2+0) (hermiteSaturation M (q.2+(w-v))) - r₀*hermiteSaturation M (q.2+(w-v))
        simp only [hermiteSaturation_eq_upper_of_ge hM hq.le, hermiteSaturation_eq_upper_of_ge hM hq'.le, add_zero]
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hv),
          hh.preimage_mem_nhds (Iio_mem_nhds (show p.2+(w-v) < -(M+1) by dsimp [p]; linarith))] with q hq hq'
        change q.2 < -(M+1) at hq
        change q.2 + (w-v) < -(M+1) at hq'
        change r q.1.1 q.1.2 (hermiteSaturation M q.2) - r₀*hermiteSaturation M q.2 =
          r (q.1.1+0) (q.1.2+0) (hermiteSaturation M (q.2+(w-v))) - r₀*hermiteSaturation M (q.2+(w-v))
        simp only [hermiteSaturation_eq_lower_of_le hM hq.le, hermiteSaturation_eq_lower_of_le hM hq'.le, add_zero]
    change G p = _
    calc
      G p = iteratedFDeriv ℝ j (fun q => F (q+b)) p := (he.iteratedFDeriv ℝ j).eq_of_nhds
      _ = _ := by rw [iteratedFDeriv_comp_add_right, hpb]
  refine ⟨max C 0, le_max_right _ _, fun x hx t v => ?_⟩
  obtain ⟨s, hs, hts⟩ := (hpG x v).exists_mem_Ico₀ hT t
  change ‖G ((x,t),v)‖ ≤ _
  rw [hts]
  refine le_trans ?_ (le_max_left C 0)
  rcases lt_or_ge v (-A) with hl | hl
  · rw [hout x s v (-A) (Or.inr ⟨by linarith [show A = M+2 from rfl], by dsimp [A]; linarith⟩)]
    exact hC ((x,s),-A) ⟨⟨hx, Ico_subset_Icc_self hs⟩, le_rfl, by dsimp [A]; linarith⟩
  rcases le_or_gt v A with hu | hu
  · exact hC ((x,s),v) ⟨⟨hx, Ico_subset_Icc_self hs⟩, hl, hu⟩
  · rw [hout x s v A (Or.inl ⟨by linarith [show A = M+2 from rfl], by dsimp [A]; linarith⟩)]
    exact hC ((x,s),A) ⟨⟨hx, Ico_subset_Icc_self hs⟩, by dsimp [A]; linarith, le_rfl⟩

/-- The state derivative bound of the saturation gives the exact Lipschitz rate for the
shifted right-hand side. -/
theorem dirichletShiftedForcing_lipschitz {P : Parabolic1DProblem} {M r₀ Λ x t : ℝ}
    (hM : 0 ≤ M)
    (hs : ∀ v ∈ Icc (-(M+1/2)) (M+1/2),
      ∃ d ∈ Icc r₀ Λ, HasDerivAt (P.reaction x t) d v) (u v : ℝ) :
    let Q := { P with reaction := truncatedReaction P.reaction r₀ M }
    |dirichletShiftedForcing Q Λ x t u - dirichletShiftedForcing Q Λ x t v| ≤ (Λ-r₀) * |u-v| := by
  dsimp only
  let Q := { P with reaction := truncatedReaction P.reaction r₀ M }
  let F := dirichletShiftedForcing Q Λ x t
  change |F u - F v| ≤ _
  have hd (z : ℝ) : ∃ d ∈ Icc (0 : ℝ) (Λ-r₀), HasDerivAt F d z := by
    obtain ⟨d, hdb, hdf⟩ := truncatedReaction_hasDerivAt hM hs (dirichletLift Q x t + z)
    refine ⟨Λ-d, ⟨sub_nonneg.mpr hdb.2, sub_le_sub_left hdb.1 _⟩, ?_⟩
    have he := hdf.comp z ((hasDerivAt_id z).const_add (dirichletLift Q x t))
    rw [mul_one] at he
    have H := (((hasDerivAt_id z).const_mul Λ).add_const (Q.source x t)).sub he |>.sub_const
      (deriv (dirichletLift Q x) t - Q.nu * deriv (deriv (fun y => dirichletLift Q y t)) x)
    refine (show HasDerivAt _ (Λ-d) z by simpa only [mul_one] using H).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun _ => rfl
  have hdiff : Differentiable ℝ F := fun z => ((hd z).choose_spec.2).differentiableAt
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun z _ => hdiff z) _
    convex_univ (mem_univ v) (mem_univ u)
  intro z _
  obtain ⟨d, hb, h⟩ := hd z
  rw [h.deriv, Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

/-- The state Lipschitz bound for the forcing passes through one linear solve with factor `1/Λ`. -/
theorem periodic_linear_iteration_step_abs_le {D : Domain1D} {ν Λ T A K : ℝ}
    {u v f g : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T)
    (U : ParabolicC21PeriodicOn D T u) (V : ParabolicC21PeriodicOn D T v)
    (hu : ∀ t, u D.a t = 0 ∧ u D.b t = 0) (hv : ∀ t, v D.a t = 0 ∧ v D.b t = 0)
    (hU : ∀ x ∈ D.interior, ∀ t, U.ut x t - ν*U.uxx x t + Λ*u x t = F x t (f x t))
    (hV : ∀ x ∈ D.interior, ∀ t, V.ut x t - ν*V.uxx x t + Λ*v x t = F x t (g x t))
    (hF : ∀ x ∈ D.interior, ∀ t p q, |F x t p - F x t q| ≤ K * |p-q|)
    (hfg : ∀ x ∈ D.interior, ∀ t, |f x t - g x t| ≤ A) :
    ∀ x ∈ D.closed, ∀ t, |u x t - v x t| ≤ (K/Λ) * A := by
  let x₀ := (D.a + D.b) / 2
  have hx₀ : x₀ ∈ D.interior := ⟨by dsimp [x₀]; linarith [D.hab], by dsimp [x₀]; linarith [D.hab]⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hfg x₀ hx₀ 0)
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hF x₀ hx₀ 0 1 0)
  intro x hx t
  have H := linear_periodic_dirichlet_abs_le (B := K * A) (u := fun y s => u y s - v y s)
    (h := fun y s => F y s (f y s) - F y s (g y s)) hν hΛ hT
    (classicalSub U V) (fun s => by simp [(hu s).1, (hu s).2, (hv s).1, (hv s).2])
    (fun y hy s => by dsimp [classicalSub]; linear_combination hU y hy s - hV y hy s)
    (fun y hy s => (hF y hy s _ _).trans (by
      rw [mul_comm K |f y s - g y s|, mul_comm K A]
      exact mul_le_mul (hfg y hy s) le_rfl hK hA)) x hx t
  exact H.trans_eq (by ring)

/-- Successive differences of a sequence satisfying the damped periodic iteration decay
geometrically in the uniform norm. -/
theorem periodic_linear_iteration_geometric {D : Domain1D} {ν Λ T A K : ℝ}
    {z : ℕ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T)
    (Z : ∀ n, ParabolicC21PeriodicOn D T (z n))
    (hbc : ∀ n t, z n D.a t = 0 ∧ z n D.b t = 0)
    (hZ : ∀ n x, x ∈ D.interior → ∀ t,
      (Z (n+1)).ut x t - ν*(Z (n+1)).uxx x t + Λ*z (n+1) x t = F x t (z n x t))
    (hF : ∀ x ∈ D.interior, ∀ t p q, |F x t p - F x t q| ≤ K * |p-q|)
    (hinit : ∀ x ∈ D.closed, ∀ t, |z 1 x t - z 0 x t| ≤ A) :
    ∀ n x, x ∈ D.closed → ∀ t, |z (n+1) x t - z n x t| ≤ (K/Λ)^n * A := by
  -- The two signs follow from the bounds; the one-step estimate no longer takes them as arguments.
  intro n
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hinit
  | succ n ih =>
    intro x hx t
    have H := periodic_linear_iteration_step_abs_le hν hΛ hT
      (Z (n+1+1)) (Z (n+1)) (hbc (n+1+1)) (hbc (n+1))
      (hZ (n+1)) (hZ n) hF (fun y hy s => ih y (Ioo_subset_Icc_self hy) s) x hx t
    exact H.trans_eq (by rw [pow_succ]; ring)

/-- Geometric convergence of the time derivatives from the zeroth order contraction and
an independent second-time-jet bound. Using `(1+q)/2` also covers `q = 0`. -/
theorem periodic_iteration_time_difference_abs_le {D : Domain1D} {T A B q : ℝ}
    {z : ℕ → ℝ → ℝ → ℝ} (Z : ∀ n, PeriodicDirichletC22 D T (z n))
    (hq : 0 ≤ q)
    (h0 : ∀ n x, x ∈ D.closed → ∀ t, |z (n+1) x t - z n x t| ≤ q^n * A)
    (h2 : ∀ n x, x ∈ D.closed → ∀ t, |(Z n).jet 2 0 x t| ≤ B) :
    ∀ n x, x ∈ D.closed → ∀ t,
      |(Z (n+1)).jet 1 0 x t - (Z n).jet 1 0 x t| ≤ (2*A+2*B) * ((1+q)/2)^n := by
  have hA : 0 ≤ A := by
    simpa only [pow_zero, one_mul] using (abs_nonneg _).trans (h0 0 D.a ⟨le_rfl, D.hab.le⟩ 0)
  intro n x hx t
  let ρ := (1+q)/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hqρ : q ≤ ρ^2 := by dsimp [ρ]; nlinarith [sq_nonneg (q-1)]
  have hδ : 0 < ρ^n := pow_pos hρ n
  have hqpow : q^n ≤ (ρ^n)^2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    exact pow_le_pow_left₀ hq hqρ n
  have hder (i : ℕ) (s : ℝ) : HasDerivAt (z i x) ((Z i).jet 1 0 x s) s :=
    (Z i).toClassical.time x hx s
  have H := abs_first_deriv_le_of_abs_fun_and_second (B := 2*B)
    (f := fun s => z (n+1) x s - z n x s)
    (f' := fun s => (Z (n+1)).jet 1 0 x s - (Z n).jet 1 0 x s)
    (f'' := fun s => (Z (n+1)).jet 2 0 x s - (Z n).jet 2 0 x s)
    (fun s => (hder (n+1) s).sub (hder n s))
    (fun s => ((Z (n+1)).time 1 (by decide) 0 (by decide) x hx s).sub
      ((Z n).time 1 (by decide) 0 (by decide) x hx s))
    (fun s => (h0 n x hx s).trans (mul_le_mul_of_nonneg_right hqpow hA))
    (fun s => (abs_sub _ _).trans ((add_le_add (h2 (n+1) x hx s) (h2 n x hx s)).trans_eq (by ring))) t hδ
  refine H.trans_eq ?_
  field_simp [hδ.ne']
  ring

/-- Uniform summability of successive differences gives a continuous uniform limit. -/
theorem exists_uniform_limit_of_summable_differences {X : Type*} [TopologicalSpace X]
    {S : Set X} {f : ℕ → X → ℝ} {a : ℕ → ℝ}
    (hc : ∀ n, ContinuousOn (f n) S) (ha : Summable a)
    (h : ∀ n x, x ∈ S → ‖f (n+1) x - f n x‖ ≤ a n) :
    ∃ g, ContinuousOn g S ∧ TendstoUniformlyOn f g atTop S := by
  let d := fun n x => f (n+1) x - f n x
  let g := fun x => f 0 x + ∑' n, d n x
  refine ⟨g, (hc 0).add (continuousOn_tsum (fun n => (hc (n+1)).sub (hc n)) ha h), ?_⟩
  have hh := tendstoUniformlyOn_tsum_nat (f := d) ha h
  have htel (n : ℕ) (x : X) : (∑ i ∈ Finset.range n, d i x) = f n x - f 0 x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [d]; ring
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh ε hε] with n hn x hx
  specialize hn x hx
  rw [Real.dist_eq, htel] at hn
  rw [Real.dist_eq]
  convert hn using 2
  dsimp [g]
  ring

private theorem integral_of_within_derivative {D : Domain1D} {f g : ℝ → ℝ}
    (hf : ContinuousOn f D.closed) (hg : ContinuousOn g D.closed)
    (hd : ∀ x ∈ D.closed, HasDerivWithinAt f (g x) D.closed x) {b : ℝ} (hb : b ∈ D.closed) :
    ∫ x in D.a..b, g x = f b - f D.a := by
  have hsub : Icc D.a b ⊆ D.closed := Icc_subset_Icc_right hb.2
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb.1 (hf.mono hsub)
  · intro x hx
    exact ((hd x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le hb.2))).hasDerivWithinAt
  · rw [← uIcc_of_le hb.1] at hsub
    exact (hg.mono hsub).intervalIntegrable

private theorem hasDerivWithinAt_limit_of_uniform_deriv {D : Domain1D} {f g : ℕ → ℝ → ℝ}
    {F G : ℝ → ℝ} (hf : ∀ n, ContinuousOn (f n) D.closed) (hg : ∀ n, ContinuousOn (g n) D.closed)
    (hd : ∀ n x, x ∈ D.closed → HasDerivWithinAt (f n) (g n x) D.closed x)
    (hF : ∀ x ∈ D.closed, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hG : TendstoUniformlyOn g G atTop D.closed) :
    ∀ x ∈ D.closed, HasDerivWithinAt F (G x) D.closed x := by
  have hx₀ : D.a ∈ D.closed := ⟨le_rfl, D.hab.le⟩
  have he (y : ℝ) (hy : y ∈ D.closed) : ∫ s in D.a..y, G s = F y - F D.a := by
    have hs : [[D.a,y]] ⊆ D.closed := by rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2
    have hi := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (μ := volume)
      (Eventually.of_forall fun n => (hg n).mono hs) (hG.mono hs)
    have heq : (fun n => ∫ s in D.a..y, g n s) = fun n => f n y - f n D.a :=
      funext fun n => integral_of_within_derivative (hf n) (hg n) (hd n) hy
    rw [heq] at hi
    exact tendsto_nhds_unique hi ((hF y hy).sub (hF D.a hx₀))
  have hc : ContinuousOn G D.closed := hG.continuousOn (Frequently.of_forall hg)
  intro x hx
  have hs : [[D.a,x]] ⊆ D.closed := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  let _ : Fact (x ∈ Icc D.a D.b) := ⟨hx⟩
  have H := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc D.a D.b) (t := Icc D.a D.b)
    ((hc.mono hs).intervalIntegrable) (hc.stronglyMeasurableAtFilter_nhdsWithin isClosed_Icc.measurableSet x)
    (hc x hx)
  exact (H.const_add (F D.a)).congr (fun y hy => by rw [he y hy]; ring) (by rw [he x hx]; ring)

private theorem hasDerivAt_limit_of_uniform_deriv {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hd : ∀ n x, HasDerivAt (f n) (g n x) x)
    (hF : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hG : TendstoUniformly g G atTop) : ∀ x, HasDerivAt F (G x) x := by
  intro x
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_univ
    (tendstoUniformlyOn_univ.mpr hG) (Eventually.of_forall fun n y _ => hd n y)
    (fun y _ => hF y) (mem_univ x)

/-- A zero-trace spatial jet has first derivative bounded by the strip length times the
bound on the second derivative. -/
theorem first_space_jet_abs_le_of_boundary_zero {D : Domain1D} {f : ℝ → ℝ} {B : ℝ}
    (J : StrongSpaceC2On D f) (hbc : f D.a = f D.b)
    (hB : ∀ x ∈ D.closed, |J.fxx x| ≤ B) : ∀ x ∈ D.closed, |J.fx x| ≤ B * D.length := by
  obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero D.hab J.continuousOn hbc (fun x hx =>
    (J.deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
  intro x hx
  have hc' : c ∈ D.closed := Ioo_subset_Icc_self hc
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB c hc')
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le J.deriv2
    (fun y hy => by simpa [Real.norm_eq_abs] using hB y hy) (convex_Icc D.a D.b) hc' hx
  rw [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at H
  exact H.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1, hc.2, show D.length = D.b-D.a from rfl],
    by linarith [hx.2, hc.1, show D.length = D.b-D.a from rfl]⟩) hb)

/-- Close the classical jets of the iteration from geometric contraction and the uniform
second-time-jet bound. No classical regularity of the uniform limit is assumed. -/
theorem periodic_iteration_classical_limit {D : Domain1D} {ν Λ T A B K : ℝ}
    {z : ℕ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hKΛ : K < Λ)
    (Z : ∀ n, PeriodicDirichletC22 D T (z n))
    (hZ : ∀ n x, x ∈ D.closed → ∀ t,
      (Z (n+1)).jet 1 0 x t - ν*(Z (n+1)).jet 0 2 x t + Λ*z (n+1) x t = F x t (z n x t))
    (hF : ∀ x ∈ D.closed, ∀ t p q, |F x t p - F x t q| ≤ K * |p-q|)
    (hinit : ∀ x ∈ D.closed, ∀ t, |z 1 x t - z 0 x t| ≤ A)
    (h2 : ∀ n x, x ∈ D.closed → ∀ t, |(Z n).jet 2 0 x t| ≤ B) :
    ∃ (u : ℝ → ℝ → ℝ) (U : ParabolicC21PeriodicOn D T u), (∀ t, u D.a t = 0 ∧ u D.b t = 0) ∧
      ∀ x ∈ D.closed, ∀ t, U.ut x t - ν*U.uxx x t + Λ*u x t = F x t (u x t) := by
  have ha : D.a ∈ D.closed := ⟨le_rfl, D.hab.le⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hinit D.a ha 0)
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hF D.a ha 0 1 0)
  have hΛ : 0 < Λ := lt_of_le_of_lt hK hKΛ
  let S := D.closed ×ˢ (univ : Set ℝ)
  let q := K/Λ
  let ρ := (1+q)/2
  have hq : 0 ≤ q := div_nonneg hK hΛ.le
  have hq' : q < 1 := (div_lt_iff₀ hΛ).mpr (by simpa using hKΛ)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  have hqd (n : ℕ) : q^n ≤ ρ^n := pow_le_pow_left₀ hq (by dsimp [ρ]; linarith) n
  let C := 2*A+2*B
  let E := (C + (Λ*ρ+K)*A)/ν
  let J := fun n => (Z n).toClassical
  let Fₓ := fun n (p : ℝ × ℝ) => (J n).ux p.1 p.2
  let Fₓₓ := fun n (p : ℝ × ℝ) => (J n).uxx p.1 p.2
  have h0 := periodic_linear_iteration_geometric hν hΛ hT J (fun n => (Z n).boundary)
    (fun n x hx t => hZ n x (Ioo_subset_Icc_self hx) t) (fun x hx => hF x (Ioo_subset_Icc_self hx)) hinit
  have ht := periodic_iteration_time_difference_abs_le Z hq h0 h2
  have hxx (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      |(J (n+2)).uxx x t - (J (n+1)).uxx x t| ≤ E * ρ^n := by
    have H₁ := hZ (n+1) x hx t
    have H₀ := hZ n x hx t
    have he : ν*((J (n+2)).uxx x t - (J (n+1)).uxx x t) =
        ((J (n+2)).ut x t - (J (n+1)).ut x t) + Λ*(z (n+2) x t-z (n+1) x t) -
          (F x t (z (n+1) x t)-F x t (z n x t)) := by
      change ν*((Z (n+1+1)).jet 0 2 x t - (Z (n+1)).jet 0 2 x t) =
        ((Z (n+1+1)).jet 1 0 x t - (Z (n+1)).jet 1 0 x t) + Λ*(z (n+1+1) x t-z (n+1) x t) - _
      linear_combination H₀ - H₁
    have hC : 0 ≤ C := by dsimp [C]; linarith [(abs_nonneg _).trans (h2 0 x hx t)]
    have hb₁ := (ht (n+1) x hx t)
    have hb₂ := (h0 (n+1) x hx t).trans (mul_le_mul_of_nonneg_right (hqd (n+1)) hA)
    have hb₃ := (hF x hx t _ _).trans (mul_le_mul_of_nonneg_left
        ((h0 n x hx t).trans (mul_le_mul_of_nonneg_right (hqd n) hA)) hK)
    have htri := (abs_sub ((J (n+2)).ut x t - (J (n+1)).ut x t + Λ*(z (n+2) x t-z (n+1) x t))
      (F x t (z (n+1) x t)-F x t (z n x t))).trans
      (add_le_add (abs_add_le ..) (le_refl _))
    have hmul : ν * |(J (n+2)).uxx x t - (J (n+1)).uxx x t| ≤
        C*ρ^(n+1) + Λ*(ρ^(n+1)*A) + K*(ρ^n*A) :=
      le_trans (by rw [← abs_of_pos hν, ← abs_mul, he]; exact htri)
      (add_le_add (add_le_add (show |(J (n+2)).ut x t-(J (n+1)).ut x t| ≤ C*ρ^(n+1) from hb₁)
        (by rw [abs_mul, abs_of_pos hΛ]; exact mul_le_mul_of_nonneg_left hb₂ hΛ.le)) hb₃)
    apply le_of_mul_le_mul_left _ hν
    calc
      _ ≤ C*ρ^(n+1) + Λ*(ρ^(n+1)*A) + K*(ρ^n*A) := hmul
      _ ≤ ν * (E * ρ^n) := by
        have he' : ν * (E * ρ^n) = (C + (Λ*ρ+K)*A) * ρ^n := by dsimp [E]; field_simp [hν.ne']
        rw [he']
        rw [pow_succ]
        nlinarith [mul_nonneg hC (mul_nonneg (pow_nonneg hρ n) (sub_nonneg.mpr hρ'.le))]
  have hxD (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      |(J (n+2)).ux x t - (J (n+1)).ux x t| ≤ (E * D.length) * ρ^n := by
    have H := first_space_jet_abs_le_of_boundary_zero
      ((classicalSub (J (n+2)) (J (n+1))).space t)
      (by simp [(Z (n+2)).boundary t, (Z (n+1)).boundary t])
      (fun y hy => hxx n y hy t) x hx
    exact H.trans_eq (by ring)
  have sq : Summable (fun n : ℕ => q^n) := summable_geometric_of_lt_one hq hq'
  have sr : Summable (fun n : ℕ => ρ^n) := summable_geometric_of_lt_one hρ hρ'
  obtain ⟨u, huc, hu⟩ := exists_uniform_limit_of_summable_differences (S := S)
    (fun n => (J n).continuous) (sq.mul_right A) (fun n p hp => by simpa [Real.norm_eq_abs] using h0 n p.1 hp.1 p.2)
  obtain ⟨ut, hutc, hut⟩ := exists_uniform_limit_of_summable_differences (S := S)
    (fun n => (J n).continuous_ut) (sr.mul_left C) (fun n p hp => by
      rw [Real.norm_eq_abs]
      exact ht n p.1 hp.1 p.2)
  obtain ⟨ux, huxc, hux⟩ := exists_uniform_limit_of_summable_differences (S := S) (f := fun n => Fₓ (n+1))
    (fun n => (J (n+1)).continuous_ux) (sr.mul_left (E * D.length)) (fun n p hp => by
      simpa [Fₓ, Real.norm_eq_abs] using hxD n p.1 hp.1 p.2)
  obtain ⟨uxx, huxxc, huxx⟩ := exists_uniform_limit_of_summable_differences (S := S) (f := fun n => Fₓₓ (n+1))
    (fun n => (J (n+1)).continuous_uxx) (sr.mul_left E) (fun n p hp => by
      simpa [Fₓₓ, Real.norm_eq_abs] using hxx n p.1 hp.1 p.2)
  have huv (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : Tendsto (fun n => z n x t) atTop (𝓝 (u (x,t))) :=
    hu.tendsto_at ⟨hx, trivial⟩
  have huv' (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : Tendsto (fun n => z (n+1) x t) atTop (𝓝 (u (x,t))) :=
    (huv x hx t).comp (tendsto_add_atTop_nat 1)
  have hb (t : ℝ) : u (D.a,t) = 0 ∧ u (D.b,t) = 0 := by
    constructor
    · apply tendsto_nhds_unique (huv D.a ⟨le_rfl, D.hab.le⟩ t)
      simpa only [(Z _).boundary t |>.1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · apply tendsto_nhds_unique (huv D.b ⟨D.hab.le, le_rfl⟩ t)
      simpa only [(Z _).boundary t |>.2] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  let U : ParabolicC21PeriodicOn D T (fun x t => u (x,t)) := {
    ux := fun x t => ux (x,t)
    uxx := fun x t => uxx (x,t)
    ut := fun x t => ut (x,t)
    continuous := huc
    continuous_ux := huxc
    continuous_uxx := huxxc
    continuous_ut := hutc
    periodic := fun x hx t => by
      apply tendsto_nhds_unique (huv x hx (t+T))
      convert huv x hx t using 1
      ext n
      exact (Z n).periodic x hx t
    space1 := fun x hx t => by
      apply hasDerivWithinAt_limit_of_uniform_deriv (f := fun n y => z (n+1) y t) (g := fun n y => (J (n+1)).ux y t)
        (fun n => continuousOn_space_slice (J (n+1)).continuous t)
        (fun n => continuousOn_space_slice (J (n+1)).continuous_ux t)
        (fun n y hy => (J (n+1)).space1 y hy t) (fun y hy => huv' y hy t) _ x hx
      exact (hux.comp (fun y : ℝ => (y,t))).mono (fun y hy => show (y,t) ∈ S from ⟨hy,trivial⟩)
    space2 := fun x hx t => by
      apply hasDerivWithinAt_limit_of_uniform_deriv (f := fun n y => (J (n+1)).ux y t)
        (g := fun n y => (J (n+1)).uxx y t)
        (fun n => continuousOn_space_slice (J (n+1)).continuous_ux t)
        (fun n => continuousOn_space_slice (J (n+1)).continuous_uxx t)
        (fun n y hy => (J (n+1)).space2 y hy t) (fun y hy => hux.tendsto_at ⟨hy, trivial⟩) _ x hx
      exact (huxx.comp (fun y : ℝ => (y,t))).mono (fun y hy => show (y,t) ∈ S from ⟨hy,trivial⟩)
    time := fun x hx t => by
      apply hasDerivAt_limit_of_uniform_deriv (f := fun n => z n x) (g := fun n => (J n).ut x)
        (fun n => (J n).time x hx) (huv x hx) _ t
      exact tendstoUniformlyOn_univ.mp ((hut.comp (fun s : ℝ => (x,s))).mono
        (fun s _ => show (x,s) ∈ S from ⟨hx,trivial⟩)) }
  refine ⟨fun x t => u (x,t), U, hb, fun x hx t => ?_⟩
  have hf : Continuous (F x t) := by
    refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε => ?_
    refine ⟨ε/(K+1), by positivity, fun q' hδ => ?_⟩
    rw [Real.dist_eq] at hδ ⊢
    refine (hF x hx t _ _).trans_lt ?_
    calc
      _ ≤ (K+1) * |q'-p| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < ε := by nlinarith [(lt_div_iff₀ (by positivity : 0 < K+1)).mp hδ]
  have hl := (((hut.tendsto_at (show (x,t) ∈ S from ⟨hx, trivial⟩)).comp (tendsto_add_atTop_nat 1)).sub
    ((tendsto_const_nhds (x := ν)).mul (huxx.tendsto_at (show (x,t) ∈ S from ⟨hx,trivial⟩)))).add
      ((tendsto_const_nhds (x := Λ)).mul (huv' x hx t))
  have hl' : Tendsto (fun n => (J (n+1)).ut x t - ν*(J (n+1)).uxx x t + Λ*z (n+1) x t) atTop
      (𝓝 (U.ut x t - ν*U.uxx x t + Λ*u (x,t))) := hl
  exact tendsto_nhds_unique hl' (by
    convert (hf.continuousAt.tendsto.comp (huv x hx t)) using 1
    ext n
    exact hZ n x hx t)

private def zeroC22 (D : Domain1D) (T : ℝ) : PeriodicDirichletC22 D T (fun _ _ => 0) where
  jet := fun _ _ _ _ => 0
  val := rfl
  continuous := fun _ _ _ _ => continuousOn_const
  space := fun _ _ _ _ x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt
  time := fun _ _ _ _ _ _ t => hasDerivAt_const t (0 : ℝ)
  periodic := fun _ _ _ => rfl
  boundary := fun _ => ⟨rfl, rfl⟩

/-- The nonlinear iteration converges in `C²,¹` when the shifted forcing preserves the
mixed jets and its time derivatives satisfy the two quantitative chain-rule bounds. -/
theorem periodic_semilinear_iteration {P : Parabolic1DProblem} {Λ T K C : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} (hT : 0 < T) (hKΛ : K < Λ)
    (hlip : ∀ x ∈ P.dom.closed, ∀ t p q, |F x t p-F x t q| ≤ K * |p-q|)
    (hF : ∀ {w : ℝ → ℝ → ℝ} (W : PeriodicDirichletC22 P.dom T w),
      ∃ H : PeriodicDirichletC22 P.dom T (fun x t => F x t (w x t)),
        ∀ x ∈ P.dom.closed, ∀ t,
          |H.jet 1 0 x t| ≤ C + K*|W.jet 1 0 x t| ∧
          |H.jet 2 0 x t| ≤ C*(1+|W.jet 1 0 x t|)^2 + K*|W.jet 2 0 x t|) :
    ∃ (u : ℝ → ℝ → ℝ) (U : ParabolicC21PeriodicOn P.dom T u), (∀ t, u P.dom.a t = 0 ∧ u P.dom.b t = 0) ∧
      ∀ x ∈ P.dom.closed, ∀ t, U.ut x t - P.nu*U.uxx x t + Λ*u x t = F x t (u x t) := by
  let D := P.dom
  have ha : D.a ∈ D.closed := ⟨le_rfl, D.hab.le⟩
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hlip D.a ha 0 1 0)
  have hΛ : 0 < Λ := lt_of_le_of_lt hK hKΛ
  have hC : 0 ≤ C := by
    obtain ⟨H, hH⟩ := hF (zeroC22 D T)
    have hb : |H.jet 1 0 D.a 0| ≤ C + K * |(0 : ℝ)| := (hH D.a ha 0).1
    simpa only [abs_zero, mul_zero, add_zero] using (abs_nonneg _).trans hb
  let V := (w : ℝ → ℝ → ℝ) × PeriodicDirichletC22 D T w
  let input (w : V) := Classical.choose (hF w.2)
  let output (w : V) := Classical.choose (fourierPeriodicSolver_timeJet_abs_le hΛ hT (input w))
  let step (w : V) : V := ⟨fourierPeriodicSolver P Λ T (fun x t => F x t (w.1 x t)), output w⟩
  let seq : ℕ → V := fun n => step^[n] ⟨fun _ _ => 0, zeroC22 D T⟩
  have hs (n : ℕ) : seq (n+1) = step (seq n) := Function.iterate_succ_apply' step n _
  let z := fun n => (seq n).1
  let Z : ∀ n, PeriodicDirichletC22 D T (z n) := fun n => (seq n).2
  let A₁ := C/(Λ-K)
  let A₂ := C*(1+A₁)^2/(Λ-K)
  have hd : 0 < Λ-K := sub_pos.mpr hKΛ
  have hA₁ : 0 ≤ A₁ := div_nonneg hC hd.le
  have hA₂ : 0 ≤ A₂ := div_nonneg (mul_nonneg hC (sq_nonneg _)) hd.le
  have hrec (w : V) := Classical.choose_spec (fourierPeriodicSolver_timeJet_abs_le hΛ hT (input w))
  have hin (w : V) := Classical.choose_spec (hF w.2)
  have hval (w : V) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      (step w).2.jet 1 0 x t - P.nu*(step w).2.jet 0 2 x t + Λ*(step w).1 x t = F x t (w.1 x t) := by
    have H := ((hrec w).1 0 (by decide) x hx t).unique ((output w).time 0 (by decide) 0 (by decide) x hx t)
    rw [(input w).val, (output w).val] at H
    change F x t (w.1 x t) + P.nu * (step w).2.jet 0 2 x t - Λ*(step w).1 x t = (step w).2.jet 1 0 x t at H
    linarith
  have hB (n : ℕ) : ∀ x ∈ D.closed, ∀ t, |(Z n).jet 1 0 x t| ≤ A₁ ∧ |(Z n).jet 2 0 x t| ≤ A₂ := by
    induction n with
    | zero =>
      intro x _ t
      change |(0 : ℝ)| ≤ A₁ ∧ |(0 : ℝ)| ≤ A₂
      simpa only [abs_zero] using And.intro hA₁ hA₂
    | succ n ih =>
      intro x hx t
      change |(seq (n+1)).2.jet 1 0 x t| ≤ A₁ ∧ |(seq (n+1)).2.jet 2 0 x t| ≤ A₂
      rw [hs n]
      have hr := (hrec (seq n)).2
      have hw₁ : ∀ y ∈ D.interior, ∀ s, |(input (seq n)).jet 1 0 y s| ≤ C + K*A₁ := by
        intro y hy s
        exact ((hin (seq n) y (Ioo_subset_Icc_self hy) s).1).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left ((ih y (Ioo_subset_Icc_self hy) s).1) hK) C)
      have hw₂ : ∀ y ∈ D.interior, ∀ s, |(input (seq n)).jet 2 0 y s| ≤ C*(1+A₁)^2 + K*A₂ := by
        intro y hy s
        have hy' := Ioo_subset_Icc_self hy
        have hI := ih y hy' s
        refine ((hin (seq n) y hy' s).2).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hI.2 hK))
        apply mul_le_mul_of_nonneg_left _ hC
        exact pow_le_pow_left₀ (by positivity) (add_le_add_right hI.1 1) 2
      have he₁ : (C+K*A₁)/Λ = A₁ := by dsimp [A₁]; field_simp [hd.ne', hΛ.ne']; ring
      have he₂ : (C*(1+A₁)^2+K*A₂)/Λ = A₂ := by dsimp only [A₂]; field_simp [hd.ne', hΛ.ne']; ring
      exact ⟨(hr 1 (by decide) _ hw₁ x hx t).trans_eq he₁,
        (hr 2 le_rfl _ hw₂ x hx t).trans_eq he₂⟩
  obtain ⟨A, _, hAb⟩ := periodic_strip_bound (f := fun x t => z 1 x t - z 0 x t) hT
    ((Z 1).toClassical.continuous.sub (Z 0).toClassical.continuous)
    (fun x hx t => congrArg₂ (·-·) ((Z 1).periodic x hx t) ((Z 0).periodic x hx t))
  refine periodic_iteration_classical_limit P.hnu hT hKΛ Z ?_ hlip hAb (fun n x hx t => (hB n x hx t).2)
  intro n x hx t
  change (seq (n+1)).2.jet 1 0 x t - P.nu*(seq (n+1)).2.jet 0 2 x t + Λ*(seq (n+1)).1 x t = _
  rw [hs n]
  exact hval (seq n) x hx t

/-- Ordered sub- and supersolutions of the unmodified equation trap any classical solution
of the saturated equation. On the trapped interval the original equation and uniqueness follow. -/
theorem truncated_periodic_recover {P : Parabolic1DProblem} {M r₀ Λ T : ℝ} {a b u : ℝ → ℝ → ℝ}
    (hr₀ : 0 < r₀) (hT : 0 < T)
    (hs : ∀ x ∈ P.dom.interior, ∀ t v, v ∈ Icc (-(M+1/2)) (M+1/2) →
      ∃ d ∈ Icc r₀ Λ, HasDerivAt (P.reaction x t) d v)
    (L : WeakParabolicPeriodicOn P.dom T a) (H : WeakParabolicPeriodicOn P.dom T b)
    (hL : L.ResidualLE (P := P) 0)
    (hH : ∀ x ∈ P.dom.interior, ∀ t, 0 ≤ P.stdResidual x t (b x t) (H.ut x t) (H.ux x t) (H.uxx x t))
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hlab : ∀ t, P.bcLeft.evalLeft (a P.dom.a t) (L.ux P.dom.a t) t ≤ 0 ∧
      0 ≤ P.bcLeft.evalLeft (b P.dom.a t) (H.ux P.dom.a t) t)
    (hrab : ∀ t, P.bcRight.evalRight (a P.dom.b t) (L.ux P.dom.b t) t ≤ 0 ∧
      0 ≤ P.bcRight.evalRight (b P.dom.b t) (H.ux P.dom.b t) t)
    (hbox : ∀ x ∈ P.dom.closed, ∀ t, a x t ∈ Icc (-M) M ∧ b x t ∈ Icc (-M) M)
    (hu : IsClassicalPeriodicSolution { P with reaction := truncatedReaction P.reaction r₀ M } T u) :
    IsClassicalPeriodicSolution P T u ∧
      (∀ x ∈ P.dom.closed, ∀ t, a x t ≤ u x t ∧ u x t ≤ b x t) ∧
      ∀ w, IsWeakPeriodicSolution P T w →
        (∀ x ∈ P.dom.closed, ∀ t, a x t ≤ w x t ∧ w x t ≤ b x t) →
        ∀ x ∈ P.dom.closed, ∀ t, w x t = u x t := by
  have hM : 0 ≤ M := by
    have hb := (hbox P.dom.a ⟨le_rfl, P.dom.hab.le⟩ 0).1
    linarith [hb.1, hb.2]
  let Q := { P with reaction := truncatedReaction P.reaction r₀ M }
  obtain ⟨U, hU, hUl, hUr⟩ := hu
  have hm (x : ℝ) (hx : x ∈ P.dom.interior) (t : ℝ) : StrictMono (Q.reaction x t) := by
    apply strictMono_of_deriv_pos
    intro v
    obtain ⟨d, hd, hder⟩ := truncatedReaction_hasDerivAt hM (fun w hw => hs x hx t w hw) v
    change 0 < deriv (truncatedReaction P.reaction r₀ M x t) v
    rw [hder.deriv]
    exact hr₀.trans_le hd.1
  have he (x t : ℝ) {v : ℝ} (hv : v ∈ Icc (-M) M) : Q.reaction x t v = P.reaction x t v :=
    truncatedReaction_eq _ _ hv
  have hrL : PeriodicResidualLE (P := Q) L U.toWeak := by
    constructor
    · intro x hx t
      change Q.stdResidual x t (a x t) (L.ut x t) (L.ux x t) (L.uxx x t) ≤
        Q.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t)
      rw [hU x hx t]
      dsimp only [Parabolic1DProblem.stdResidual]
      rw [he x t (hbox x (Ioo_subset_Icc_self hx) t).1]
      exact hL x hx t
    · intro t
      change P.bcLeft.evalLeft (a P.dom.a t) (L.ux P.dom.a t) t ≤ _
      exact (hlab t).1.trans_eq (hUl t).symm
    · intro t
      exact (hrab t).1.trans_eq (hUr t).symm
  have hrH : PeriodicResidualLE (P := Q) U.toWeak H := by
    constructor
    · intro x hx t
      change Q.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) ≤
        Q.stdResidual x t (b x t) (H.ut x t) (H.ux x t) (H.uxx x t)
      rw [hU x hx t]
      dsimp only [Parabolic1DProblem.stdResidual]
      rw [he x t (hbox x (Ioo_subset_Icc_self hx) t).2]
      exact hH x hx t
    · intro t
      exact (hUl t).le.trans ((hlab t).2)
    · intro t
      exact (hUr t).le.trans ((hrab t).2)
  have hp := parabolic_periodic_enclosure (P := Q) hT L U.toWeak H hl hr hrL hrH
    (fun x hx t hlt => hm x hx t hlt) (fun x hx t hlt => hm x hx t hlt)
  have hband (x : ℝ) (hx : x ∈ P.dom.closed) (t v : ℝ) (hab : a x t ≤ v ∧ v ≤ b x t) :
      v ∈ Icc (-M) M := ⟨(hbox x hx t).1.1.trans hab.1, hab.2.trans (hbox x hx t).2.2⟩
  refine ⟨⟨U, ?_, hUl, hUr⟩, hp, fun w hw hwp => ?_⟩
  · intro x hx t
    have H₀ := hU x hx t
    change Q.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) = 0 at H₀
    dsimp only [Parabolic1DProblem.stdResidual] at H₀
    rw [he x t (hband x (Ioo_subset_Icc_self hx) t _ (hp x (Ioo_subset_Icc_self hx) t))] at H₀
    exact H₀
  have hwq : IsWeakPeriodicSolution Q T w := by
    obtain ⟨W, hW, hWL, hWR⟩ := hw
    refine ⟨W, fun x hx t => ?_, hWL, hWR⟩
    dsimp only [Parabolic1DProblem.stdResidual]
    rw [he x t (hband x (Ioo_subset_Icc_self hx) t _ (hwp x (Ioo_subset_Icc_self hx) t))]
    exact hW x hx t
  exact parabolic_periodic_uniqueness (P := Q) hT hwq
    (IsClassicalPeriodicSolution.toWeak (P := Q) ⟨U,hU,hUl,hUr⟩) hl hr
    (fun x hx t hlt => hm x hx t hlt) (fun x hx t hlt => hm x hx t hlt)

/-- The Robin/Neumann branch is deliberately not certified by the Dirichlet machinery. -/
def dispatch_periodic_robin_existence_missing {P : Parabolic1DProblem} {T : ℝ}
    {α β : ℝ → ℝ → ℝ} : DispatchOutcome
      (∃ u, IsClassicalPeriodicSolution P T u ∧
        ∀ x ∈ P.dom.closed, ∀ t, α x t ≤ u x t ∧ u x t ≤ β x t) :=
  .missing .robinPeriodicExistenceEngine

/-- The nonzero normal derivative is an explicit routing test, not a no-solution proof. -/
theorem dispatch_periodic_robin_existence_missing_spec {P : Parabolic1DProblem} {T : ℝ}
    {α β : ℝ → ℝ → ℝ} (h : P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0) :
    (if P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0 then
      dispatch_periodic_robin_existence_missing (P := P) (T := T) (α := α) (β := β)
    else .missing (.witnessNotProvided "periodic Dirichlet data")) = .missing .robinPeriodicExistenceEngine := by
  rw [ite_eq_left h]
  rfl


end
end M7a1D

namespace M7a1D
open Set Filter Function MeasureTheory
open scoped Topology Interval Real
noncomputable section

/-! ## Mixed-jet closure and the periodic Dirichlet existence engine -/

private abbrev OnStrip (D : Domain1D) {E : Type*} [TopologicalSpace E] (f : ℝ → ℝ → E) :=
  ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ)

private theorem strip_time_continuous {D : Domain1D} {f : ℝ → ℝ → ℝ} (hf : OnStrip D f)
    {x : ℝ} (hx : x ∈ D.closed) : Continuous (f x) :=
  continuousOn_univ.mp <| hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, trivial⟩)

/-- Differentiate the compact time integral in space, including at the endpoints.
Uniform continuity of the spatial derivative controls the remainder simultaneously in time. -/
private theorem strip_integral_hasDerivWithinAt {D : Domain1D} {f g : ℝ → ℝ → ℝ}
    (hf : OnStrip D f) (hg : OnStrip D g)
    (hd : ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => f y t) (g x t) D.closed x)
    (a b x : ℝ) (hx : x ∈ D.closed) :
    HasDerivWithinAt (fun y => ∫ t in a..b, f y t) (∫ t in a..b, g x t) D.closed x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let C := |b-a| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : IsCompact (D.closed ×ˢ uIcc a b) := isCompact_Icc.prod isCompact_Icc
  have hu := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous
      (hg.mono (prod_mono_right (subset_univ _))))
  obtain ⟨δ, hδ, hδg⟩ := hu (ε / C) (div_pos hε hC)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hy hyδ
  have hnear : dist y x < δ := hyδ
  have hrem (t : ℝ) (ht : t ∈ uIcc a b) : ‖f y t - f x t - (y-x) * g x t‖ ≤ (ε/C)*‖y-x‖ := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => f z t - z * g x t) (f' := fun z => g z t - g x t)
      (s := D.closed ∩ Metric.ball x δ) (C := ε/C)
      (fun z hz => by
        simpa only [one_mul, Pi.sub_def, id_eq] using (((hd z hz.1 t).sub
          (((hasDerivAt_id z).mul_const (g x t)).hasDerivWithinAt)).mono
            (inter_subset_left : D.closed ∩ Metric.ball x δ ⊆ D.closed)))
      (fun z hz => (by
        have H' := hδg (z,t) ⟨hz.1,ht⟩ (x,t) ⟨hx,ht⟩ (by
          simpa [Prod.dist_eq, dist_self, max_lt_iff, hδ] using hz.2)
        exact le_of_lt (by simpa only [Real.dist_eq, Real.norm_eq_abs] using H')))
      ((convex_Icc _ _).inter (convex_ball _ _)) ⟨hx, Metric.mem_ball_self hδ⟩ ⟨hy,hnear⟩
    convert H using 2
    ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (fun t ht => hrem t (uIoc_subset_uIcc ht))
  rw [intervalIntegral.integral_sub ((strip_time_continuous hf hy).intervalIntegrable a b |>.sub
    ((strip_time_continuous hf hx).intervalIntegrable a b))
      (((strip_time_continuous hg hx).const_mul (y-x)).intervalIntegrable a b),
    intervalIntegral.integral_sub ((strip_time_continuous hf hy).intervalIntegrable a b)
      ((strip_time_continuous hf hx).intervalIntegrable a b), intervalIntegral.integral_const_mul] at hI
  refine hI.trans ?_
  calc
    _ = (ε / C * |b-a|) * ‖y-x‖ := by ring
    _ ≤ ε * ‖y-x‖ := mul_le_mul_of_nonneg_right
      (calc
        _ ≤ ε / C * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (div_nonneg hε.le hC.le)
        _ = ε := div_mul_cancel₀ _ hC.ne') (norm_nonneg _)

/-- Differentiate the time-increment identity in space, then apply the time FTC. -/
private theorem strip_time_of_space {D : Domain1D} {f fx g gx : ℝ → ℝ → ℝ}
    (hg : OnStrip D g) (hgx : OnStrip D gx)
    (ht : ∀ x ∈ D.closed, ∀ t, HasDerivAt (f x) (g x t) t)
    (hfx : ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => f y t) (fx x t) D.closed x)
    (hgx' : ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => g y t) (gx x t) D.closed x)
    (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : HasDerivAt (fx x) (gx x t) t := by
  have h (s : ℝ) : fx x s - fx x t = ∫ r in t..s, gx x r := by
    have hi := strip_integral_hasDerivWithinAt hg hgx hgx' t s x hx
    have he (y : ℝ) (hy : y ∈ D.closed) : f y s - f y t = ∫ r in t..s, g y r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => ht y hy r)
        ((strip_time_continuous hg hy).intervalIntegrable t s)).symm
    have hd := (hi.congr he (he x hx)).derivWithin (uniqueDiffOn_Icc D.hab x hx)
    rw [← hd]
    symm
    exact ((hfx x hx s).sub (hfx x hx t)).derivWithin (uniqueDiffOn_Icc D.hab x hx)
  have hc := strip_time_continuous hgx hx
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const (fx x t)
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by linarith [h s]

private structure SpaceStripJet (D : Domain1D) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  jet : ℕ → ℝ → ℝ → E
  cont : ∀ m ≤ 2, OnStrip D (jet m)
  dx : ∀ m < 2, ∀ x ∈ D.closed, ∀ t,
    HasDerivWithinAt (fun y => jet m y t) (jet (m+1) x t) D.closed x

private def mkSpaceStripJet {D : Domain1D} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f₁ f₂ : ℝ → ℝ → E} (h₀ : OnStrip D f) (h₁ : OnStrip D f₁) (h₂ : OnStrip D f₂)
    (d₀ : ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => f y t) (f₁ x t) D.closed x)
    (d₁ : ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => f₁ y t) (f₂ x t) D.closed x) :
    SpaceStripJet D E where
  jet m := match m with | 0 => f | 1 => f₁ | _ => f₂
  cont m hm := by interval_cases m <;> assumption
  dx m hm := by interval_cases m <;> assumption

private def SpaceStripJet.map {D : Domain1D} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (U : SpaceStripJet D E) {f : E → G}
    (hf : ContDiff ℝ 2 f) : SpaceStripJet D G := by
  let df := fderiv ℝ f
  let ddf := fderiv ℝ df
  have hdf : ContDiff ℝ 1 df := hf.fderiv_right (by decide)
  have hddf : Continuous ddf := (hdf.fderiv_right (m := 0) (by decide)).continuous
  have h₀ := U.cont 0 (by decide)
  have h₁ := U.cont 1 (by decide)
  have h₂ := U.cont 2 le_rfl
  have hc₀ := hf.continuous.comp_continuousOn h₀
  have hc₁ := (hdf.continuous.comp_continuousOn h₀).clm_apply h₁
  have hc₂ := (((hddf.comp_continuousOn h₀).clm_apply h₁).clm_apply h₁).add
    ((hdf.continuous.comp_continuousOn h₀).clm_apply h₂)
  refine mkSpaceStripJet (f := fun x t => f (U.jet 0 x t))
    (f₁ := fun x t => df (U.jet 0 x t) (U.jet 1 x t))
    (f₂ := fun x t => ddf (U.jet 0 x t) (U.jet 1 x t) (U.jet 1 x t) + df (U.jet 0 x t) (U.jet 2 x t)) hc₀ hc₁ hc₂ (fun x hx t => ?_) (fun x hx t => ?_)
  · exact (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivWithinAt x (U.dx 0 (by decide) x hx t)
  · exact ((hdf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivWithinAt x
      (U.dx 0 (by decide) x hx t)).clm_apply (U.dx 1 (by decide) x hx t)

private def SpaceStripJet.pair {D : Domain1D} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (U : SpaceStripJet D E) (V : SpaceStripJet D G) :
    SpaceStripJet D (E × G) where
  jet m x t := (U.jet m x t, V.jet m x t)
  cont m hm := (U.cont m hm).prodMk (V.cont m hm)
  dx m hm x hx t := (U.dx m hm x hx t).prodMk (V.dx m hm x hx t)

private structure StripJet (D : Domain1D) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  row : ℕ → SpaceStripJet D E
  dt : ∀ j < 2, ∀ x ∈ D.closed, ∀ t,
    HasDerivAt ((row j).jet 0 x) ((row (j+1)).jet 0 x t) t

private theorem StripJet.allDt {D : Domain1D} (U : StripJet D ℝ) {j m : ℕ} (hj : j < 2) (hm : m ≤ 2)
    (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
    HasDerivAt ((U.row j).jet m x) ((U.row (j+1)).jet m x t) t := by
  induction m generalizing x t with
  | zero => exact U.dt j hj x hx t
  | succ m ih =>
    have h : m < 2 := hm
    exact strip_time_of_space ((U.row (j+1)).cont m (by omega)) ((U.row (j+1)).cont (m+1) hm)
      (fun y hy s => ih (by omega) y hy s) ((U.row j).dx m h) ((U.row (j+1)).dx m h) x hx t

private def StripJet.pair {D : Domain1D} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (U : StripJet D E) (V : StripJet D G) : StripJet D (E × G) where
  row j := (U.row j).pair (V.row j)
  dt j hj x hx t := (U.dt j hj x hx t).prodMk (V.dt j hj x hx t)

/-- Construct time rows by the chain rule, then take two spatial derivatives of each row. -/
private def StripJet.map {D : Domain1D} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (U : StripJet D E) {f : E → G}
    (hf : ContDiff ℝ 4 f) : StripJet D G := by
  let df := fderiv ℝ f
  let ddf := fderiv ℝ df
  have hdf : ContDiff ℝ 3 df := hf.fderiv_right (by decide)
  have hddf : ContDiff ℝ 2 ddf := hdf.fderiv_right (by decide)
  let f₁ : E × E → G := fun p => df p.1 p.2
  let f₂ : (E × E) × E → G := fun p => ddf p.1.1 p.1.2 p.1.2 + df p.1.1 p.2
  have hc₁ : ContDiff ℝ 2 f₁ := ((hdf.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).comp contDiff_fst).clm_apply contDiff_snd
  have hc₂ : ContDiff ℝ 2 f₂ :=
    (((hddf.comp (contDiff_fst.comp contDiff_fst)).clm_apply (contDiff_snd.comp contDiff_fst)).clm_apply
      (contDiff_snd.comp contDiff_fst)).add
        (((hdf.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).comp (contDiff_fst.comp contDiff_fst)).clm_apply contDiff_snd)
  refine ⟨(fun j => match j with
    | 0 => (U.row 0).map (hf.of_le (by decide))
    | 1 => ((U.row 0).pair (U.row 1)).map hc₁
    | _ => (((U.row 0).pair (U.row 1)).pair (U.row 2)).map hc₂), ?_⟩
  intro j hj x hx t
  interval_cases j
  · exact (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (U.dt 0 (by decide) x hx t)
  · exact ((hdf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (U.dt 0 (by decide) x hx t)).clm_apply (U.dt 1 (by decide) x hx t)


private theorem iteratedDeriv_hasDerivAt_of_lt {f : ℝ → ℝ} {n k : ℕ}
    (hf : ContDiff ℝ (n : WithTop ℕ∞) f) (hk : k < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_nat_iff_iteratedDeriv.mp hf).2 k hk x).hasDerivAt

private def separatedJets {ι : Type*} [Fintype ι] (A B : ι → ℝ → ℝ)
    (j m : ℕ) (x t : ℝ) : ℝ :=
  ∑ i, iteratedDeriv m (A i) x * iteratedDeriv j (B i) t

private theorem separatedJets_dx {ι : Type*} [Fintype ι] {A B : ι → ℝ → ℝ} {n : ℕ}
    (hA : ∀ i, ContDiff ℝ (n : WithTop ℕ∞) (A i)) (j : ℕ) {m : ℕ} (hm : m < n) (x t : ℝ) :
    HasDerivAt (fun y => separatedJets A B j m y t) (separatedJets A B j (m+1) x t) x :=
  HasDerivAt.fun_sum fun i _ => (iteratedDeriv_hasDerivAt_of_lt (hA i) hm x).mul_const _

private theorem separatedJets_dt {ι : Type*} [Fintype ι] {A B : ι → ℝ → ℝ} {n : ℕ}
    (hB : ∀ i, ContDiff ℝ (n : WithTop ℕ∞) (B i)) {j : ℕ} (hj : j < n) (m : ℕ) (x t : ℝ) :
    HasDerivAt (separatedJets A B j m x) (separatedJets A B (j+1) m x t) t :=
  HasDerivAt.fun_sum fun i _ => (iteratedDeriv_hasDerivAt_of_lt (hB i) hj t).const_mul _

private def separatedStrip {ι : Type*} [Fintype ι] (D : Domain1D) {A B : ι → ℝ → ℝ} {k l : ℕ}
    (hA : ∀ i, ContDiff ℝ ((l+2 : ℕ) : WithTop ℕ∞) (A i))
    (hB : ∀ i, ContDiff ℝ ((k+2 : ℕ) : WithTop ℕ∞) (B i)) : StripJet D ℝ where
  row j := by
    by_cases hj : j ≤ 2
    · refine ⟨(fun m => separatedJets A B (k+j) (l+m)), ?_, ?_⟩
      · intro m hm
        exact (continuous_finsetSum _ (fun i _ =>
          (((hA i).continuous_iteratedDeriv (l+m) (by exact_mod_cast Nat.add_le_add_left hm l)).comp continuous_fst).mul
            (((hB i).continuous_iteratedDeriv (k+j) (by exact_mod_cast Nat.add_le_add_left hj k)).comp continuous_snd))).continuousOn
      · intro m hm x _ t
        exact (separatedJets_dx hA (k+j) (show l+m < l+2 by omega) x t).hasDerivWithinAt
    · exact mkSpaceStripJet (f := fun _ _ => 0) (f₁ := fun _ _ => 0) (f₂ := fun _ _ => 0)
        continuousOn_const continuousOn_const continuousOn_const
        (fun x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
        (fun x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
  dt j hj x _ t := by
    simp only [dite_eq_left (show j ≤ 2 by omega), dite_eq_left (show j+1 ≤ 2 by omega)]
    exact separatedJets_dt hB (show k+j < k+2 by omega) (l+0) x t

private def coordX (D : Domain1D) : StripJet D ℝ :=
  ⟨fun j => if j = 0 then
    mkSpaceStripJet (f := fun x _ => x) (f₁ := fun _ _ => 1) (f₂ := fun _ _ => 0)
      continuous_fst.continuousOn continuousOn_const continuousOn_const
      (fun x _ _ => (hasDerivAt_id x).hasDerivWithinAt)
      (fun x _ _ => (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt)
    else mkSpaceStripJet (f := fun _ _ => 0) (f₁ := fun _ _ => 0) (f₂ := fun _ _ => 0)
      continuousOn_const continuousOn_const continuousOn_const
      (fun x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
      (fun x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt), by
    intro j hj x _ t
    interval_cases j
    · exact hasDerivAt_const t x
    · exact hasDerivAt_const t (0 : ℝ)⟩

private def coordT (D : Domain1D) : StripJet D ℝ :=
  ⟨fun j => match j with
    | 0 => mkSpaceStripJet (f := fun _ t => t) (f₁ := fun _ _ => 0) (f₂ := fun _ _ => 0)
        continuous_snd.continuousOn continuousOn_const continuousOn_const
        (fun x _ t => (hasDerivAt_const x t).hasDerivWithinAt)
        (fun x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
    | j+1 => mkSpaceStripJet (f := fun _ _ => if j = 0 then 1 else 0)
        (f₁ := fun _ _ => 0) (f₂ := fun _ _ => 0)
        continuousOn_const continuousOn_const continuousOn_const
        (fun x _ _ => (hasDerivAt_const x _).hasDerivWithinAt)
        (fun x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt), by
    intro j hj _ _ t
    interval_cases j
    · exact hasDerivAt_id t
    · exact hasDerivAt_const t (1 : ℝ)⟩

private def liftFactorX (P : Parabolic1DProblem) (i : Fin 4) (x : ℝ) : ℝ :=
  ![fun x => 1 - (x-P.dom.a)/P.dom.length, fun x => (x-P.dom.a)/P.dom.length,
    liftShapeLeft P, liftShapeRight P] i x

private def liftFactorT (P : Parabolic1DProblem) (i : Fin 4) (t : ℝ) : ℝ :=
  ![P.bcLeft.g, P.bcRight.g,
    fun t => P.source P.dom.a t - P.reaction P.dom.a t (P.bcLeft.g t) - deriv P.bcLeft.g t,
    fun t => P.source P.dom.b t - P.reaction P.dom.b t (P.bcRight.g t) - deriv P.bcRight.g t] i t

private theorem liftFactorX_smooth (P : Parabolic1DProblem) (i : Fin 4) :
    ContDiff ℝ 4 (liftFactorX P i) := by
  let s := fun x : ℝ => (x-P.dom.a)/P.dom.length
  have hs : ContDiff ℝ 4 s := by dsimp [s]; fun_prop
  fin_cases i
  · exact contDiff_const.sub hs
  · exact hs
  · exact contDiff_const.mul (((contDiff_const.mul hs).sub (contDiff_const.mul (hs.pow 2))).add (hs.pow 3))
  · exact contDiff_const.mul (hs.sub (hs.pow 3))

private theorem liftFactorT_smooth (P : Parabolic1DProblem)
    (hr : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => P.reaction p.1.1 p.1.2 p.2))
    (hs : ContDiff ℝ 4 (fun p : ℝ × ℝ => P.source p.1 p.2))
    (ha : ContDiff ℝ 4 P.bcLeft.g) (hb : ContDiff ℝ 4 P.bcRight.g) (i : Fin 4) :
    ContDiff ℝ 3 (liftFactorT P i) := by
  have h (x : ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ 4 g) :
      ContDiff ℝ 3 (fun t => P.source x t - P.reaction x t (g t) - deriv g t) := by
    have hx : ContDiff ℝ 4 (fun t : ℝ => (x,t)) := contDiff_const.prodMk contDiff_id
    have hs' := hs.comp hx
    have hr' := hr.comp (hx.prodMk hg)
    exact ((hs'.sub hr').of_le (by decide : (3 : WithTop ℕ∞) ≤ 4)).sub hg.deriv'
  fin_cases i
  · exact ha.of_le (by decide)
  · exact hb.of_le (by decide)
  · exact h P.dom.a P.bcLeft.g ha
  · exact h P.dom.b P.bcRight.g hb

private theorem periodic_iteratedDeriv {f : ℝ → ℝ} {T : ℝ} (hp : Periodic f T) (j : ℕ) :
    Periodic (iteratedDeriv j f) T := by
  intro t
  have h := congrFun (iteratedDeriv_comp_add_const (f := f) (n := j) (s := T)) t
  rw [show (fun t => f (t+T)) = f from funext hp] at h
  exact h.symm

private theorem liftFactorT_periodic (P : Parabolic1DProblem) {T : ℝ}
    (hr : ∀ x v, Periodic (fun t => P.reaction x t v) T)
    (hs : ∀ x, Periodic (P.source x) T) (ha : Periodic P.bcLeft.g T) (hb : Periodic P.bcRight.g T)
    (i : Fin 4) : Periodic (liftFactorT P i) T := by
  have h (x : ℝ) (g : ℝ → ℝ) (hg : Periodic g T) :
      Periodic (fun t => P.source x t - P.reaction x t (g t) - deriv g t) T := by
    intro t
    change P.source x (t+T) - P.reaction x (t+T) (g (t+T)) - deriv g (t+T) = _
    have hd : Periodic (deriv g) T := by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using periodic_iteratedDeriv hg 1
    have hr' : P.reaction x (t+T) (g t) = P.reaction x t (g t) := hr x (g t) t
    rw [hg t, hs x t, hr', hd t]
  fin_cases i
  · exact ha
  · exact hb
  · exact h P.dom.a P.bcLeft.g ha
  · exact h P.dom.b P.bcRight.g hb

private theorem lift_eq_separated (P : Parabolic1DProblem) :
    dirichletLift P = separatedJets (liftFactorX P) (liftFactorT P) 0 0 := by
  ext x t
  simp only [separatedJets, iteratedDeriv_zero, Fin.sum_univ_four]
  unfold dirichletLift
  change _ = (1 - (x-P.dom.a)/P.dom.length) * P.bcLeft.g t +
    (x-P.dom.a)/P.dom.length * P.bcRight.g t +
    liftShapeLeft P x * (P.source P.dom.a t - P.reaction P.dom.a t (P.bcLeft.g t) - deriv P.bcLeft.g t) +
    liftShapeRight P x * (P.source P.dom.b t - P.reaction P.dom.b t (P.bcRight.g t) - deriv P.bcRight.g t)
  simp only [mul_comm (liftShapeLeft P x), mul_comm (liftShapeRight P x)]
  rfl

private theorem separated_lift_t_eq (P : Parabolic1DProblem)
    (hT : ∀ i, ContDiff ℝ 3 (liftFactorT P i)) (x t : ℝ) :
    deriv (dirichletLift P x) t = separatedJets (liftFactorX P) (liftFactorT P) 1 0 x t := by
  rw [lift_eq_separated]
  exact (separatedJets_dt hT (j := 0) (by decide) 0 x t).deriv

private theorem separated_lift_xx_eq (P : Parabolic1DProblem) (x t : ℝ) :
    deriv (deriv (fun y => dirichletLift P y t)) x = separatedJets (liftFactorX P) (liftFactorT P) 0 2 x t := by
  simp only [lift_eq_separated]
  have he : deriv (fun y => separatedJets (liftFactorX P) (liftFactorT P) 0 0 y t) =
      fun y => separatedJets (liftFactorX P) (liftFactorT P) 0 1 y t :=
    funext fun y => (separatedJets_dx (liftFactorX_smooth P) 0 (m := 0) (by decide) y t).deriv
  rw [he]
  exact (separatedJets_dx (liftFactorX_smooth P) 0 (m := 1) (by decide) x t).deriv

private theorem separatedJets_periodic {ι : Type*} [Fintype ι] {A B : ι → ℝ → ℝ} {T : ℝ}
    (hp : ∀ i, Periodic (B i) T) (j m : ℕ) (x : ℝ) : Periodic (separatedJets A B j m x) T := by
  intro t
  exact Finset.sum_congr rfl fun i _ => congrArg (iteratedDeriv m (A i) x * ·) (periodic_iteratedDeriv (hp i) j t)

private def StripJet.add {D : Domain1D} (U V : StripJet D ℝ) : StripJet D ℝ where
  row j := {
    jet := fun m x t => (U.row j).jet m x t + (V.row j).jet m x t
    cont := fun m hm => ((U.row j).cont m hm).add ((V.row j).cont m hm)
    dx := fun m hm x hx t => ((U.row j).dx m hm x hx t).add ((V.row j).dx m hm x hx t) }
  dt j hj x hx t := (U.dt j hj x hx t).add (V.dt j hj x hx t)

private def StripJet.sub {D : Domain1D} (U V : StripJet D ℝ) : StripJet D ℝ where
  row j := {
    jet := fun m x t => (U.row j).jet m x t - (V.row j).jet m x t
    cont := fun m hm => ((U.row j).cont m hm).sub ((V.row j).cont m hm)
    dx := fun m hm x hx t => ((U.row j).dx m hm x hx t).sub ((V.row j).dx m hm x hx t) }
  dt j hj x hx t := (U.dt j hj x hx t).sub (V.dt j hj x hx t)

private def StripJet.scale {D : Domain1D} (c : ℝ) (U : StripJet D ℝ) : StripJet D ℝ where
  row j := {
    jet := fun m x t => c * (U.row j).jet m x t
    cont := fun m hm => continuousOn_const.mul ((U.row j).cont m hm)
    dx := fun m hm x hx t => ((U.row j).dx m hm x hx t).const_mul c }
  dt j hj x hx t := (U.dt j hj x hx t).const_mul c

private def StripJet.ofDirichlet {D T f} (W : PeriodicDirichletC22 D T f) : StripJet D ℝ where
  row j := if hj : j ≤ 2 then ⟨W.jet j, W.continuous j hj, W.space j hj⟩ else
    mkSpaceStripJet (f := fun _ _ => 0) (f₁ := fun _ _ => 0) (f₂ := fun _ _ => 0)
        continuousOn_const continuousOn_const continuousOn_const
        (fun x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
        (fun x _ _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
  dt j hj x hx t := by
    simpa only [dite_eq_left (show j ≤ 2 by omega), dite_eq_left (show j+1 ≤ 2 by omega)] using
      W.time j hj 0 (by decide) x hx t

private theorem StripJet.jet_periodic {D T} (U : StripJet D ℝ)
    (hp : ∀ x ∈ D.closed, Periodic ((U.row 0).jet 0 x) T) {j m : ℕ} (hj : j ≤ 2) (hm : m ≤ 2)
    (x : ℝ) (hx : x ∈ D.closed) : Periodic ((U.row j).jet m x) T := by
  have h₀ (y : ℝ) (hy : y ∈ D.closed) : Periodic ((U.row j).jet 0 y) T := by
    induction j with
    | zero => exact hp y hy
    | succ j ih =>
      have hp' : Periodic ((U.row j).jet 0 y) T := ih (by omega)
      rw [show (U.row (j+1)).jet 0 y = deriv ((U.row j).jet 0 y) from
        funext fun s => (U.dt j (by omega) y hy s).deriv.symm]
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using periodic_iteratedDeriv hp' 1
  induction m generalizing x with
  | zero => exact h₀ x hx
  | succ m ih =>
    intro t
    have H := (U.row j).dx m (by omega) x hx (t+T)
    have I := (U.row j).dx m (by omega) x hx t
    exact ((H.congr (fun y hy => (ih (by omega) y hy t).symm)
      (ih (by omega) x hx t).symm).derivWithin (uniqueDiffOn_Icc D.hab x hx)).symm.trans
        (I.derivWithin (uniqueDiffOn_Icc D.hab x hx))

private theorem strip_abs_bound {D : Domain1D} {T : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T) (hc : OnStrip D f)
    (hp : ∀ x ∈ D.closed, Periodic (f x) T) : ∃ C ≥ 0, ∀ x ∈ D.closed, ∀ t, |f x t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    (hc.mono (prod_mono_right (subset_univ _)))
  refine ⟨max C 0, le_max_right _ _, fun x hx t => ?_⟩
  obtain ⟨s, hs, hts⟩ := (hp x hx).exists_mem_Ico₀ hT t
  rw [hts, ← Real.norm_eq_abs]
  exact (hC (x,s) ⟨hx, Ico_subset_Icc_self hs⟩).trans (le_max_left _ _)

/-- The nine continuous, periodic mixed jets of a function on the closed strip. -/
structure PeriodicC22On (D : Domain1D) (T : ℝ) (f : ℝ → ℝ → ℝ) where
  jet : ℕ → ℕ → ℝ → ℝ → ℝ
  val : jet 0 0 = f
  continuous : ∀ j ≤ 2, ∀ m ≤ 2, ContinuousOn (fun p : ℝ × ℝ => jet j m p.1 p.2) (D.closed ×ˢ univ)
  space : ∀ j ≤ 2, ∀ m < 2, ∀ x ∈ D.closed, ∀ t,
    HasDerivWithinAt (fun y => jet j m y t) (jet j (m+1) x t) D.closed x
  time : ∀ j < 2, ∀ m ≤ 2, ∀ x ∈ D.closed, ∀ t,
    HasDerivAt (jet j m x) (jet (j+1) m x t) t
  periodic : ∀ j ≤ 2, ∀ m ≤ 2, ∀ x ∈ D.closed, Periodic (jet j m x) T

/-- Each of the nine jets is bounded uniformly in space and time. -/
theorem PeriodicC22On.jet_bounded {D T f} (J : PeriodicC22On D T f) (hT : 0 < T)
    {j m : ℕ} (hj : j ≤ 2) (hm : m ≤ 2) : ∃ C ≥ 0, ∀ x ∈ D.closed, ∀ t, |J.jet j m x t| ≤ C :=
  strip_abs_bound hT (J.continuous j hj m hm) (J.periodic j hj m hm)

private def StripJet.certify {D T f} (U : StripJet D ℝ) (he : (U.row 0).jet 0 = f)
    (hp : ∀ x ∈ D.closed, Periodic (f x) T) : PeriodicC22On D T f where
  jet j := (U.row j).jet
  val := he
  continuous j _ := (U.row j).cont
  space j _ := (U.row j).dx
  time _ hj _ hm := U.allDt hj hm
  periodic _ hj _ hm := U.jet_periodic (he ▸ hp) hj hm

private def smoothLiftJet (Q : Parabolic1DProblem)
    (hB : ∀ i, ContDiff ℝ 3 (liftFactorT Q i)) : StripJet Q.dom ℝ :=
  separatedStrip Q.dom (k := 0) (l := 0) (fun i => (liftFactorX_smooth Q i).of_le (by decide))
    (fun i => (hB i).of_le (by decide))

private def smoothLiftTimeJet (Q : Parabolic1DProblem)
    (hB : ∀ i, ContDiff ℝ 3 (liftFactorT Q i)) : StripJet Q.dom ℝ :=
  separatedStrip Q.dom (k := 1) (l := 0) (fun i => (liftFactorX_smooth Q i).of_le (by decide)) hB

private def smoothLiftSecondJet (Q : Parabolic1DProblem)
    (hB : ∀ i, ContDiff ℝ 3 (liftFactorT Q i)) : StripJet Q.dom ℝ :=
  separatedStrip Q.dom (k := 0) (l := 2) (liftFactorX_smooth Q) (fun i => (hB i).of_le (by decide))

private def sourceJet (Q : Parabolic1DProblem) (hs : ContDiff ℝ 4 (fun p : ℝ × ℝ => Q.source p.1 p.2)) :
    StripJet Q.dom ℝ := ((coordX Q.dom).pair (coordT Q.dom)).map hs

private def liftSourceJet (Q : Parabolic1DProblem) (r₀ : ℝ)
    (hB : ∀ i, ContDiff ℝ 3 (liftFactorT Q i)) (hs : ContDiff ℝ 4 (fun p : ℝ × ℝ => Q.source p.1 p.2)) :
    StripJet Q.dom ℝ :=
  ((sourceJet Q hs).sub ((smoothLiftTimeJet Q hB).sub ((smoothLiftSecondJet Q hB).scale Q.nu))).sub
    ((smoothLiftJet Q hB).scale r₀)

private theorem smoothLiftJet_val (Q : Parabolic1DProblem) (hB : ∀ i, ContDiff ℝ 3 (liftFactorT Q i)) :
    ((smoothLiftJet Q hB).row 0).jet 0 = dirichletLift Q := (lift_eq_separated Q).symm

private theorem smoothLiftTimeJet_val (Q : Parabolic1DProblem) (hB : ∀ i, ContDiff ℝ 3 (liftFactorT Q i)) :
    ((smoothLiftTimeJet Q hB).row 0).jet 0 = fun x t => deriv (dirichletLift Q x) t :=
  funext fun x => funext fun t => (separated_lift_t_eq Q hB x t).symm

private theorem smoothLiftSecondJet_val (Q : Parabolic1DProblem) (hB : ∀ i, ContDiff ℝ 3 (liftFactorT Q i)) :
    ((smoothLiftSecondJet Q hB).row 0).jet 0 = fun x t => deriv (deriv (fun y => dirichletLift Q y t)) x :=
  funext fun x => funext fun t => (separated_lift_xx_eq Q x t).symm

private theorem liftSourceJet_val (Q : Parabolic1DProblem) (r₀ : ℝ) (hB : ∀ i, ContDiff ℝ 3 (liftFactorT Q i))
    (hs : ContDiff ℝ 4 (fun p : ℝ × ℝ => Q.source p.1 p.2)) :
    ((liftSourceJet Q r₀ hB hs).row 0).jet 0 = fun x t => Q.source x t -
      (deriv (dirichletLift Q x) t - Q.nu * deriv (deriv (fun y => dirichletLift Q y t)) x) -
      r₀ * dirichletLift Q x t := by
  ext x t
  change Q.source x t - (((smoothLiftTimeJet Q hB).row 0).jet 0 x t -
    Q.nu * ((smoothLiftSecondJet Q hB).row 0).jet 0 x t) - r₀ * ((smoothLiftJet Q hB).row 0).jet 0 x t = _
  rw [smoothLiftTimeJet_val, smoothLiftSecondJet_val, smoothLiftJet_val]

/-- The polynomial lift, its first time derivative, its second space derivative, and the
state-independent shifted source all have nine periodic, continuous mixed jets. -/
theorem dirichletLift_c22 (Q : Parabolic1DProblem) (T r₀ : ℝ)
    (hr : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => Q.reaction p.1.1 p.1.2 p.2))
    (hs : ContDiff ℝ 4 (fun p : ℝ × ℝ => Q.source p.1 p.2))
    (ha : ContDiff ℝ 4 Q.bcLeft.g) (hb : ContDiff ℝ 4 Q.bcRight.g)
    (hrp : ∀ x v, Periodic (fun t => Q.reaction x t v) T) (hsp : ∀ x, Periodic (Q.source x) T)
    (hap : Periodic Q.bcLeft.g T) (hbp : Periodic Q.bcRight.g T) :
    Nonempty (PeriodicC22On Q.dom T (dirichletLift Q)) ∧
    Nonempty (PeriodicC22On Q.dom T (fun x t => deriv (dirichletLift Q x) t)) ∧
    Nonempty (PeriodicC22On Q.dom T (fun x t => deriv (deriv (fun y => dirichletLift Q y t)) x)) ∧
    Nonempty (PeriodicC22On Q.dom T (fun x t => Q.source x t -
      (deriv (dirichletLift Q x) t - Q.nu * deriv (deriv (fun y => dirichletLift Q y t)) x) -
      r₀ * dirichletLift Q x t)) := by
  let hB := liftFactorT_smooth Q hr hs ha hb
  have hp := separatedJets_periodic (A := liftFactorX Q) (liftFactorT_periodic Q hrp hsp hap hbp)
  have h₀ : ∀ x ∈ Q.dom.closed, Periodic (dirichletLift Q x) T := fun x _ => by rw [lift_eq_separated]; exact hp 0 0 x
  have h₁ : ∀ x ∈ Q.dom.closed, Periodic (deriv (dirichletLift Q x)) T := fun x _ => by
    rw [show deriv (dirichletLift Q x) = separatedJets (liftFactorX Q) (liftFactorT Q) 1 0 x from
      funext (separated_lift_t_eq Q hB x)]
    exact hp 1 0 x
  have h₂ : ∀ x ∈ Q.dom.closed, Periodic (fun t => deriv (deriv (fun y => dirichletLift Q y t)) x) T := fun x _ => by
    simp only [separated_lift_xx_eq]; exact hp 0 2 x
  refine ⟨⟨(smoothLiftJet Q hB).certify (smoothLiftJet_val Q hB) h₀⟩,
    ⟨(smoothLiftTimeJet Q hB).certify (smoothLiftTimeJet_val Q hB) h₁⟩,
    ⟨(smoothLiftSecondJet Q hB).certify (smoothLiftSecondJet_val Q hB) h₂⟩,
    ⟨(liftSourceJet Q r₀ hB hs).certify (liftSourceJet_val Q r₀ hB hs) (fun x hx t => ?_)⟩⟩
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (hsp x t)
    (congrArg₂ (· - ·) (h₁ x hx t) (congrArg (Q.nu * ·) (h₂ x hx t))))
      (congrArg (r₀ * ·) (h₀ x hx t))

private theorem truncation_parts_smooth {r : ℝ → ℝ → ℝ → ℝ} (r₀ M : ℝ)
    (hr : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => r p.1.1 p.1.2 p.2)) :
    ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => truncatedReaction r r₀ M p.1.1 p.1.2 p.2 - r₀ * p.2) ∧
    ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => truncatedReaction r r₀ M p.1.1 p.1.2 p.2) := by
  have hσ := (hermiteSaturation_contDiff M).comp (contDiff_snd : ContDiff ℝ 4 (Prod.snd : (ℝ × ℝ) × ℝ → ℝ))
  have hf := hr.comp (contDiff_fst.prodMk hσ)
  have hlin : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => r₀ * p.2) := contDiff_const.mul contDiff_snd
  have hg : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => r p.1.1 p.1.2 (hermiteSaturation M p.2) - r₀ * hermiteSaturation M p.2) :=
    hf.sub (contDiff_const.mul hσ)
  constructor
  · convert hg using 1
    ext p
    unfold truncatedReaction
    ring
  · have H := hg.add hlin
    convert H using 1
    ext p
    unfold truncatedReaction
    ring

private theorem truncatedReaction_periodic {r : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    (hr : ∀ x v, Periodic (fun t => r x t v) T) (r₀ M x v : ℝ) :
    Periodic (fun t => truncatedReaction r r₀ M x t v) T := by
  intro t
  exact congrArg (· + r₀ * (v - hermiteSaturation M v)) (hr x (hermiteSaturation M v) t)

/-- The shifted forcing preserves the nine jets. Its time estimates retain the exact
coefficient `Λ - r₀` on the highest-order input jet, independently of the input. -/
theorem dirichletShiftedForcing_c22_and_bounds {P : Parabolic1DProblem} {M r₀ Λ T : ℝ}
    (hM : 0 ≤ M) (hT : 0 < T)
    (hr : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => P.reaction p.1.1 p.1.2 p.2))
    (hs : ContDiff ℝ 4 (fun p : ℝ × ℝ => P.source p.1 p.2))
    (ha : ContDiff ℝ 4 P.bcLeft.g) (hb : ContDiff ℝ 4 P.bcRight.g)
    (hrp : ∀ x v, Periodic (fun t => P.reaction x t v) T) (hsp : ∀ x, Periodic (P.source x) T)
    (hap : Periodic P.bcLeft.g T) (hbp : Periodic P.bcRight.g T)
    (hd : ∀ x ∈ P.dom.closed, ∀ t v, v ∈ Icc (-(M+1/2)) (M+1/2) →
      ∃ d ∈ Icc r₀ Λ, HasDerivAt (P.reaction x t) d v) :
    let Q := { P with reaction := truncatedReaction P.reaction r₀ M }
    ∃ C ≥ 0, ∀ {w : ℝ → ℝ → ℝ} (W : PeriodicDirichletC22 P.dom T w),
      ∃ H : PeriodicDirichletC22 P.dom T (fun x t => dirichletShiftedForcing Q Λ x t (w x t)),
        ∀ x ∈ P.dom.closed, ∀ t,
          |H.jet 1 0 x t| ≤ C + (Λ-r₀)*|W.jet 1 0 x t| ∧
          |H.jet 2 0 x t| ≤ C*(1+|W.jet 1 0 x t|)^2 + (Λ-r₀)*|W.jet 2 0 x t| := by
  dsimp only
  let Q := { P with reaction := truncatedReaction P.reaction r₀ M }
  let E := (ℝ × ℝ) × ℝ
  let F : E → ℝ := fun p => Q.reaction p.1.1 p.1.2 p.2 - r₀ * p.2
  let df := fderiv ℝ F
  let ddf := fderiv ℝ df
  obtain ⟨hF, hQ⟩ := truncation_parts_smooth r₀ M hr
  have hqp : ∀ x v, Periodic (fun t => Q.reaction x t v) T := truncatedReaction_periodic hrp r₀ M
  let hB := liftFactorT_smooth Q hQ hs ha hb
  let B := smoothLiftJet Q hB
  let S := liftSourceJet Q r₀ hB hs
  have Bval : (B.row 0).jet 0 = dirichletLift Q := smoothLiftJet_val Q hB
  have Sval := liftSourceJet_val Q r₀ hB hs
  have Bper (x : ℝ) : Periodic ((B.row 0).jet 0 x) T :=
    separatedJets_periodic (A := liftFactorX Q) (liftFactorT_periodic Q hqp hsp hap hbp) 0 0 x
  have Sper (x : ℝ) (hx : x ∈ Q.dom.closed) : Periodic ((S.row 0).jet 0 x) T := by
    obtain ⟨_, _, _, ⟨J⟩⟩ := dirichletLift_c22 Q T r₀ hQ hs ha hb hqp hsp hap hbp
    rw [show (S.row 0).jet 0 = J.jet 0 0 from Sval.trans J.val.symm]
    exact J.periodic 0 (by decide) 0 (by decide) x hx
  obtain ⟨b₁, hb₁, hB₁⟩ := strip_abs_bound hT ((B.row 1).cont 0 (by decide))
    (B.jet_periodic (fun x _ => Bper x) (j := 1) (m := 0) (by decide) (by decide))
  obtain ⟨b₂, hb₂, hB₂⟩ := strip_abs_bound hT ((B.row 2).cont 0 (by decide))
    (B.jet_periodic (fun x _ => Bper x) (j := 2) (m := 0) (by decide) (by decide))
  obtain ⟨s₁, hs₁, hS₁⟩ := strip_abs_bound hT ((S.row 1).cont 0 (by decide))
    (S.jet_periodic Sper (j := 1) (m := 0) (by decide) (by decide))
  obtain ⟨s₂, hs₂, hS₂⟩ := strip_abs_bound hT ((S.row 2).cont 0 (by decide))
    (S.jet_periodic Sper (j := 2) (m := 0) (by decide) (by decide))
  obtain ⟨d₁, hd₁, hD₁⟩ := truncatedReaction_sub_linear_derivative_bound (D := P.dom) (r₀ := r₀) hM hT hr hrp
    (j := 1) (by decide)
  obtain ⟨d₂, hd₂, hD₂⟩ := truncatedReaction_sub_linear_derivative_bound (D := P.dom) (r₀ := r₀) hM hT hr hrp
    (j := 2) (by decide)
  have bound₁ (x : ℝ) (hx : x ∈ P.dom.closed) (t v : ℝ) (e : E) :
      |df ((x,t),v) e| ≤ d₁ * ‖e‖ := by
    have H := hD₁ x hx t v
    rw [norm_iteratedFDeriv_one] at H
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))
  have bound₂ (x : ℝ) (hx : x ∈ P.dom.closed) (t v : ℝ) (e : E) :
      |ddf ((x,t),v) e e| ≤ d₂ * ‖e‖^2 := by
    have H := (iteratedFDeriv ℝ 2 F ((x,t),v)).le_opNorm (fun _ => e)
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two, ← pow_two] at H
    rw [← Real.norm_eq_abs]
    exact H.trans (mul_le_mul_of_nonneg_right (hD₂ x hx t v) (sq_nonneg _))
  let C := s₁ + d₁*(1+b₁) + (s₂ + d₂*(1+b₁)^2 + d₁*b₂)
  refine ⟨C, by dsimp [C]; positivity, fun {w} W => ?_⟩
  let V := StripJet.ofDirichlet W
  let U := ((coordX Q.dom).pair (coordT Q.dom)).pair (B.add V)
  let N := U.map hF
  let J := ((V.scale (Λ-r₀)).add S).sub N
  have Jval : (J.row 0).jet 0 = fun x t => dirichletShiftedForcing Q Λ x t (w x t) := by
    ext x t
    change (Λ-r₀)*W.jet 0 0 x t + (S.row 0).jet 0 x t - F ((x,t),(B.row 0).jet 0 x t + W.jet 0 0 x t) = _
    rw [W.val, Sval, Bval]
    unfold F dirichletShiftedForcing
    ring
  have Jper (x : ℝ) (hx : x ∈ Q.dom.closed) : Periodic ((J.row 0).jet 0 x) T := by
    intro t
    change (Λ-r₀)*W.jet 0 0 x (t+T) + (S.row 0).jet 0 x (t+T) -
      F ((x,t+T),(B.row 0).jet 0 x (t+T) + W.jet 0 0 x (t+T)) = _
    rw [W.val, W.periodic x hx t, Sper x hx t, Bper x t]
    change (Λ-r₀)*w x t + (S.row 0).jet 0 x t - (Q.reaction x (t+T) _ - r₀*_) =
      (Λ-r₀)*W.jet 0 0 x t + (S.row 0).jet 0 x t - F ((x,t),(B.row 0).jet 0 x t + W.jet 0 0 x t)
    rw [W.val]
    have hp := hqp x ((B.row 0).jet 0 x t + w x t) t
    change Q.reaction x (t+T) _ = Q.reaction x t _ at hp
    rw [hp]
  let H : PeriodicDirichletC22 P.dom T (fun x t => dirichletShiftedForcing Q Λ x t (w x t)) := {
    jet := fun j => (J.row j).jet
    val := Jval
    continuous := fun j _ => (J.row j).cont
    space := fun j _ => (J.row j).dx
    time := fun _ hj _ hm => J.allDt hj hm
    periodic := fun x hx => by
      have H := Jper x hx
      rw [Jval] at H
      exact H
    boundary := fun t => by
      constructor
      · rw [(W.boundary t).1]; exact (dirichletShiftedForcing_endpoint_zero Q Λ t).1
      · rw [(W.boundary t).2]; exact (dirichletShiftedForcing_endpoint_zero Q Λ t).2 }
  refine ⟨H, fun x hx t => ?_⟩
  let v := (B.row 0).jet 0 x t + w x t
  let p : E := ((x,t),v)
  let a := W.jet 1 0 x t
  let b := W.jet 2 0 x t
  let Bt := (B.row 1).jet 0 x t
  let Btt := (B.row 2).jet 0 x t
  let ev : E := ((0,0),1)
  let e : E := ((0,1),Bt+a)
  obtain ⟨d, hdi, hder⟩ := truncatedReaction_hasDerivAt hM (fun u hu => hd x hx t u hu) v
  have hpath : HasDerivAt (fun u : ℝ => ((x,t),u)) ev v := (hasDerivAt_const v (x,t)).prodMk (hasDerivAt_id v)
  have hstate : df p ev = d-r₀ := by
    have hd' := (hF.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt v hpath
    have he := hder.sub ((hasDerivAt_id v).const_mul r₀)
    exact hd'.unique (by simpa only [mul_one, Pi.sub_def, id_eq, Function.comp_def] using he)
  have hcoef : |Λ-d| ≤ Λ-r₀ := by rw [abs_of_nonneg (sub_nonneg.mpr hdi.2)]; linarith [hdi.1]
  -- Split only the highest input jet before taking any absolute values.
  have hsplit (c k u : ℝ) : (df p) (((0,c), k+u) : E) = df p ((0,c),k) + u*(d-r₀) := by
    have heq : (((0,c),k+u) : E) = (((0,c),k) : E) + u • ev := by
      apply Prod.ext
      · change (0,c) = (0 + u*0, c + u*0)
        simp
      · change k+u = k+u*1
        rw [mul_one]
    rw [heq, map_add, map_smul, hstate, smul_eq_mul]
  have h1 : H.jet 1 0 x t = (Λ-d)*a + ((S.row 1).jet 0 x t - df p ((0,1),Bt)) := by
    change (Λ-r₀)*a + (S.row 1).jet 0 x t - df ((x,t),(B.row 0).jet 0 x t + W.jet 0 0 x t) ((0,1),Bt+a) = _
    rw [W.val]
    change (Λ-r₀)*a + (S.row 1).jet 0 x t - df p ((0,1),Bt+a) = _
    rw [hsplit]
    ring
  have h2 : H.jet 2 0 x t = (Λ-d)*b + ((S.row 2).jet 0 x t - ddf p e e - df p ((0,0),Btt)) := by
    change (Λ-r₀)*b + (S.row 2).jet 0 x t -
      (ddf ((x,t),(B.row 0).jet 0 x t + W.jet 0 0 x t) e e +
        df ((x,t),(B.row 0).jet 0 x t + W.jet 0 0 x t) ((0,0),Btt+b)) = _
    rw [W.val]
    change (Λ-r₀)*b + (S.row 2).jet 0 x t - (ddf p e e + df p ((0,0),Btt+b)) = _
    rw [hsplit]
    ring
  have hnorm (c u : ℝ) : ‖(((0,c),u) : E)‖ = max |c| |u| := by
    simp [Prod.norm_def, Real.norm_eq_abs, abs_nonneg]
  have h1n : ‖(((0,1),Bt) : E)‖ ≤ 1+b₁ := by
    rw [hnorm, abs_one, max_le_iff]
    exact ⟨by linarith, (hB₁ x hx t).trans (by linarith)⟩
  have h2n : ‖(((0,0),Btt) : E)‖ ≤ b₂ := by
    rw [hnorm, abs_zero, max_le_iff]
    exact ⟨hb₂,hB₂ x hx t⟩
  have hen : ‖e‖ ≤ (1+b₁)*(1+|a|) := by
    change ‖(((0,1),Bt+a) : E)‖ ≤ _
    rw [hnorm, abs_one, max_le_iff]
    have hcross := mul_nonneg hb₁ (abs_nonneg a)
    refine ⟨by nlinarith [abs_nonneg a], ?_⟩
    exact (abs_add_le Bt a).trans ((add_le_add_left (hB₁ x hx t) |a|).trans
      (show b₁ + |a| ≤ (1+b₁)*(1+|a|) by nlinarith))
  constructor
  · rw [h1]
    calc
      _ ≤ |Λ-d| * |a| + (|(S.row 1).jet 0 x t| + |df p ((0,1),Bt)|) := by
        rw [← abs_mul]
        exact (abs_add_le ..).trans (add_le_add_right (abs_sub ..) _)
      _ ≤ (Λ-r₀)*|a| + (s₁ + d₁*(1+b₁)) := add_le_add
        (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
        (add_le_add (hS₁ x hx t) ((bound₁ x hx t v _).trans (mul_le_mul_of_nonneg_left h1n hd₁)))
      _ ≤ _ := by dsimp only [C]; linarith [mul_nonneg hd₂ (sq_nonneg (1+b₁)), mul_nonneg hd₁ hb₂]
  · rw [h2]
    have hsq : 1 ≤ (1+|a|)^2 := by nlinarith [abs_nonneg a, sq_nonneg |a|]
    have hC : s₂ + d₂*(1+b₁)^2 + d₁*b₂ ≤ C := by
      dsimp [C]
      linarith [mul_nonneg hd₁ (show 0 ≤ 1+b₁ by positivity)]
    have he2 : |ddf p e e| ≤ d₂*(1+b₁)^2*(1+|a|)^2 := by
      rw [mul_assoc, ← mul_pow]
      exact (bound₂ x hx t v e).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hen 2) hd₂)
    have hr₂ : |(S.row 2).jet 0 x t - ddf p e e - df p ((0,0),Btt)| ≤ C*(1+|a|)^2 := by
      calc
        _ ≤ |(S.row 2).jet 0 x t| + |ddf p e e| + |df p ((0,0),Btt)| :=
          (abs_sub ..).trans (add_le_add_left (abs_sub ..) _)
        _ ≤ s₂ + d₂*(1+b₁)^2*(1+|a|)^2 + d₁*b₂ := add_le_add (add_le_add (hS₂ x hx t) he2)
          ((bound₁ x hx t v _).trans (mul_le_mul_of_nonneg_left h2n hd₁))
        _ ≤ (s₂ + d₂*(1+b₁)^2 + d₁*b₂)*(1+|a|)^2 := by
          nlinarith [mul_le_mul_of_nonneg_left hsq hs₂, mul_le_mul_of_nonneg_left hsq (mul_nonneg hd₁ hb₂)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    calc
      _ ≤ |Λ-d| * |b| + |(S.row 2).jet 0 x t - ddf p e e - df p ((0,0),Btt)| := by
        rw [← abs_mul]; exact abs_add_le ..
      _ ≤ _ := by
        rw [add_comm (C * (1 + |W.jet 1 0 x t|)^2)]
        exact add_le_add (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)) hr₂

/-- Normalized Dirichlet traces and smooth periodic coefficients, in the coordinates of `P`. -/
structure PeriodicDirichletData (P : Parabolic1DProblem) (T : ℝ) : Prop where
  left : P.bcLeft = BoundaryOp1D.dirichlet P.bcLeft.g
  right : P.bcRight = BoundaryOp1D.dirichlet P.bcRight.g
  reaction_smooth : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => P.reaction p.1.1 p.1.2 p.2)
  source_smooth : ContDiff ℝ 4 (fun p : ℝ × ℝ => P.source p.1 p.2)
  left_smooth : ContDiff ℝ 4 P.bcLeft.g
  right_smooth : ContDiff ℝ 4 P.bcRight.g
  reaction_periodic : ∀ x v, Periodic (fun t => P.reaction x t v) T
  source_periodic : ∀ x, Periodic (P.source x) T
  left_periodic : Periodic P.bcLeft.g T
  right_periodic : Periodic P.bcRight.g T

/-- Weak lower and upper solutions. Only value inequalities are required at Dirichlet endpoints. -/
def PeriodicDirichletBarriers (P : Parabolic1DProblem) (T : ℝ) (α β : ℝ → ℝ → ℝ) : Prop :=
  ∃ (L : WeakParabolicPeriodicOn P.dom T α) (H : WeakParabolicPeriodicOn P.dom T β),
    L.ResidualLE (P := P) 0 ∧
    (∀ x ∈ P.dom.interior, ∀ t, 0 ≤ P.stdResidual x t (β x t) (H.ut x t) (H.ux x t) (H.uxx x t)) ∧
    (∀ t, α P.dom.a t ≤ P.bcLeft.g t ∧ P.bcLeft.g t ≤ β P.dom.a t) ∧
    ∀ t, α P.dom.b t ≤ P.bcRight.g t ∧ P.bcRight.g t ≤ β P.dom.b t

/-- The state box contains both barriers; the reaction has positive slopes on its buffered box. -/
def PeriodicDirichletSampling (P : Parabolic1DProblem) (α β : ℝ → ℝ → ℝ) : Prop :=
  ∃ M r₀ Λ : ℝ, 0 < r₀ ∧
    (∀ x ∈ P.dom.closed, ∀ t, α x t ∈ Icc (-M) M ∧ β x t ∈ Icc (-M) M) ∧
    ∀ x ∈ P.dom.closed, ∀ t v, v ∈ Icc (-(M+1/2)) (M+1/2) →
      ∃ d ∈ Icc r₀ Λ, HasDerivAt (P.reaction x t) d v

/-- Existence of a classical solution, enclosure, and uniqueness among weak solutions in the band. -/
def PeriodicDirichletExistence (P : Parabolic1DProblem) (T : ℝ) (α β : ℝ → ℝ → ℝ) : Prop :=
  ∃ u, IsClassicalPeriodicSolution P T u ∧
    (∀ x ∈ P.dom.closed, ∀ t, α x t ≤ u x t ∧ u x t ≤ β x t) ∧
    ∀ w, IsWeakPeriodicSolution P T w →
      (∀ x ∈ P.dom.closed, ∀ t, α x t ≤ w x t ∧ w x t ≤ β x t) →
      ∀ x ∈ P.dom.closed, ∀ t, w x t = u x t

private theorem dirichlet_evalL {B : BoundaryOp1D} (h : B = BoundaryOp1D.dirichlet B.g) (u ux t : ℝ) :
    B.evalLeft u ux t = u - B.g t := by
  have ha := congrArg BoundaryOp1D.alpha h
  have hb := congrArg BoundaryOp1D.beta h
  change B.alpha = 1 at ha
  change B.beta = 0 at hb
  simp [BoundaryOp1D.evalLeft, ha, hb]

private theorem dirichlet_evalR {B : BoundaryOp1D} (h : B = BoundaryOp1D.dirichlet B.g) (u ux t : ℝ) :
    B.evalRight u ux t = u - B.g t := by
  have ha := congrArg BoundaryOp1D.alpha h
  have hb := congrArg BoundaryOp1D.beta h
  change B.alpha = 1 at ha
  change B.beta = 0 at hb
  simp [BoundaryOp1D.evalRight, ha, hb]

private theorem dirichlet_strict {B : BoundaryOp1D} (h : B = BoundaryOp1D.dirichlet B.g) :
    B.IsStrictRobinOrDirichlet := by
  rw [h]
  norm_num [BoundaryOp1D.IsStrictRobinOrDirichlet, BoundaryOp1D.dirichlet]

private def PeriodicC22On.classical {D T f} (B : PeriodicC22On D T f) : ParabolicC21PeriodicOn D T f where
  ux := B.jet 0 1
  uxx := B.jet 0 2
  ut := B.jet 1 0
  periodic := B.val ▸ B.periodic 0 (by decide) 0 (by decide)
  continuous := B.val ▸ B.continuous 0 (by decide) 0 (by decide)
  continuous_ux := B.continuous 0 (by decide) 1 (by decide)
  continuous_uxx := B.continuous 0 (by decide) 2 le_rfl
  continuous_ut := B.continuous 1 (by decide) 0 (by decide)
  space1 x hx t := by
    have H := B.space 0 (by decide) 0 (by decide) x hx t
    rw [B.val] at H
    exact H
  space2 x hx t := B.space 0 (by decide) 1 (by decide) x hx t
  time x hx t := by
    have H := B.time 0 (by decide) 0 (by decide) x hx t
    rw [B.val] at H
    exact H

private def classicalAdd {D T f g} (U : ParabolicC21PeriodicOn D T f) (V : ParabolicC21PeriodicOn D T g) :
    ParabolicC21PeriodicOn D T (fun x t => f x t + g x t) where
  ux := fun x t => U.ux x t + V.ux x t
  uxx := fun x t => U.uxx x t + V.uxx x t
  ut := fun x t => U.ut x t + V.ut x t
  periodic x hx t := congrArg₂ (· + ·) (U.periodic x hx t) (V.periodic x hx t)
  continuous := U.continuous.add V.continuous
  continuous_ux := U.continuous_ux.add V.continuous_ux
  continuous_uxx := U.continuous_uxx.add V.continuous_uxx
  continuous_ut := U.continuous_ut.add V.continuous_ut
  space1 x hx t := (U.space1 x hx t).add (V.space1 x hx t)
  space2 x hx t := (U.space2 x hx t).add (V.space2 x hx t)
  time x hx t := (U.time x hx t).add (V.time x hx t)

/-- The zero-drift problem is solved by the saturated Fourier iteration. Comparison recovers
both the unmodified equation and band uniqueness; barrier ordering need not be assumed separately. -/
theorem parabolic_periodic_dirichlet_nodrift_exists_unique {P : Parabolic1DProblem} {T : ℝ}
    {α β : ℝ → ℝ → ℝ} (hT : 0 < T) (h0 : P.drift = 0) (A : PeriodicDirichletData P T)
    (hbar : PeriodicDirichletBarriers P T α β) (hbox : PeriodicDirichletSampling P α β) :
    PeriodicDirichletExistence P T α β := by
  obtain ⟨L, H, hL, hH, hl, hr⟩ := hbar
  obtain ⟨M, r₀, Λ, hr₀, hb, hd⟩ := hbox
  have ha : P.dom.a ∈ P.dom.closed := ⟨le_rfl, P.dom.hab.le⟩
  have hM : 0 ≤ M := by
    have h := (hb P.dom.a ha 0).1
    linarith [h.1,h.2]
  obtain ⟨C, _, hF⟩ := dirichletShiftedForcing_c22_and_bounds hM hT A.reaction_smooth A.source_smooth
    A.left_smooth A.right_smooth A.reaction_periodic A.source_periodic A.left_periodic A.right_periodic hd
  let Q := { P with reaction := truncatedReaction P.reaction r₀ M }
  obtain ⟨z, Z, hz, he⟩ := periodic_semilinear_iteration (P := Q) (Λ := Λ) (K := Λ-r₀)
    (F := dirichletShiftedForcing Q Λ) hT
      (by linarith) (fun x hx t u v => dirichletShiftedForcing_lipschitz hM (hd x hx t) u v) hF
  obtain ⟨_, hQ⟩ := truncation_parts_smooth r₀ M A.reaction_smooth
  obtain ⟨⟨B⟩, _, _, _⟩ := dirichletLift_c22 Q T r₀ hQ A.source_smooth A.left_smooth A.right_smooth
    (truncatedReaction_periodic A.reaction_periodic r₀ M) A.source_periodic A.left_periodic A.right_periodic
  let v : ℝ → ℝ → ℝ := fun x t => dirichletLift Q x t + z x t
  let U := classicalAdd B.classical Z
  have hv : IsClassicalPeriodicSolution Q T v := by
    refine ⟨U, fun x hx t => ?_, fun t => ?_, fun t => ?_⟩
    · have hxc := Ioo_subset_Icc_self hx
      have H₀ := he x hxc t
      have ht := (B.classical.time x hxc t).deriv
      have h₁ : deriv (fun y => dirichletLift Q y t) =ᶠ[𝓝 x] fun y => B.classical.ux y t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact ((B.classical.space1 y (Ioo_subset_Icc_self hy) t).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv
      have hxx := h₁.deriv_eq.trans
        ((B.classical.space2 x hxc t).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
      have hdrift : Q.drift x = 0 := congrFun h0 x
      change Q.stdResidual x t (dirichletLift Q x t + z x t) (B.classical.ut x t + Z.ut x t)
        (B.classical.ux x t + Z.ux x t) (B.classical.uxx x t + Z.uxx x t) = 0
      unfold dirichletShiftedForcing at H₀
      rw [ht, hxx] at H₀
      simp only [Parabolic1DProblem.stdResidual, hdrift, zero_mul, add_zero]
      linarith
    · rw [dirichlet_evalL A.left]
      change dirichletLift Q Q.dom.a t + z Q.dom.a t - Q.bcLeft.g t = 0
      rw [(dirichletLift_values Q t).1, (hz t).1, add_zero, sub_self]
    · rw [dirichlet_evalR A.right]
      change dirichletLift Q Q.dom.b t + z Q.dom.b t - Q.bcRight.g t = 0
      rw [(dirichletLift_values Q t).2, (hz t).2, add_zero, sub_self]
  exact ⟨v, truncated_periodic_recover hr₀ hT (fun x hx => hd x (Ioo_subset_Icc_self hx)) L H hL hH
    (dirichlet_strict A.left) (dirichlet_strict A.right)
      (fun t => by simp only [dirichlet_evalL A.left, sub_nonpos, sub_nonneg]; exact hl t)
      (fun t => by simp only [dirichlet_evalR A.right, sub_nonpos, sub_nonneg]; exact hr t) hb hv⟩

/-- The antiderivative gains one derivative, and exponentiation preserves its regularity. -/
theorem liouvilleWeight_contDiff {P : Parabolic1DProblem} (hb : ContDiff ℝ 5 P.drift) :
    ContDiff ℝ 6 (liouvilleWeight P) := by
  have hp : ContDiff ℝ ((5 : WithTop ℕ∞) + 1) (liouvillePotential P) := by
    have H := liouvillePotential_hasDerivAt hb.continuous
    refine contDiff_succ_iff_deriv.mpr ⟨fun x => (H x).differentiableAt, fun h => by norm_num at h, ?_⟩
    rw [show deriv (liouvillePotential P) = liouvilleSlope P from funext fun x => (H x).deriv]
    exact hb.div_const _
  exact hp.exp

private theorem weight_residual_product {P : Parabolic1DProblem} (hb : Differentiable ℝ P.drift)
    (x t v vt vx vxx : ℝ) :
    let q := liouvilleWeight P
    P.stdResidual x t (q x*v) (q x*vt) (deriv q x*v + q x*vx)
      (deriv (deriv q) x*v + 2*deriv q x*vx + q x*vxx) =
      q x * P.toLiouvilleDirichlet.stdResidual x t v vt vx vxx := by
  dsimp only
  rw [show deriv (liouvilleWeight P) = fun y => liouvilleWeight P y * liouvilleSlope P y from
    funext fun y => (liouvilleWeight_hasDerivAt hb.continuous y).deriv,
    (liouvilleWeight_second_hasDerivAt hb x).deriv]
  convert liouville_residual_eq P x t v vt vx vxx using 2 <;> ring

private theorem weight_nonzero (P : Parabolic1DProblem) (x : ℝ) : liouvilleWeight P x ≠ 0 :=
  (liouvilleWeight_pos P x).ne'

private theorem liouville_data {P : Parabolic1DProblem} {T : ℝ} (hb : ContDiff ℝ 5 P.drift)
    (A : PeriodicDirichletData P T) : PeriodicDirichletData P.toLiouvilleDirichlet T := by
  let E := (ℝ × ℝ) × ℝ
  have hW : ContDiff ℝ 4 (liouvilleWeight P) := (liouvilleWeight_contDiff hb).of_le (by decide)
  have hC : ContDiff ℝ 4 (liouvilleCorrection P) :=
    ((hb.of_le (by decide : (4 : WithTop ℕ∞) ≤ 5)).pow 2 |>.div_const _).sub (hb.deriv'.div_const _)
  have hx : ContDiff ℝ 4 (fun p : E => p.1.1) := contDiff_fst.comp contDiff_fst
  have hW' := hW.comp hx
  have hC' := hC.comp hx
  have hm := A.reaction_smooth.comp (contDiff_fst.prodMk (hW'.mul (contDiff_snd : ContDiff ℝ 4 (Prod.snd : E → ℝ))))
  have hR : ContDiff ℝ 4 (fun p : E => liouvilleReaction P p.1.1 p.1.2 p.2) :=
    (hC'.mul contDiff_snd).add (hm.div hW' (fun p => weight_nonzero P p.1.1))
  have hS : ContDiff ℝ 4 (fun p : ℝ × ℝ => liouvilleSource P p.1 p.2) :=
    A.source_smooth.div (hW.comp contDiff_fst) (fun p => weight_nonzero P p.1)
  refine ⟨rfl, rfl, hR, hS, A.left_smooth, A.right_smooth.div_const _, ?_, ?_, A.left_periodic, ?_⟩
  · intro x v t
    exact congrArg (fun r => liouvilleCorrection P x * v + r / liouvilleWeight P x)
      (A.reaction_periodic x (liouvilleWeight P x*v) t)
  · intro x t
    exact congrArg (· / liouvilleWeight P x) (A.source_periodic x t)
  · intro t
    exact congrArg (· / liouvilleWeight P P.dom.b) (A.right_periodic t)

private theorem multiplier_deriv {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (x : ℝ) :
    HasDerivAt q (deriv q x) x := (hq.differentiable (by decide) x).hasDerivAt

private theorem multiplier_deriv2 {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (x : ℝ) :
    HasDerivAt (deriv q) (deriv (deriv q) x) x :=
  ((hq.deriv' : ContDiff ℝ 1 (deriv q)).differentiable (by decide) x).hasDerivAt

private theorem mul_jet_space2 {q f fx : ℝ → ℝ} {a b x uxx : ℝ} (hq : ContDiff ℝ 2 q)
    (h₁ : HasDerivWithinAt f (fx x) (Icc a b) x) (h₂ : HasDerivWithinAt fx uxx (Icc a b) x) :
    HasDerivWithinAt (fun y => deriv q y * f y + q y * fx y)
      (deriv (deriv q) x * f x + 2*deriv q x*fx x + q x*uxx) (Icc a b) x := by
  have hh := (((multiplier_deriv2 hq x).hasDerivWithinAt).mul h₁).add
    (((multiplier_deriv hq x).hasDerivWithinAt).mul h₂)
  convert hh using 1
  ring

private def weakMulSpace {D : Domain1D} {f q : ℝ → ℝ} (U : SpaceJet2On D f)
    (hq : ContDiff ℝ 2 q) : SpaceJet2On D (fun x => q x * f x) where
  fx x := deriv q x * f x + q x * U.fx x
  fxx x := deriv (deriv q) x * f x + 2 * deriv q x * U.fx x + q x * U.fxx x
  interior_deriv x hx := by
    have H := U.interior_deriv x hx
    exact ⟨(multiplier_deriv hq x).mul H.1,
      (mul_jet_space2 hq H.1.hasDerivWithinAt H.2.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)⟩
  left_deriv := (multiplier_deriv hq D.a).hasDerivWithinAt.mul U.left_deriv
  right_deriv := (multiplier_deriv hq D.b).hasDerivWithinAt.mul U.right_deriv

private def weakMul {D T f} {q : ℝ → ℝ} (U : WeakParabolicPeriodicOn D T f) (hq : ContDiff ℝ 2 q) :
    WeakParabolicPeriodicOn D T (fun x t => q x * f x t) where
  periodic x hx t := congrArg (q x * ·) (U.periodic x hx t)
  continuous := (hq.continuous.comp continuous_fst).continuousOn.mul U.continuous
  space t := weakMulSpace (U.space t) hq
  ut x t := q x * U.ut x t
  time x hx t := (U.time x hx t).const_mul _

private def classicalMul {D T f} {q : ℝ → ℝ} (U : ParabolicC21PeriodicOn D T f) (hq : ContDiff ℝ 2 q) :
    ParabolicC21PeriodicOn D T (fun x t => q x * f x t) where
  periodic x hx t := congrArg (q x * ·) (U.periodic x hx t)
  continuous := (hq.continuous.comp continuous_fst).continuousOn.mul U.continuous
  ux x t := deriv q x*f x t + q x*U.ux x t
  uxx x t := deriv (deriv q) x*f x t + 2*deriv q x*U.ux x t + q x*U.uxx x t
  ut x t := q x*U.ut x t
  continuous_ux := (((hq.deriv' : ContDiff ℝ 1 (deriv q)).continuous.comp continuous_fst).continuousOn.mul U.continuous).add
    ((hq.continuous.comp continuous_fst).continuousOn.mul U.continuous_ux)
  continuous_uxx := by
    have hq' : ContDiff ℝ 1 (deriv q) := hq.deriv'
    exact ((((hq'.deriv' : ContDiff ℝ 0 (deriv (deriv q))).continuous.comp continuous_fst).continuousOn.mul U.continuous).add
      ((continuousOn_const.mul (hq'.continuous.comp continuous_fst).continuousOn).mul U.continuous_ux)).add
        ((hq.continuous.comp continuous_fst).continuousOn.mul U.continuous_uxx)
  continuous_ut := (hq.continuous.comp continuous_fst).continuousOn.mul U.continuous_ut
  space1 x hx t := (multiplier_deriv hq x).hasDerivWithinAt.mul (U.space1 x hx t)
  space2 x hx t := mul_jet_space2 hq (U.space1 x hx t) (U.space2 x hx t)
  time x hx t := (U.time x hx t).const_mul _

private theorem weak_residual_eq_of_eq {P : Parabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicPeriodicOn P.dom T u) (V : WeakParabolicPeriodicOn P.dom T v)
    (h : u = v) (x : ℝ) (hx : x ∈ P.dom.interior) (t : ℝ) :
    P.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) =
    P.stdResidual x t (v x t) (V.ut x t) (V.ux x t) (V.uxx x t) := by
  subst v
  have ht := (U.time x hx t).unique (V.time x hx t)
  have h₁ (y : ℝ) (hy : y ∈ P.dom.interior) : U.ux y t = V.ux y t :=
    ((U.space t).interior_deriv y hy).1.unique ((V.space t).interior_deriv y hy).1
  have hh : (fun y => U.ux y t) =ᶠ[𝓝 x] (fun y => V.ux y t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact h₁ y hy
  have h₂ : U.uxx x t = V.uxx x t :=
    ((((U.space t).interior_deriv x hx).2).congr_of_eventuallyEq hh.symm).unique ((V.space t).interior_deriv x hx).2
  rw [ht, h₁ x hx, h₂]

private def liouvillePull (P : Parabolic1DProblem) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (liouvilleWeight P x)⁻¹ * u x t

private theorem liouvillePull_cancel (P : Parabolic1DProblem) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    liouvilleWeight P x * liouvillePull P u x t = u x t := by
  rw [liouvillePull, ← mul_assoc, mul_inv_cancel₀ (weight_nonzero P x), one_mul]

private def liouvilleWeakPull {P : Parabolic1DProblem} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ 2 (liouvilleWeight P)) (U : WeakParabolicPeriodicOn P.dom T u) :
    WeakParabolicPeriodicOn P.toLiouvilleDirichlet.dom T (liouvillePull P u) :=
  weakMul U (hW.inv (weight_nonzero P))

private theorem liouville_residual_pull {P : Parabolic1DProblem} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hb : Differentiable ℝ P.drift) (hW : ContDiff ℝ 2 (liouvilleWeight P))
    (U : WeakParabolicPeriodicOn P.dom T u) (x : ℝ) (hx : x ∈ P.dom.interior) (t : ℝ) :
    let V := liouvilleWeakPull hW U
    P.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) =
      liouvilleWeight P x * P.toLiouvilleDirichlet.stdResidual x t
        (liouvillePull P u x t) (V.ut x t) (V.ux x t) (V.uxx x t) := by
  dsimp only
  let V := liouvilleWeakPull hW U
  let Y := weakMul V hW
  have hh := weak_residual_eq_of_eq (P := P) U Y
    (funext fun x => funext fun t => (liouvillePull_cancel P u x t).symm) x hx t
  exact hh.trans (weight_residual_product hb x t (liouvillePull P u x t) (V.ut x t) (V.ux x t) (V.uxx x t))

private theorem liouville_left_pull {P : Parabolic1DProblem} (u : ℝ → ℝ → ℝ) (t : ℝ) :
    liouvillePull P u P.dom.a t - P.toLiouvilleDirichlet.bcLeft.g t = u P.dom.a t - P.bcLeft.g t := by
  rw [← (liouville_dirichlet_values P t (liouvillePull P u P.dom.a t) 0).1, liouvillePull_cancel]

private theorem liouville_right_pull {P : Parabolic1DProblem} (u : ℝ → ℝ → ℝ) (t : ℝ) :
    liouvilleWeight P P.dom.b * (liouvillePull P u P.dom.b t - P.toLiouvilleDirichlet.bcRight.g t) =
      u P.dom.b t - P.bcRight.g t := by
  rw [← (liouville_dirichlet_values P t 0 (liouvillePull P u P.dom.b t)).2, liouvillePull_cancel]

private theorem liouville_barriers {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (hb : Differentiable ℝ P.drift) (hW : ContDiff ℝ 2 (liouvilleWeight P))
    (H : PeriodicDirichletBarriers P T α β) :
    PeriodicDirichletBarriers P.toLiouvilleDirichlet T (liouvillePull P α) (liouvillePull P β) := by
  obtain ⟨A, B, hA, hB, hL, hR⟩ := H
  refine ⟨liouvilleWeakPull hW A, liouvilleWeakPull hW B, ?_, ?_, ?_, ?_⟩
  · intro x hx t
    apply nonpos_of_mul_nonpos_right _ (liouvilleWeight_pos P x)
    rw [← liouville_residual_pull hb hW A x hx t]
    exact hA x hx t
  · intro x hx t
    apply nonneg_of_mul_nonneg_right _ (liouvilleWeight_pos P x)
    rw [← liouville_residual_pull hb hW B x hx t]
    exact hB x hx t
  · intro t
    change liouvillePull P α P.dom.a t ≤ P.toLiouvilleDirichlet.bcLeft.g t ∧
      P.toLiouvilleDirichlet.bcLeft.g t ≤ liouvillePull P β P.dom.a t
    exact ⟨sub_nonpos.mp (by rw [liouville_left_pull]; exact sub_nonpos.mpr (hL t).1),
      sub_nonneg.mp (by rw [liouville_left_pull]; exact sub_nonneg.mpr (hL t).2)⟩
  · intro t
    change liouvillePull P α P.dom.b t ≤ P.toLiouvilleDirichlet.bcRight.g t ∧
      P.toLiouvilleDirichlet.bcRight.g t ≤ liouvillePull P β P.dom.b t
    refine ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_right ?_ (liouvilleWeight_pos P P.dom.b)),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ (liouvilleWeight_pos P P.dom.b))⟩
    · rw [liouville_right_pull]; exact sub_nonpos.mpr (hR t).1
    · rw [liouville_right_pull]; exact sub_nonneg.mpr (hR t).2

private theorem liouville_weak_solution {P : Parabolic1DProblem} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hb : Differentiable ℝ P.drift) (hW : ContDiff ℝ 2 (liouvilleWeight P))
    (A : PeriodicDirichletData P T) (H : IsWeakPeriodicSolution P T u) :
    IsWeakPeriodicSolution P.toLiouvilleDirichlet T (liouvillePull P u) := by
  obtain ⟨U, hU, hL, hR⟩ := H
  let Q := P.toLiouvilleDirichlet
  refine ⟨liouvilleWeakPull hW U, fun x hx t => ?_, fun t => ?_, fun t => ?_⟩
  · apply (mul_eq_zero.mp ?_).resolve_left (weight_nonzero P x)
    rw [← liouville_residual_pull hb hW U x hx t]
    exact hU x hx t
  · rw [dirichlet_evalL (B := Q.bcLeft) rfl]
    change liouvillePull P u P.dom.a t - Q.bcLeft.g t = 0
    rw [liouville_left_pull, ← dirichlet_evalL A.left _ (U.ux P.dom.a t)]
    exact hL t
  · rw [dirichlet_evalR (B := Q.bcRight) rfl]
    change liouvillePull P u P.dom.b t - Q.bcRight.g t = 0
    apply (mul_eq_zero.mp ?_).resolve_left (weight_nonzero P P.dom.b)
    rw [liouville_right_pull, ← dirichlet_evalR A.right _ (U.ux P.dom.b t)]
    exact hR t

/-- Input to the periodic Dirichlet existence engine. The sampling box is in Liouville
coordinates; the lower and upper solutions and their residuals are in the original coordinates. -/
structure PeriodicDirichletExistenceHyp (P : Parabolic1DProblem) (T : ℝ) (α β : ℝ → ℝ → ℝ) : Prop where
  period_pos : 0 < T
  data : PeriodicDirichletData P T
  drift_smooth : ContDiff ℝ 5 P.drift
  barriers : PeriodicDirichletBarriers P T α β
  sampling : PeriodicDirichletSampling P.toLiouvilleDirichlet
    (fun x t => (liouvilleWeight P x)⁻¹ * α x t) (fun x t => (liouvilleWeight P x)⁻¹ * β x t)

/-- Classical periodic Dirichlet existence for general spatial drift, with enclosure
and uniqueness among all weak periodic solutions in the barrier band. -/
theorem parabolic_periodic_dirichlet_exists_unique {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (H : PeriodicDirichletExistenceHyp P T α β) : PeriodicDirichletExistence P T α β := by
  let Q := P.toLiouvilleDirichlet
  have hW : ContDiff ℝ 2 (liouvilleWeight P) := (liouvilleWeight_contDiff H.drift_smooth).of_le (by decide)
  have hd := H.drift_smooth.differentiable (by decide)
  have A := liouville_data H.drift_smooth H.data
  obtain ⟨v, hV, hband, huniq⟩ := parabolic_periodic_dirichlet_nodrift_exists_unique (P := Q)
    H.period_pos rfl A (liouville_barriers hd hW H.barriers) H.sampling
  obtain ⟨V, hV, hVl, hVr⟩ := hV
  let u := fun x t => liouvilleWeight P x * v x t
  let U := classicalMul V hW
  refine ⟨u, ⟨U, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx t
    have hh : P.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) =
        liouvilleWeight P x * Q.stdResidual x t (v x t) (V.ut x t) (V.ux x t) (V.uxx x t) :=
      weight_residual_product hd x t (v x t) (V.ut x t) (V.ux x t) (V.uxx x t)
    rw [hh, hV x hx t, mul_zero]
  · intro t
    rw [dirichlet_evalL H.data.left]
    exact (liouville_dirichlet_values P t (v P.dom.a t) 0).1.trans
      ((dirichlet_evalL A.left _ _ _).symm.trans (hVl t))
  · intro t
    rw [dirichlet_evalR H.data.right]
    have he : v P.dom.b t - Q.bcRight.g t = 0 := (dirichlet_evalR A.right _ _ _).symm.trans (hVr t)
    exact (liouville_dirichlet_values P t 0 (v P.dom.b t)).2.trans (by rw [he, mul_zero])
  · intro x hx t
    have ⟨h₁,h₂⟩ := hband x hx t
    have h₁' := (liouville_order_iff P x (liouvillePull P α x t) (v x t)).mpr h₁
    have h₂' := (liouville_order_iff P x (v x t) (liouvillePull P β x t)).mpr h₂
    rw [liouvillePull_cancel] at h₁' h₂'
    exact ⟨h₁', h₂'⟩
  · intro w hw hwband x hx t
    have hwp := liouville_weak_solution hd hW H.data hw
    have he := huniq (liouvillePull P w) hwp (fun y hy s => ?_) x hx t
    · exact (liouvillePull_cancel P w x t).symm.trans (congrArg (liouvilleWeight P x * ·) he)
    · have ⟨h₁,h₂⟩ := hwband y hy s
      refine ⟨(liouville_order_iff P y _ _).mp ?_, (liouville_order_iff P y _ _).mp ?_⟩
      · rw [liouvillePull_cancel, liouvillePull_cancel]; exact h₁
      · rw [liouvillePull_cancel, liouvillePull_cancel]; exact h₂

/-- The witness is checked by the classical existence theorem before certification. -/
def dispatch_periodic_dirichlet_existence {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (H : PeriodicDirichletExistenceHyp P T α β) : DispatchOutcome (PeriodicDirichletExistence P T α β) :=
  applyBranch parabolic_periodic_dirichlet_exists_unique H

/-- Inspect the derivative boundary coefficients before looking for a Dirichlet witness. -/
noncomputable def dispatch_periodic_existence {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (witness : Option (PLift (PeriodicDirichletExistenceHyp P T α β))) :
    DispatchOutcome (PeriodicDirichletExistence P T α β) :=
  if P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0 then .missing .robinPeriodicExistenceEngine
  else match witness with
    | some H => dispatch_periodic_dirichlet_existence H.down
    | none => .missing (.witnessNotProvided "periodic Dirichlet data")

/-- Nonzero normal-derivative coefficients always route to the missing Robin engine. -/
theorem dispatch_periodic_existence_robin {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (witness : Option (PLift (PeriodicDirichletExistenceHyp P T α β)))
    (h : P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0) :
    dispatch_periodic_existence witness = .missing .robinPeriodicExistenceEngine := by
  simp only [dispatch_periodic_existence, ite_eq_left h]

/-- If both derivative coefficients vanish, no witness means no certification. -/
theorem dispatch_periodic_existence_missing_witness {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (hl : P.bcLeft.beta = 0) (hr : P.bcRight.beta = 0) :
    dispatch_periodic_existence (P := P) (T := T) (α := α) (β := β) none =
      .missing (.witnessNotProvided "periodic Dirichlet data") := by
  simp [dispatch_periodic_existence, hl, hr]

/-- A witness supplies normalized Dirichlet boundaries and yields the full certificate. -/
theorem dispatch_periodic_existence_certified {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (H : PeriodicDirichletExistenceHyp P T α β) :
    dispatch_periodic_existence (some ⟨H⟩) = .certified (parabolic_periodic_dirichlet_exists_unique H) := by
  have hl : P.bcLeft.beta = 0 := congrArg BoundaryOp1D.beta H.data.left
  have hr : P.bcRight.beta = 0 := congrArg BoundaryOp1D.beta H.data.right
  simp [dispatch_periodic_existence, hl, hr, dispatch_periodic_dirichlet_existence, applyBranch]


end
end M7a1D
