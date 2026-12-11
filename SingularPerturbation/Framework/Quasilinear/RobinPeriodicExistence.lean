/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.Quasilinear.Interface

/-! Name the instance proofs that appear in exported types and equation lemmas. -/
namespace M8aRobinQL
theorem natTwoAtLeastTwo : (2 : ℕ).AtLeastTwo := inferInstance
theorem natThreeAtLeastTwo : (3 : ℕ).AtLeastTwo := inferInstance
theorem complexContinuousRealSMul : ContinuousSMul ℝ ℂ := inferInstance
end M8aRobinQL
attribute [local instance 2000] M8aRobinQL.natTwoAtLeastTwo M8aRobinQL.natThreeAtLeastTwo M8aRobinQL.complexContinuousRealSMul

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter
open scoped Interval Topology

noncomputable section

private def modeRootRe (z : ℂ) : ℝ := Real.sqrt ((‖z‖ + z.re) / 2)

private def modeRoot (z : ℂ) : ℂ := ⟨modeRootRe z, z.im / (2 * modeRootRe z)⟩

private theorem modeRootRe_pos {z : ℂ} (hz : 0 < z.re) : 0 < modeRootRe z := by
  apply Real.sqrt_pos.2
  linarith [Complex.re_le_norm z]

private theorem modeRoot_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (modeRoot z).re :=
  modeRootRe_pos hz

private theorem modeRoot_sq {z : ℂ} (hz : 0 < z.re) : modeRoot z ^ 2 = z := by
  have hp := modeRootRe_pos hz
  have hp2 : modeRootRe z ^ 2 = (‖z‖ + z.re) / 2 :=
    Real.sq_sqrt (by linarith [Complex.re_le_norm z])
  have hiv : (z.im / (2 * modeRootRe z)) ^ 2 = (‖z‖ - z.re) / 2 := by
    field_simp [hp.ne']
    nlinarith [Complex.sq_norm_sub_sq_re z,
      congrArg (fun r : ℝ => r * (‖z‖ - z.re)) hp2]
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, modeRoot]
    nlinarith [hiv]
  · simp only [pow_two, Complex.mul_im, modeRoot]
    field_simp [hp.ne']
    ring

private def modeExp (c : ℂ) (d x : ℝ) : ℂ := Complex.exp (c * ((x - d : ℝ) : ℂ))

private theorem modeExp_deriv (c : ℂ) (d x : ℝ) :
    HasDerivAt (modeExp c d) (c * modeExp c d x) x := by
  have H := Complex.ofRealCLM.hasDerivAt.scomp x ((hasDerivAt_id x).sub_const d)
  convert (H.const_mul c).cexp using 1
  · rfl
  · simp [modeExp, mul_comm]

private def modePrimitive (c : ℂ) (a : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  modeExp c 0 x * ∫ y in a..x, modeExp (-c) 0 y * h y

private theorem modePrimitive_deriv (c : ℂ) (a : ℝ) {h : ℝ → ℂ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (modePrimitive c a h) (c * modePrimitive c a h x + h x) x := by
  have hC : Continuous (fun y => modeExp (-c) 0 y * h y) :=
    (continuous_iff_continuousAt.2 (fun y => (modeExp_deriv (-c) 0 y).continuousAt)).mul hh
  have hF := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable a x)
    hC.stronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have he : modeExp c 0 x * modeExp (-c) 0 x = 1 := by
    simp only [modeExp, sub_zero, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have he' : modeExp c 0 x * (modeExp (-c) 0 x * h x) = h x := by rw [← mul_assoc, he, one_mul]
  convert (modeExp_deriv c 0 x).mul hF using 1
  · rfl
  · rw [he']
    unfold modePrimitive
    ring

private def modePart (c : ℂ) (a : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (modePrimitive c a h x - modePrimitive (-c) a h x) / (2 * c)

private def modePartDx (c : ℂ) (a : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (modePrimitive c a h x + modePrimitive (-c) a h x) / 2

private theorem modePart_deriv (c : ℂ) (hc : c ≠ 0) (a : ℝ) {h : ℝ → ℂ}
    (hh : Continuous h) (x : ℝ) : HasDerivAt (modePart c a h) (modePartDx c a h x) x := by
  convert ((modePrimitive_deriv c a hh x).sub (modePrimitive_deriv (-c) a hh x)).div_const (2*c)
    using 1
  · rfl
  · unfold modePartDx
    field_simp [hc]
    ring

private theorem modePartDx_deriv (c : ℂ) (a : ℝ) {h : ℝ → ℂ}
    (hh : Continuous h) (x : ℝ) :
    HasDerivAt (modePartDx c a h) (c^2 * modePart c a h x + h x) x := by
  convert ((modePrimitive_deriv c a hh x).add (modePrimitive_deriv (-c) a hh x)).div_const 2
    using 1
  · rfl
  · unfold modePart
    by_cases hz : c = 0
    · simp [hz]
    · field_simp [hz]
      ring

private def robinPlus (B : BoundaryOp1D) (c : ℂ) : ℂ := B.alpha + (B.beta : ℂ) * c

private def robinMinus (B : BoundaryOp1D) (c : ℂ) : ℂ := B.alpha - (B.beta : ℂ) * c

private theorem robinPlus_ne {B : BoundaryOp1D} (hB : B.IsStrictRobinOrDirichlet)
    {c : ℂ} (hc : 0 < c.re) : robinPlus B c ≠ 0 := by
  intro h
  have hz : (robinPlus B c).re = 0 := by rw [h]; rfl
  have hp := add_pos_of_pos_of_nonneg hB.1 (mul_nonneg hB.2 hc.le)
  simpa [robinPlus, Complex.add_re, Complex.mul_re] using hp.ne' <| by
    simpa [robinPlus, Complex.add_re, Complex.mul_re] using hz

private theorem norm_robinMinus_le {B : BoundaryOp1D} (hB : B.IsStrictRobinOrDirichlet)
    {c : ℂ} (hc : 0 < c.re) : ‖robinMinus B c‖ ≤ ‖robinPlus B c‖ := by
  have h : ‖robinMinus B c‖ ^ 2 ≤ ‖robinPlus B c‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, robinMinus, robinPlus, Complex.sub_re,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, add_zero, zero_sub, neg_mul_neg]
    nlinarith only [mul_nonneg hB.1.le (mul_nonneg hB.2 hc.le)]
  nlinarith only [h, norm_nonneg (robinMinus B c), norm_nonneg (robinPlus B c)]

private def robinReflection (D : Domain1D) (B : BoundaryOp1D) (c : ℂ) : ℂ :=
  robinMinus B c / robinPlus B c * modeExp (-c) D.a D.b

private theorem norm_robinReflection_lt {D : Domain1D} {B : BoundaryOp1D}
    (hB : B.IsStrictRobinOrDirichlet) {c : ℂ} (hc : 0 < c.re) :
    ‖robinReflection D B c‖ < 1 := by
  have hp : 0 < ‖robinPlus B c‖ := norm_pos_iff.mpr (robinPlus_ne hB hc)
  have he : ‖modeExp (-c) D.a D.b‖ < 1 := by
    rw [modeExp, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa [Complex.mul_re, Complex.neg_re] using
      neg_lt_zero.mpr (mul_pos hc (sub_pos.mpr D.hab))
  have hr : ‖robinMinus B c‖ / ‖robinPlus B c‖ ≤ 1 :=
    (div_le_one hp).2 (norm_robinMinus_le hB hc)
  rw [robinReflection, norm_mul, norm_div]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt he

private theorem robinDet_ne {D : Domain1D} {L R : BoundaryOp1D}
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) {c : ℂ}
    (hc : 0 < c.re) : 1 - robinReflection D L c * robinReflection D R c ≠ 0 := by
  intro he
  have hr := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one, norm_mul] at hr
  exact ((mul_le_of_le_one_left (norm_nonneg _) (norm_robinReflection_lt hL hc).le).trans_lt
    (norm_robinReflection_lt hR hc)).ne hr.symm

private def modeLeft (B : BoundaryOp1D) (v q : ℂ) : ℂ := (B.alpha : ℂ) * v - (B.beta : ℂ) * q
private def modeRight (B : BoundaryOp1D) (v q : ℂ) : ℂ := (B.alpha : ℂ) * v + (B.beta : ℂ) * q

private theorem modeExp_swap (c : ℂ) (a b : ℝ) : modeExp c b a = modeExp (-c) a b := by
  unfold modeExp
  push_cast
  congr 1
  ring

private theorem modeExp_self (c : ℂ) (a : ℝ) : modeExp c a a = 1 := by simp [modeExp]

private theorem modeRoot_ne {z : ℂ} (hz : 0 < z.re) : modeRoot z ≠ 0 := by
  intro h
  simpa [h] using modeRoot_re_pos hz

/-- The spatial resolvent for one time mode. Positive Robin coefficients include the two
Dirichlet endpoints when the corresponding derivative coefficient vanishes. -/
theorem robin_spatial_mode_exists (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {z : ℂ} (hz : 0 < z.re) {h : ℝ → ℂ} (hh : Continuous h) (gL gR : ℂ) :
    ∃ (v q : ℝ → ℂ), (∀ x, HasDerivAt v (q x) x) ∧
      (∀ x, HasDerivAt q (z * v x + h x) x) ∧
      (L.alpha : ℂ) * v D.a - (L.beta : ℂ) * q D.a = gL ∧
      (R.alpha : ℂ) * v D.b + (R.beta : ℂ) * q D.b = gR := by
  let c := modeRoot z
  have hc : 0 < c.re := modeRoot_re_pos hz
  have hcn : c ≠ 0 := modeRoot_ne hz
  have hcs : c ^ 2 = z := modeRoot_sq hz
  let f := modePart c D.a h
  let p := modePartDx c D.a h
  let wL := modeExp (-c) D.a
  let wR := modeExp c D.b
  let sL := robinReflection D L c
  let sR := robinReflection D R c
  let rL := (gL - modeLeft L (f D.a) (p D.a)) / robinPlus L c
  let rR := (gR - modeRight R (f D.b) (p D.b)) / robinPlus R c
  let kL := (rL - sL * rR) / (1 - sL * sR)
  let kR := (rR - sR * rL) / (1 - sL * sR)
  have hd : 1 - sL * sR ≠ 0 := robinDet_ne hL hR hc
  have hkL : kL + sL * kR = rL := by
    dsimp only [kL, kR]
    field_simp [hd]
    ring
  have hkR : sR * kL + kR = rR := by
    have hd' : 1 - sR * sL ≠ 0 := by simpa only [mul_comm sR] using hd
    dsimp only [kL, kR]
    field_simp [hd, hd']
    ring
  refine ⟨fun x => f x + (kL * wL x + kR * wR x),
    fun x => p x + (kL * (-c * wL x) + kR * (c * wR x)), ?_, ?_, ?_, ?_⟩
  · intro x
    exact (modePart_deriv c hcn D.a hh x).add
      (((modeExp_deriv (-c) D.a x).const_mul kL).add ((modeExp_deriv c D.b x).const_mul kR))
  · intro x
    have hl := ((modeExp_deriv (-c) D.a x).const_mul (-c)).const_mul kL
    have hr := ((modeExp_deriv c D.b x).const_mul c).const_mul kR
    convert (modePartDx_deriv c D.a hh x).add (hl.add hr) using 1
    dsimp only [f, wL, wR, Pi.add_apply]
    rw [← hcs]
    ring
  · change modeLeft L (f D.a + (kL * wL D.a + kR * wR D.a))
      (p D.a + (kL * (-c * wL D.a) + kR * (c * wR D.a))) = gL
    have hwL : wL D.a = 1 := modeExp_self (-c) D.a
    have hwR : wR D.a = modeExp (-c) D.a D.b := modeExp_swap c D.a D.b
    have hp := robinPlus_ne hL hc
    have hs : robinPlus L c * sL = robinMinus L c * wR D.a := by
      rw [hwR]
      dsimp only [sL, robinReflection]
      field_simp [hp]
    have he : robinPlus L c * rL = gL - modeLeft L (f D.a) (p D.a) := by
      dsimp only [rL]
      field_simp [hp]
    calc
      _ = modeLeft L (f D.a) (p D.a) + robinPlus L c * (kL + sL * kR) := by
        rw [mul_add, ← mul_assoc (robinPlus L c), hs, hwL]
        unfold modeLeft robinPlus robinMinus
        ring
      _ = gL := by rw [hkL, he]; ring
  · change modeRight R (f D.b + (kL * wL D.b + kR * wR D.b))
      (p D.b + (kL * (-c * wL D.b) + kR * (c * wR D.b))) = gR
    have hp := robinPlus_ne hR hc
    have hwR : wR D.b = 1 := modeExp_self c D.b
    have hs : robinPlus R c * sR = robinMinus R c * wL D.b := by
      dsimp only [sR, robinReflection, wL]
      field_simp [hp]
    have he : robinPlus R c * rR = gR - modeRight R (f D.b) (p D.b) := by
      dsimp only [rR]
      field_simp [hp]
    calc
      _ = modeRight R (f D.b) (p D.b) + robinPlus R c * (sR * kL + kR) := by
        rw [mul_add, ← mul_assoc (robinPlus R c), hs, hwR]
        unfold modeRight robinPlus robinMinus
        ring
      _ = gR := by rw [hkR, he]; ring

private theorem hasDerivAt_modeConj {v : ℝ → ℂ} {q : ℂ} {x : ℝ}
    (hv : HasDerivAt v q x) : HasDerivAt (fun y => star (v y)) (star q) x := by
  exact Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hv

private theorem robinTrace_left {B : BoundaryOp1D} (hB : B.IsStrictRobinOrDirichlet)
    {v q : ℂ} (h : modeLeft B v q = 0) :
    q * star v = ((B.alpha / B.beta * ‖v‖ ^ 2 : ℝ) : ℂ) := by
  have hz : (B.alpha : ℂ) * v = (B.beta : ℂ) * q := sub_eq_zero.mp h
  by_cases hb : B.beta = 0
  · have ha : (B.alpha : ℂ) ≠ 0 := by exact_mod_cast hB.1.ne'
    have he : v = 0 := (mul_eq_zero.mp (by simpa [hb] using hz)).resolve_left ha
    simp [he]
  · have hβ : (B.beta : ℂ) ≠ 0 := by exact_mod_cast hb
    have he : q = ((B.alpha / B.beta : ℝ) : ℂ) * v := by
      push_cast
      field_simp [hβ]
      linear_combination -hz
    rw [he, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_mul]

private theorem robinTrace_right {B : BoundaryOp1D} (hB : B.IsStrictRobinOrDirichlet)
    {v q : ℂ} (h : modeRight B v q = 0) :
    q * star v = ((-(B.alpha / B.beta * ‖v‖ ^ 2) : ℝ) : ℂ) := by
  have he : modeLeft B v (-q) = 0 := by simpa [modeLeft, modeRight] using h
  have hh := robinTrace_left hB he
  rw [neg_mul, neg_eq_iff_eq_neg, ← Complex.ofReal_neg] at hh
  exact hh

/-- Integration by parts for the complex mode. The signs in the boundary term correspond to
left and right spatial derivatives measured in the same increasing coordinate. -/
theorem robin_spatial_mode_energy (D : Domain1D) {ν : ℝ} (z : ℂ)
    {v q f : ℝ → ℂ} (hf : Continuous f)
    (hv : ∀ x, HasDerivAt v (q x) x)
    (hq : ∀ x, HasDerivAt q ((z * v x - f x) / ν) x) (hν : ν ≠ 0) :
    z * ((∫ x in D.a..D.b, ‖v x‖ ^ 2 : ℝ) : ℂ) +
      (ν : ℂ) * ((∫ x in D.a..D.b, ‖q x‖ ^ 2 : ℝ) : ℂ) -
      (ν : ℂ) * (q D.b * star (v D.b) - q D.a * star (v D.a)) =
      ∫ x in D.a..D.b, f x * star (v x) := by
  have hcv : Continuous v := continuous_iff_continuousAt.2 (fun x => (hv x).continuousAt)
  have hcq : Continuous q := continuous_iff_continuousAt.2 (fun x => (hq x).continuousAt)
  have hv2 : Continuous (fun x => ((‖v x‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hcv.norm.pow 2)
  have hq2 : Continuous (fun x => ((‖q x‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hcq.norm.pow 2)
  have hcf : Continuous (fun x => f x * star (v x)) := hf.mul hcv.star
  have hn : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hd (x : ℝ) : HasDerivAt (fun y => (ν : ℂ) * (q y * star (v y)))
      (z * (‖v x‖ ^ 2 : ℝ) + (ν : ℂ) * (‖q x‖ ^ 2 : ℝ) - f x * star (v x)) x := by
    convert ((hq x).mul (hasDerivAt_modeConj (hv x))).const_mul (ν : ℂ) using 1
    rw [Complex.sq_norm, Complex.sq_norm, ← Complex.mul_conj, ← Complex.mul_conj]
    rw [Complex.star_def]
    field_simp [hn]
    ring
  have hi : Continuous (fun x => z * (‖v x‖ ^ 2 : ℝ) + (ν : ℂ) * (‖q x‖ ^ 2 : ℝ) - f x * star (v x)) :=
    (hv2.const_mul z |>.add (hq2.const_mul (ν : ℂ))).sub hcf
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hi.intervalIntegrable D.a D.b)
  have hsub := intervalIntegral.integral_sub (μ := volume)
    ((hv2.const_mul z).add (hq2.const_mul (ν : ℂ)) |>.intervalIntegrable D.a D.b)
    (hcf.intervalIntegrable _ _)
  simp only [Pi.add_apply] at hsub
  rw [hsub, intervalIntegral.integral_add ((hv2.const_mul z).intervalIntegrable _ _)
      ((hq2.const_mul (ν : ℂ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal]
  linear_combination he

private def spaceL2 (D : Domain1D) (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ x in D.a..D.b, ‖f x‖ ^ 2)

private theorem spaceL2_nonneg (D : Domain1D) (f : ℝ → ℂ) : 0 ≤ spaceL2 D f := Real.sqrt_nonneg _

private theorem spaceL2_sq (D : Domain1D) (f : ℝ → ℂ) :
    spaceL2 D f ^ 2 = ∫ x in D.a..D.b, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg D.hab.le (fun _ _ => sq_nonneg _))

private theorem spaceL2_memLp {a b : ℝ} {f : ℝ → ℂ} (h : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn (s := Icc a b)
  exact MemLp.of_bound h.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall (fun x hx => hC x (Ioc_subset_Icc_self hx))))

private theorem spaceL2_mul (D : Domain1D) {f v : ℝ → ℂ}
    (hf : Continuous f) (hv : Continuous v) :
    (∫ x in D.a..D.b, ‖f x‖ * ‖v x‖) ≤ spaceL2 D f * spaceL2 D v := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Ioc D.a D.b))
    Real.HolderConjugate.two_two (by simpa using spaceL2_memLp (a := D.a) (b := D.b) hf)
    (by simpa using spaceL2_memLp (a := D.a) (b := D.b) hv)
  simp only [Real.rpow_two] at h
  simpa only [spaceL2, intervalIntegral.integral_of_le D.hab.le, Real.sqrt_eq_rpow, one_div] using h

private theorem spaceL2_cauchy (D : Domain1D) {f v : ℝ → ℂ}
    (hf : Continuous f) (hv : Continuous v) :
    ‖∫ x in D.a..D.b, f x * star (v x)‖ ≤ spaceL2 D f * spaceL2 D v := by
  apply (intervalIntegral.norm_integral_le_integral_norm D.hab.le).trans
  simpa only [norm_mul, norm_star] using spaceL2_mul D hf hv

/-- The dissipative estimate for a homogeneous pair of positive Robin conditions, including
Dirichlet traces. The imaginary part also bounds the response at high temporal frequency. -/
theorem robin_spatial_mode_energy_bounds (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν : ℝ} (hν : 0 < ν) (z : ℂ) {v q f : ℝ → ℂ} (hf : Continuous f)
    (hv : ∀ x, HasDerivAt v (q x) x)
    (hq : ∀ x, HasDerivAt q ((z * v x - f x) / ν) x)
    (hl : (L.alpha : ℂ) * v D.a - (L.beta : ℂ) * q D.a = 0)
    (hr : (R.alpha : ℂ) * v D.b + (R.beta : ℂ) * q D.b = 0) :
    z.re * (∫ x in D.a..D.b, ‖v x‖ ^ 2) + ν * (∫ x in D.a..D.b, ‖q x‖ ^ 2) ≤
      (∫ x in D.a..D.b, (f x * star (v x)).re) ∧
    |z.im| * (∫ x in D.a..D.b, ‖v x‖ ^ 2) ≤
      Real.sqrt (∫ x in D.a..D.b, ‖f x‖ ^ 2) * Real.sqrt (∫ x in D.a..D.b, ‖v x‖ ^ 2) := by
  have hcv : Continuous v := continuous_iff_continuousAt.2 (fun x => (hv x).continuousAt)
  have he := robin_spatial_mode_energy D z hf hv hq hν.ne'
  rw [robinTrace_left hL (show modeLeft L (v D.a) (q D.a) = 0 from hl),
    robinTrace_right hR (show modeRight R (v D.b) (q D.b) = 0 from hr),
    ← Complex.ofReal_sub, ← Complex.ofReal_mul] at he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, mul_zero, zero_mul, zero_add, add_zero, sub_zero] at him
  constructor
  · have H : (∫ x in D.a..D.b, (f x * star (v x)).re) =
        (∫ x in D.a..D.b, f x * star (v x)).re :=
      intervalIntegral.intervalIntegral_re ((hf.mul hcv.star).intervalIntegrable _ _)
    rw [H, ← hre]
    have hl0 := mul_nonneg (div_nonneg hL.1.le hL.2) (sq_nonneg ‖v D.a‖)
    have hr0 := mul_nonneg (div_nonneg hR.1.le hR.2) (sq_nonneg ‖v D.b‖)
    linarith only [mul_nonpos_of_nonneg_of_nonpos hν.le (show
      -(R.alpha / R.beta * ‖v D.b‖ ^ 2) - L.alpha / L.beta * ‖v D.a‖ ^ 2 ≤ 0 by linarith)]
  · have hA := intervalIntegral.integral_nonneg (μ := volume) D.hab.le (f := fun x => ‖v x‖ ^ 2)
      (fun _ _ => sq_nonneg _)
    calc
      _ = |z.im * (∫ x in D.a..D.b, ‖v x‖ ^ 2)| := by rw [abs_mul, abs_of_nonneg hA]
      _ ≤ _ := by
        rw [him]
        exact (Complex.abs_im_le_norm _).trans (spaceL2_cauchy D hf hcv)

private theorem hasDerivAt_modeNormSq {v : ℝ → ℂ} {q : ℂ} {x : ℝ} (h : HasDerivAt v q x) :
    HasDerivAt (fun y => ‖v y‖ ^ 2) (2 * (q * star (v x)).re) x := by
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h.mul (hasDerivAt_modeConj h)) using 1
  · funext y
    simp [Complex.sq_norm, Complex.mul_conj]
  · simp [Complex.mul_re, Complex.add_re]
    ring

private theorem spaceL2_pointwise (D : Domain1D) {v q : ℝ → ℂ} (hq : Continuous q)
    (hv : ∀ x, HasDerivAt v (q x) x) {x : ℝ} (hx : x ∈ D.closed) :
    ‖v x‖ ^ 2 ≤ spaceL2 D v ^ 2 / D.length + 2 * spaceL2 D q * spaceL2 D v := by
  have hcv : Continuous v := continuous_iff_continuousAt.2 (fun y => (hv y).continuousAt)
  let C := 2 * spaceL2 D q * spaceL2 D v
  have hc : Continuous (fun y => 2 * (q y * star (v y)).re) :=
    (Complex.continuous_re.comp (hq.mul hcv.star)).const_mul 2
  have hI : Continuous (fun y => 2 * ‖q y‖ * ‖v y‖) := (hq.norm.const_mul 2).mul hcv.norm
  have hnorm (y : ℝ) : ‖2 * (q y * star (v y)).re‖ ≤ 2 * ‖q y‖ * ‖v y‖ := by
    calc
      _ = 2 * |(q y * star (v y)).re| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * ‖q y * star (v y)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ = _ := by rw [norm_mul, norm_star, ← mul_assoc]
  have hsub {a b : ℝ} (ha : D.a ≤ a) (hab : a ≤ b) (hb : b ≤ D.b) :
      |‖v b‖ ^ 2 - ‖v a‖ ^ 2| ≤ C := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_modeNormSq (hv y))
      (hc.intervalIntegrable a b), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab (hc.norm.intervalIntegrable _ _)
      (hI.intervalIntegrable _ _) (fun y _ => hnorm y)).trans ?_
    refine (intervalIntegral.integral_mono_interval ha hab hb
      (f := fun y => 2 * ‖q y‖ * ‖v y‖)
      (Filter.Eventually.of_forall (fun y => mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg (q y)))
        (norm_nonneg (v y)))) (hI.intervalIntegrable D.a D.b)).trans ?_
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, C]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (spaceL2_mul D hq hcv) (by norm_num : (0 : ℝ) ≤ 2)
  have he (y : ℝ) (hy : y ∈ D.closed) : ‖v x‖ ^ 2 ≤ ‖v y‖ ^ 2 + C := by
    rcases le_total y x with h | h
    · have hp := (le_abs_self _).trans (hsub hy.1 h hx.2)
      linarith
    · have hp := (neg_le_abs _).trans (hsub hx.1 h hy.2)
      linarith
  have hvp : Continuous (fun y => ‖v y‖ ^ 2) := hcv.norm.pow 2
  have hC : Continuous (fun _ : ℝ => C) := continuous_const
  have hc' : Continuous (fun _ : ℝ => ‖v x‖ ^ 2) := continuous_const
  have h' := intervalIntegral.integral_mono_on (μ := volume) D.hab.le
    (hc'.intervalIntegrable D.a D.b) ((hvp.add hC).intervalIntegrable D.a D.b) he
  have hIeq (r : ℝ) : (∫ _ in D.a..D.b, r) = D.length * r := by
    rw [intervalIntegral.integral_const, smul_eq_mul, Domain1D.length]
  simp only [Pi.add_apply] at h'
  rw [hIeq, intervalIntegral.integral_add (hvp.intervalIntegrable _ _)
    (hC.intervalIntegrable _ _), hIeq, ← spaceL2_sq] at h'
  have hdiv := (le_div_iff₀ D.length_pos).mpr (by simpa only [mul_comm D.length] using h')
  simpa only [add_div, mul_div_cancel_right₀ _ D.length_pos.ne', C] using hdiv

private theorem spaceL2_triangle (D : Domain1D) {f v : ℝ → ℂ}
    (hf : Continuous f) (hv : Continuous v) : spaceL2 D (f + v) ≤ spaceL2 D f + spaceL2 D v := by
  have hC := spaceL2_mul D hf hv
  have hI : Continuous (fun x => (‖f x‖ + ‖v x‖) ^ 2) := (hf.norm.add hv.norm).pow 2
  have hF : Continuous (fun x => ‖f x‖ ^ 2) := hf.norm.pow 2
  have hV : Continuous (fun x => ‖v x‖ ^ 2) := hv.norm.pow 2
  have hP : Continuous (fun x => 2 * (‖f x‖ * ‖v x‖)) := (hf.norm.mul hv.norm).const_mul 2
  have h := intervalIntegral.integral_mono_on (μ := volume) D.hab.le
    ((hf.add hv).norm.pow 2 |>.intervalIntegrable D.a D.b) (hI.intervalIntegrable _ _)
    (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (v x)) _)
  have he : (fun x => (‖f x‖ + ‖v x‖) ^ 2) =
      fun x => (‖f x‖ ^ 2 + ‖v x‖ ^ 2) + 2 * (‖f x‖ * ‖v x‖) := by ext x; ring
  have hFV := intervalIntegral.integral_add (μ := volume) (hF.intervalIntegrable D.a D.b)
    (hV.intervalIntegrable D.a D.b)
  have hFVP := intervalIntegral.integral_add (μ := volume)
    ((hF.add hV).intervalIntegrable D.a D.b) (hP.intervalIntegrable D.a D.b)
  simp only [Pi.add_apply] at hFVP hFV h
  change (∫ x in D.a..D.b, ‖(f + v) x‖ ^ 2) ≤ _ at h
  rw [← spaceL2_sq, he, hFVP, hFV, intervalIntegral.integral_const_mul, ← spaceL2_sq, ← spaceL2_sq] at h
  nlinarith only [h, hC, spaceL2_nonneg D (f + v), spaceL2_nonneg D f, spaceL2_nonneg D v]

private theorem spaceL2_const_mul (D : Domain1D) (c : ℂ) (f : ℝ → ℂ) :
    spaceL2 D (fun x => c * f x) = ‖c‖ * spaceL2 D f := by
  simp only [spaceL2, norm_mul, mul_pow, intervalIntegral.integral_const_mul,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

private theorem spaceL2_mode (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) {v q f : ℝ → ℂ} (hf : Continuous f)
    (hv : ∀ x, HasDerivAt v (q x) x)
    (hq : ∀ x, HasDerivAt q ((z * v x - f x) / ν) x)
    (hl : (L.alpha : ℂ) * v D.a - (L.beta : ℂ) * q D.a = 0)
    (hr : (R.alpha : ℂ) * v D.b + (R.beta : ℂ) * q D.b = 0) :
    spaceL2 D v ≤ 2 * spaceL2 D f / ‖z‖ ∧
      spaceL2 D q ≤ Real.sqrt (2 / (ν * ‖z‖)) * spaceL2 D f := by
  have hcv : Continuous v := continuous_iff_continuousAt.2 (fun x => (hv x).continuousAt)
  have hC := spaceL2_cauchy D hf hcv
  obtain ⟨hre, him⟩ := robin_spatial_mode_energy_bounds D L R hL hR hν z hf hv hq hl hr
  have he : (∫ x in D.a..D.b, (f x * star (v x)).re) =
      (∫ x in D.a..D.b, f x * star (v x)).re :=
    intervalIntegral.intervalIntegral_re ((hf.mul hcv.star).intervalIntegrable _ _)
  rw [he, ← spaceL2_sq, ← spaceL2_sq] at hre
  replace hre := hre.trans ((Complex.re_le_norm _).trans hC)
  change |z.im| * (∫ x in D.a..D.b, ‖v x‖ ^ 2) ≤ spaceL2 D f * spaceL2 D v at him
  rw [← spaceL2_sq] at him
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hzN : ‖z‖ ≤ z.re + |z.im| := by
    simpa only [abs_of_pos hz] using Complex.norm_le_abs_re_add_abs_im z
  have hA : spaceL2 D v ≤ 2 * spaceL2 D f / ‖z‖ := by
    apply (le_div_iff₀ hz0).mpr
    rcases (spaceL2_nonneg D v).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact mul_nonneg (by norm_num) (spaceL2_nonneg D f)
    · apply (mul_le_mul_iff_left₀ h).mp
      nlinarith only [mul_le_mul_of_nonneg_right hzN (sq_nonneg (spaceL2 D v)), hre, him,
        mul_nonneg hν.le (sq_nonneg (spaceL2 D q))]
  refine ⟨hA, ?_⟩
  have hqA : ν * spaceL2 D q ^ 2 ≤ 2 * spaceL2 D f ^ 2 / ‖z‖ := by
    have H := mul_le_mul_of_nonneg_left hA (spaceL2_nonneg D f)
    rw [mul_div_assoc'] at H
    have heq : spaceL2 D f * (2 * spaceL2 D f) = 2 * spaceL2 D f ^ 2 := by ring
    rw [heq] at H
    linarith only [hre, mul_nonneg hz.le (sq_nonneg (spaceL2 D v)), H]
  have hd : 0 ≤ 2 / (ν * ‖z‖) := by positivity
  have hpow : ν * (Real.sqrt (2 / (ν * ‖z‖)) * spaceL2 D f) ^ 2 = 2 * spaceL2 D f ^ 2 / ‖z‖ := by
    rw [mul_pow, Real.sq_sqrt hd]
    field_simp
  rw [← hpow] at hqA
  apply (sq_le_sq₀ (spaceL2_nonneg D q)
    (mul_nonneg (Real.sqrt_nonneg (2 / (ν * ‖z‖))) (spaceL2_nonneg D f))).mp
  exact (mul_le_mul_iff_left₀ hν).mp (by simpa only [mul_comm ν] using hqA)

/-- The homogeneous Robin resolvent maps a spatial `L²` forcing to pointwise values of the
solution and its derivative, with respective high-frequency orders `|z|⁻³ᐟ⁴` and `|z|⁻¹ᐟ⁴`. -/
theorem robin_spatial_mode_pointwise_bounds (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) {v q f : ℝ → ℂ} (hf : Continuous f)
    (hv : ∀ x, HasDerivAt v (q x) x)
    (hq : ∀ x, HasDerivAt q ((z * v x - f x) / ν) x)
    (hl : (L.alpha : ℂ) * v D.a - (L.beta : ℂ) * q D.a = 0)
    (hr : (R.alpha : ℂ) * v D.b + (R.beta : ℂ) * q D.b = 0)
    {x : ℝ} (hx : x ∈ D.closed) :
    let F := Real.sqrt (∫ y in D.a..D.b, ‖f y‖ ^ 2)
    let A := 2 * F / ‖z‖
    let B := Real.sqrt (2 / (ν * ‖z‖)) * F
    ‖v x‖ ^ 2 ≤ A ^ 2 / D.length + 2 * B * A ∧
      ‖q x‖ ^ 2 ≤ B ^ 2 / D.length + 2 * (3 * F / ν) * B := by
  let F := spaceL2 D f
  let A := 2 * F / ‖z‖
  let B := Real.sqrt (2 / (ν * ‖z‖)) * F
  have hF := spaceL2_nonneg D f
  change 0 ≤ F at hF
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hcv : Continuous v := continuous_iff_continuousAt.2 (fun y => (hv y).continuousAt)
  have hcq : Continuous q := continuous_iff_continuousAt.2 (fun y => (hq y).continuousAt)
  obtain ⟨hA, hB⟩ := spaceL2_mode D L R hL hR hν hz hf hv hq hl hr
  change spaceL2 D v ≤ A at hA
  change spaceL2 D q ≤ B at hB
  let p : ℝ → ℂ := fun y => (z * v y - f y) / ν
  have hp : Continuous p := ((hcv.const_mul z).sub hf).div_const _
  have hq' : spaceL2 D p ≤ 3 * F / ν := by
    have H := spaceL2_triangle D (hcv.const_mul z) hf.neg
    have hf' : spaceL2 D (-f) = F := by simp [spaceL2, F]
    rw [spaceL2_const_mul, hf'] at H
    have he : p = fun y => (ν : ℂ)⁻¹ * ((fun x => z * v x) + -f) y := by
      funext y
      simp only [p, Pi.add_apply, Pi.neg_apply, div_eq_mul_inv]
      ring
    have hbound : ‖z‖ * spaceL2 D v + F ≤ 3 * F := by
      have H' := (le_div_iff₀ hz0).mp hA
      linarith
    rw [he, spaceL2_const_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hν.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (H.trans hbound) (inv_nonneg.mpr hν.le)
  change ‖v x‖ ^ 2 ≤ A ^ 2 / D.length + 2 * B * A ∧
    ‖q x‖ ^ 2 ≤ B ^ 2 / D.length + 2 * (3 * F / ν) * B
  constructor
  · apply (spaceL2_pointwise D hcq hv hx).trans
    exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (spaceL2_nonneg D v) hA 2)
      D.length_pos.le) (mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) hA
      (spaceL2_nonneg D v) (mul_nonneg (by norm_num) ((spaceL2_nonneg D q).trans hB)))
  · apply (spaceL2_pointwise D hp hq hx).trans
    exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (spaceL2_nonneg D q) hB 2)
      D.length_pos.le) (mul_le_mul (mul_le_mul_of_nonneg_left hq' (by norm_num)) hB
      (spaceL2_nonneg D q) (mul_nonneg (by norm_num) ((spaceL2_nonneg D p).trans hq')))

def timeFrequency (T : ℝ) (n : ℤ) : ℂ :=
  ((2 * Real.pi * n / T : ℝ) : ℂ) * Complex.I

private def timePhase (T : ℝ) (n : ℤ) : ℝ → ℂ := modeExp (timeFrequency T n) 0

private theorem timePhase_eq_fourier (T : ℝ) (n : ℤ) (t : ℝ) :
    timePhase T n t = fourier n (t : AddCircle T) := by
  rw [fourier_coe_apply, timePhase, modeExp, sub_zero, timeFrequency]
  push_cast
  congr 1
  ring

private theorem timePhase_periodic (T : ℝ) (n : ℤ) : Periodic (timePhase T n) T := by
  intro t
  simp only [timePhase_eq_fourier, AddCircle.coe_add_period]

private theorem timeFrequency_re (T : ℝ) (n : ℤ) : (timeFrequency T n).re = 0 := by
  simp [timeFrequency, Complex.mul_re]

private def realMode (T : ℝ) (n : ℤ) (v : ℝ → ℂ) (x t : ℝ) : ℝ :=
  (v x * timePhase T n t).re

private theorem realMode_space (T : ℝ) (n : ℤ) {v : ℝ → ℂ} {q : ℂ} {x : ℝ} (t : ℝ)
    (hv : HasDerivAt v q x) : HasDerivAt (fun y => realMode T n v y t) (q * timePhase T n t).re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv.mul_const _)

private theorem realMode_time (T : ℝ) (n : ℤ) (v : ℝ → ℂ) (x t : ℝ) :
    HasDerivAt (realMode T n v x)
      (realMode T n (fun y => v y * timeFrequency T n) x t) t := by
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((modeExp_deriv (timeFrequency T n) 0 t).const_mul (v x)) using 1
  · rfl
  · change (v x * timeFrequency T n * timePhase T n t).re =
      (v x * (timeFrequency T n * timePhase T n t)).re
    rw [mul_assoc]

private theorem realMode_continuous (T : ℝ) (n : ℤ) {v : ℝ → ℂ} (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ => realMode T n v p.1 p.2) :=
  Complex.continuous_re.comp ((hv.comp continuous_fst).mul
    ((continuous_iff_continuousAt.2 (fun t => (modeExp_deriv (timeFrequency T n) 0 t).continuousAt)).comp
      continuous_snd))

/-- The periodic linear problem for trigonometric-polynomial forcing and traces. Each sum uses
arbitrary complex coefficients followed by taking real parts, so real data need not be
presented as conjugate-symmetric coefficients. -/
theorem linear_periodic_robin_finset (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν Λ T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (S : Finset ℤ)
    (f : ℤ → ℝ → ℂ) (hf : ∀ n ∈ S, Continuous (f n)) (gL gR : ℤ → ℂ) :
    ∃ (u : ℝ → ℝ → ℝ) (J : ParabolicC21PeriodicOn D T u),
      (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * u x t =
        ∑ n ∈ S, (f n x * fourier n (t : AddCircle T)).re) ∧
      (∀ t, L.alpha * u D.a t - L.beta * J.ux D.a t =
        ∑ n ∈ S, (gL n * fourier n (t : AddCircle T)).re) ∧
      ∀ t, R.alpha * u D.b t + R.beta * J.ux D.b t =
        ∑ n ∈ S, (gR n * fourier n (t : AddCircle T)).re := by
  let k := timeFrequency T
  let z (n : ℤ) : ℂ := (Λ : ℂ) + k n
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hsolve (n : ℤ) (hn : n ∈ S) : ∃ v q : ℝ → ℂ,
      (∀ x, HasDerivAt v (q x) x) ∧ (∀ x, HasDerivAt q ((z n * v x - f n x) / ν) x) ∧
      modeLeft L (v D.a) (q D.a) = gL n ∧ modeRight R (v D.b) (q D.b) = gR n := by
    have hz : 0 < ((z n) / (ν : ℂ)).re := by
      simpa [k, z, Complex.div_ofReal_re, Complex.add_re, timeFrequency_re] using div_pos hΛ hν
    obtain ⟨v,q,hv,hq,hl,hr⟩ := robin_spatial_mode_exists D L R hL hR hz
      ((hf n hn).neg.div_const (ν : ℂ)) (gL n) (gR n)
    exact ⟨v, q, hv, fun x => by
      convert hq x using 1
      simp only [Pi.neg_apply]
      ring, hl, hr⟩
  choose v q hv hq hbl hbr using hsolve
  let V (n : ℤ) : ℝ → ℂ := if h : n ∈ S then v n h else 0
  let Q (n : ℤ) : ℝ → ℂ := if h : n ∈ S then q n h else 0
  let W (n : ℤ) (x : ℝ) := (z n * V n x - f n x) / (ν : ℂ)
  have hv' n (hn : n ∈ S) x : HasDerivAt (V n) (Q n x) x := by simpa [V, Q, hn] using hv n hn x
  have hq' n (hn : n ∈ S) x : HasDerivAt (Q n) (W n x) x := by simpa [V, Q, W, hn] using hq n hn x
  have hV n (hn : n ∈ S) : Continuous (V n) := continuous_iff_continuousAt.2 (fun x => (hv' n hn x).continuousAt)
  have hQ n (hn : n ∈ S) : Continuous (Q n) := continuous_iff_continuousAt.2 (fun x => (hq' n hn x).continuousAt)
  have hW n (hn : n ∈ S) : Continuous (W n) := ((hV n hn).const_mul _ |>.sub (hf n hn)).div_const _
  let U (a : ℤ → ℝ → ℂ) (x t : ℝ) := ∑ n ∈ S, realMode T n (a n) x t
  let Vt (n : ℤ) (x : ℝ) := V n x * k n
  have hcont {a : ℤ → ℝ → ℂ} (ha : ∀ n ∈ S, Continuous (a n)) :
      Continuous (fun p : ℝ × ℝ => U a p.1 p.2) :=
    continuous_finsetSum _ (fun n hn => realMode_continuous T n (ha n hn))
  let J : ParabolicC21PeriodicOn D T (U V) := {
    periodic x _ t := Finset.sum_congr rfl fun n _ => by rw [realMode, realMode, timePhase_periodic T n t]
    continuous := (hcont hV).continuousOn
    ux := U Q
    uxx := U W
    ut := U Vt
    continuous_ux := (hcont hQ).continuousOn
    continuous_uxx := (hcont hW).continuousOn
    continuous_ut := (hcont (fun n hn => (hV n hn).mul_const _)).continuousOn
    space1 x _ t := (HasDerivAt.fun_sum fun n hn => realMode_space T n t (hv' n hn x)).hasDerivWithinAt
    space2 x _ t := (HasDerivAt.fun_sum fun n hn => realMode_space T n t (hq' n hn x)).hasDerivWithinAt
    time x _ t := HasDerivAt.fun_sum (fun n _ => realMode_time T n (V n) x t) }
  refine ⟨U V, J, fun x _ t => ?_, fun t => ?_, fun t => ?_⟩
  · change U Vt x t - ν * U W x t + Λ * U V x t = _
    simp only [U, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← timePhase_eq_fourier]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : Vt n x * timePhase T n t - (ν : ℂ) * (W n x * timePhase T n t) +
        (Λ : ℂ) * (V n x * timePhase T n t) = f n x * timePhase T n t := by
      dsimp only [Vt, W, z]
      field_simp [hνc]
      ring
    simpa [realMode, Complex.add_re, Complex.sub_re, Complex.mul_re] using congrArg Complex.re he
  · change L.alpha * U V D.a t - L.beta * U Q D.a t = _
    simp only [U, Finset.mul_sum, ← Finset.sum_sub_distrib, ← timePhase_eq_fourier]
    refine Finset.sum_congr rfl fun n hn => ?_
    have he : modeLeft L (V n D.a) (Q n D.a) = gL n := by simpa [V, Q, hn] using hbl n hn
    have H := congrArg Complex.re (congrArg (fun c : ℂ => c * timePhase T n t) he)
    simpa [modeLeft, realMode, sub_mul, mul_assoc, Complex.sub_re, Complex.mul_re] using H
  · change R.alpha * U V D.b t + R.beta * U Q D.b t = _
    simp only [U, Finset.mul_sum, ← Finset.sum_add_distrib, ← timePhase_eq_fourier]
    refine Finset.sum_congr rfl fun n hn => ?_
    have he : modeRight R (V n D.b) (Q n D.b) = gR n := by simpa [V, Q, hn] using hbr n hn
    have H := congrArg Complex.re (congrArg (fun c : ℂ => c * timePhase T n t) he)
    simpa [modeRight, realMode, add_mul, mul_assoc, Complex.add_re, Complex.mul_re] using H

private theorem hasDerivWithinAt_closed_tsum (D : Domain1D) {F G : ℤ → ℝ → ℝ}
    {bF bG : ℤ → ℝ} (sF : Summable bF) (sG : Summable bG)
    (hF : ∀ n y, y ∈ D.closed → ‖F n y‖ ≤ bF n)
    (hG : ∀ n y, y ∈ D.closed → ‖G n y‖ ≤ bG n)
    (hder : ∀ n y, HasDerivAt (F n) (G n y) y) (hcG : ∀ n, Continuous (G n))
    {x : ℝ} (hx : x ∈ D.closed) :
    HasDerivWithinAt (fun y => ∑' n, F n y) (∑' n, G n x) D.closed x := by
  let f : ℝ → ℝ := fun y => ∑' n, F n y
  let g : ℝ → ℝ := fun y => ∑' n, G n y
  have hfc : ContinuousOn f D.closed := continuousOn_tsum (fun n =>
    (continuous_iff_continuousAt.2 (fun y => (hder n y).continuousAt)).continuousOn) sF hF
  have hgc : ContinuousOn g D.closed := continuousOn_tsum (fun n => (hcG n).continuousOn) sG hG
  have hi (y : ℝ) (hy : y ∈ D.interior) : HasDerivAt f (g y) y :=
    hasDerivAt_tsum_of_isPreconnected sG isOpen_Ioo (convex_Ioo D.a D.b).isPreconnected
      (fun n z _ => hder n z) (fun n z hz => hG n z (Ioo_subset_Icc_self hz)) hy
      (.of_norm_bounded sF (fun n => hF n y (Ioo_subset_Icc_self hy))) hy
  have hcl : closure D.interior = D.closed := closure_Ioo D.hab.ne
  have hc : ∀ y ∈ closure D.interior, ContinuousWithinAt f D.interior y := by
    rw [hcl]
    exact fun y hy => (hfc y hy).mono Ioo_subset_Icc_self
  have ht : Tendsto (fun y => fderiv ℝ f y) (𝓝[D.interior] x) (𝓝 ((1 : ℝ →L[ℝ] ℝ).smulRight (g x))) := by
    have H := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.tendsto.comp
      ((hgc x hx).mono Ioo_subset_Icc_self)
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hi y hy).hasFDerivAt.fderiv.symm
  have H := hasFDerivWithinAt_closure_of_tendsto_fderiv (fun y hy => (hi y hy).differentiableAt.differentiableWithinAt)
    (convex_Ioo D.a D.b) isOpen_Ioo hc ht
  rw [hcl] at H
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr H

private theorem norm_timePhase (T : ℝ) (n : ℤ) (t : ℝ) : ‖timePhase T n t‖ = 1 := by
  rw [timePhase, modeExp, Complex.norm_exp, sub_zero, Complex.mul_re,
    timeFrequency_re, zero_mul, Complex.ofReal_im, mul_zero, sub_zero, Real.exp_zero]

private theorem norm_realMode (T : ℝ) (n : ℤ) (v : ℝ → ℂ) (x t : ℝ) :
    ‖realMode T n v x t‖ ≤ ‖v x‖ := by
  simpa only [realMode, Real.norm_eq_abs, norm_mul, norm_timePhase, mul_one] using
    Complex.abs_re_le_norm (v x * timePhase T n t)

private def spectrumT (T : ℝ) (V : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) := V n x * timeFrequency T n

private def sumMode (T : ℝ) (V : ℤ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ∑' n, realMode T n (V n) x t

private def AdmitsEnvelope (D : Domain1D) (V : ℤ → ℝ → ℂ) : Prop :=
  ∃ A : ℤ → ℝ, Summable A ∧ ∀ n x, x ∈ D.closed → ‖V n x‖ ≤ A n

private theorem sumMode_continuous {D : Domain1D} {T : ℝ} {V : ℤ → ℝ → ℂ}
    (hV : ∀ n, Continuous (V n)) (h : AdmitsEnvelope D V) :
    ContinuousOn (fun p : ℝ × ℝ => sumMode T V p.1 p.2) (D.closed ×ˢ univ) := by
  obtain ⟨A, hA, hAb⟩ := h
  exact continuousOn_tsum (fun n => (realMode_continuous T n (hV n)).continuousOn) hA
    (fun n p hp => (norm_realMode T n (V n) p.1 p.2).trans (hAb n p.1 hp.1))

private theorem sumMode_space {D : Domain1D} {T : ℝ} {V Q : ℤ → ℝ → ℂ}
    (hV : ∀ n x, HasDerivAt (V n) (Q n x) x) (hQ : ∀ n, Continuous (Q n))
    (h1 : AdmitsEnvelope D V) (h2 : AdmitsEnvelope D Q) {x : ℝ} (hx : x ∈ D.closed) (t : ℝ) :
    HasDerivWithinAt (fun y => sumMode T V y t) (sumMode T Q x t) D.closed x := by
  obtain ⟨A, hA, hAb⟩ := h1
  obtain ⟨B, hB, hBb⟩ := h2
  exact hasDerivWithinAt_closed_tsum D hA hB
    (fun n y hy => (norm_realMode T n (V n) y t).trans (hAb n y hy))
    (fun n y hy => (norm_realMode T n (Q n) y t).trans (hBb n y hy))
    (fun n y => realMode_space T n t (hV n y))
    (fun n => Complex.continuous_re.comp ((hQ n).mul_const _)) hx

private theorem sumMode_time {D : Domain1D} {T : ℝ} {V : ℤ → ℝ → ℂ}
    (h1 : AdmitsEnvelope D V) (h2 : AdmitsEnvelope D (spectrumT T V))
    {x : ℝ} (hx : x ∈ D.closed) (t : ℝ) :
    HasDerivAt (sumMode T V x) (sumMode T (spectrumT T V) x t) t := by
  obtain ⟨A, hA, hAb⟩ := h1
  obtain ⟨B, hB, hBb⟩ := h2
  exact hasDerivAt_tsum hB (fun n y => realMode_time T n (V n) x y)
    (fun n y => (norm_realMode T n (spectrumT T V n) x y).trans (hBb n x hx))
    (.of_norm_bounded hA (fun n => (norm_realMode T n (V n) x t).trans (hAb n x hx))) t

private def sumMode_classical {D : Domain1D} {T : ℝ} {V Q W : ℤ → ℝ → ℂ}
    (hV : ∀ n x, HasDerivAt (V n) (Q n x) x) (hQ : ∀ n x, HasDerivAt (Q n) (W n x) x)
    (hW : ∀ n, Continuous (W n))
    (h1 : AdmitsEnvelope D V) (h2 : AdmitsEnvelope D Q) (h3 : AdmitsEnvelope D W)
    (h4 : AdmitsEnvelope D (spectrumT T V)) : ParabolicC21PeriodicOn D T (sumMode T V) where
  periodic x _ t := by
    unfold sumMode
    congr 1
    funext n
    rw [realMode, realMode, timePhase_periodic T n t]
  continuous := sumMode_continuous (fun n => continuous_iff_continuousAt.2 (fun x => (hV n x).continuousAt)) h1
  ux := sumMode T Q
  uxx := sumMode T W
  ut := sumMode T (spectrumT T V)
  continuous_ux := sumMode_continuous (fun n => continuous_iff_continuousAt.2 (fun x => (hQ n x).continuousAt)) h2
  continuous_uxx := sumMode_continuous hW h3
  continuous_ut := sumMode_continuous (fun n =>
    (continuous_iff_continuousAt.2 (fun x => (hV n x).continuousAt)).mul_const _) h4
  space1 x hx t := sumMode_space hV
    (fun n => continuous_iff_continuousAt.2 (fun y => (hQ n y).continuousAt)) h1 h2 hx t
  space2 x hx t := sumMode_space hQ hW h2 h3 hx t
  time x hx t := sumMode_time h1 h4 hx t

private theorem sumMode_summable {D : Domain1D} {T : ℝ} {V : ℤ → ℝ → ℂ}
    (h : AdmitsEnvelope D V) {x : ℝ} (hx : x ∈ D.closed) (t : ℝ) :
    Summable (fun n => realMode T n (V n) x t) := by
  obtain ⟨A, hA, hAb⟩ := h
  exact .of_norm_bounded hA (fun n => (norm_realMode T n (V n) x t).trans (hAb n x hx))

private theorem robinSeries_satisfies {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    {f V Q W : ℤ → ℝ → ℂ} {gL gR : ℤ → ℂ} (hν : ν ≠ 0)
    (hW : ∀ n x, W n x = (((Λ : ℂ) + timeFrequency T n) * V n x - f n x) / ν)
    (hl : ∀ n, modeLeft L (V n D.a) (Q n D.a) = gL n)
    (hr : ∀ n, modeRight R (V n D.b) (Q n D.b) = gR n)
    (s1 : AdmitsEnvelope D V) (s2 : AdmitsEnvelope D Q) (s3 : AdmitsEnvelope D W)
    (s4 : AdmitsEnvelope D (spectrumT T V)) :
    (∀ x ∈ D.closed, ∀ t, sumMode T (spectrumT T V) x t - ν * sumMode T W x t +
      Λ * sumMode T V x t = sumMode T f x t) ∧
    (∀ t, L.alpha * sumMode T V D.a t - L.beta * sumMode T Q D.a t =
      ∑' n, (gL n * timePhase T n t).re) ∧
    ∀ t, R.alpha * sumMode T V D.b t + R.beta * sumMode T Q D.b t =
      ∑' n, (gR n * timePhase T n t).re := by
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have ha : D.a ∈ D.closed := ⟨le_rfl, D.hab.le⟩
  have hb : D.b ∈ D.closed := ⟨D.hab.le, le_rfl⟩
  refine ⟨fun x hx t => ?_, fun t => ?_, fun t => ?_⟩
  · unfold sumMode
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (sumMode_summable s4 hx t).tsum_sub ((sumMode_summable s3 hx t).mul_left ν),
      ← ((sumMode_summable s4 hx t).sub ((sumMode_summable s3 hx t).mul_left ν)).tsum_add
        ((sumMode_summable s1 hx t).mul_left Λ)]
    apply tsum_congr
    intro n
    have he : spectrumT T V n x * timePhase T n t - (ν : ℂ) * (W n x * timePhase T n t) +
        (Λ : ℂ) * (V n x * timePhase T n t) = f n x * timePhase T n t := by
      rw [hW]
      dsimp only [spectrumT]
      field_simp [hνc]
      ring
    simpa [realMode, Complex.add_re, Complex.sub_re, Complex.mul_re] using congrArg Complex.re he
  · unfold sumMode
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((sumMode_summable s1 ha t).mul_left L.alpha).tsum_sub ((sumMode_summable s2 ha t).mul_left L.beta)]
    apply tsum_congr
    intro n
    have H := congrArg Complex.re (congrArg (fun c : ℂ => c * timePhase T n t) (hl n))
    simpa [modeLeft, realMode, sub_mul, mul_assoc, Complex.sub_re, Complex.mul_re] using H
  · unfold sumMode
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((sumMode_summable s1 hb t).mul_left R.alpha).tsum_add ((sumMode_summable s2 hb t).mul_left R.beta)]
    apply tsum_congr
    intro n
    have H := congrArg Complex.re (congrArg (fun c : ℂ => c * timePhase T n t) (hr n))
    simpa [modeRight, realMode, add_mul, mul_assoc, Complex.add_re, Complex.mul_re] using H

private def spectralShift (Λ T : ℝ) (n : ℤ) := (Λ : ℂ) + timeFrequency T n

private def spectrumForcingNorm (D : Domain1D) (f : ℤ → ℝ → ℂ) (n : ℤ) := spaceL2 D (f n)

private def spectrumValueBound (D : Domain1D) (ν Λ T : ℝ) (f : ℤ → ℝ → ℂ) (n : ℤ) : ℝ :=
  let F := spectrumForcingNorm D f n
  let r := ‖spectralShift Λ T n‖
  let A := 2 * F / r
  let B := Real.sqrt (2 / (ν * r)) * F
  Real.sqrt (A ^ 2 / D.length + 2 * B * A)

private def spectrumGradientBound (D : Domain1D) (ν Λ T : ℝ) (f : ℤ → ℝ → ℂ) (n : ℤ) : ℝ :=
  let F := spectrumForcingNorm D f n
  let r := ‖spectralShift Λ T n‖
  let B := Real.sqrt (2 / (ν * r)) * F
  Real.sqrt (B ^ 2 / D.length + 2 * (3 * F / ν) * B)

private theorem norm_spectrumT_le_shift (Λ T : ℝ) (n : ℤ) : ‖timeFrequency T n‖ ≤ ‖spectralShift Λ T n‖ := by
  have hre : (timeFrequency T n).re = 0 := timeFrequency_re T n
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [spectralShift, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, hre, add_zero, zero_add, zero_mul]
  nlinarith only [sq_nonneg Λ]

private theorem spectralShift_re (Λ T : ℝ) (n : ℤ) : (spectralShift Λ T n).re = Λ := by
  simp [spectralShift, Complex.add_re, timeFrequency_re]

private theorem spectra_envelope {D : Domain1D} {T Λ : ℝ} {V : ℤ → ℝ → ℂ}
    {B : ℤ → ℝ} (h : Summable B) (hV : ∀ n x, x ∈ D.closed →
      (1 + ‖spectralShift Λ T n‖) ^ 2 * ‖V n x‖ ≤ B n) :
    AdmitsEnvelope D V ∧ AdmitsEnvelope D (spectrumT T V) ∧
      AdmitsEnvelope D (spectrumT T (spectrumT T V)) := by
  have h₁ n : 1 ≤ (1 + ‖spectralShift Λ T n‖) ^ 2 := by
    nlinarith only [norm_nonneg (spectralShift Λ T n), sq_nonneg ‖spectralShift Λ T n‖]
  have h₂ n : ‖timeFrequency T n‖ ≤ (1 + ‖spectralShift Λ T n‖) ^ 2 := by
    nlinarith only [norm_spectrumT_le_shift Λ T n, norm_nonneg (spectralShift Λ T n),
      sq_nonneg ‖spectralShift Λ T n‖]
  have h₃ n : ‖timeFrequency T n‖ ^ 2 ≤ (1 + ‖spectralShift Λ T n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_spectrumT_le_shift Λ T n).trans (le_add_of_nonneg_left zero_le_one)) 2
  refine ⟨⟨B, h, fun n x hx => ?_⟩, ⟨B, h, fun n x hx => ?_⟩, ⟨B, h, fun n x hx => ?_⟩⟩
  · simpa only [one_mul] using (mul_le_mul_of_nonneg_right (h₁ n) (norm_nonneg (V n x))).trans (hV n x hx)
  · simpa only [spectrumT, norm_mul, mul_comm ‖V n x‖] using
      (mul_le_mul_of_nonneg_right (h₂ n) (norm_nonneg (V n x))).trans (hV n x hx)
  · simpa only [spectrumT, norm_mul, pow_two, mul_assoc, mul_comm ‖V n x‖] using
      (mul_le_mul_of_nonneg_right (h₃ n) (norm_nonneg (V n x))).trans (hV n x hx)

private theorem spectra_gradient_envelope {D : Domain1D} {T Λ : ℝ} {V : ℤ → ℝ → ℂ}
    {B : ℤ → ℝ} (h : Summable B) (hV : ∀ n x, x ∈ D.closed →
      (1 + ‖spectralShift Λ T n‖) * ‖V n x‖ ≤ B n) :
    AdmitsEnvelope D V ∧ AdmitsEnvelope D (spectrumT T V) := by
  have h₁ n : 1 ≤ 1 + ‖spectralShift Λ T n‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h₂ n : ‖timeFrequency T n‖ ≤ 1 + ‖spectralShift Λ T n‖ :=
    (norm_spectrumT_le_shift Λ T n).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨⟨B, h, fun n x hx => ?_⟩, ⟨B, h, fun n x hx => ?_⟩⟩
  · simpa only [one_mul] using (mul_le_mul_of_nonneg_right (h₁ n) (norm_nonneg (V n x))).trans (hV n x hx)
  · simpa only [spectrumT, norm_mul, mul_comm ‖V n x‖] using
      (mul_le_mul_of_nonneg_right (h₂ n) (norm_nonneg (V n x))).trans (hV n x hx)

/-- Homogeneous positive Robin problem, given summability estimates on the *data* spectrum.
The two estimates are the weighted bounds derived from the spatial resolvent, not assumptions
on a candidate solution or its derivatives. -/
private theorem linear_periodic_robin_of_spectrum (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν Λ T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) {f : ℤ → ℝ → ℂ} (hf : ∀ n, Continuous (f n))
    (h₀ : AdmitsEnvelope D f)
    (h₁ : Summable (fun n => (1 + ‖spectralShift Λ T n‖) ^ 2 * spectrumValueBound D ν Λ T f n))
    (h₂ : Summable (fun n => (1 + ‖spectralShift Λ T n‖) * spectrumGradientBound D ν Λ T f n)) :
    ∃ (u : ℝ → ℝ → ℝ) (J : ParabolicC21PeriodicOn D T u) (utt uxt : ℝ → ℝ → ℝ),
      (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * u x t =
        ∑' n, (f n x * fourier n (t : AddCircle T)).re) ∧
      (∀ t, L.alpha * u D.a t - L.beta * J.ux D.a t = 0) ∧
      (∀ t, R.alpha * u D.b t + R.beta * J.ux D.b t = 0) ∧
      (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ut x) (utt x t) t) ∧
      (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ux x) (uxt x t) t) ∧
      ContinuousOn (fun p : ℝ × ℝ => utt p.1 p.2) (D.closed ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => uxt p.1 p.2) (D.closed ×ˢ univ) := by
  let z := spectralShift Λ T
  have hz n : 0 < (z n).re := by simpa only [z, spectralShift_re] using hΛ
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hsolve (n : ℤ) : ∃ v q : ℝ → ℂ,
      (∀ x, HasDerivAt v (q x) x) ∧ (∀ x, HasDerivAt q ((z n * v x - f n x) / ν) x) ∧
      modeLeft L (v D.a) (q D.a) = 0 ∧ modeRight R (v D.b) (q D.b) = 0 := by
    have hz' : 0 < ((z n) / (ν : ℂ)).re := by
      simpa only [Complex.div_ofReal_re] using div_pos (hz n) hν
    obtain ⟨v,q,hv,hq,hl,hr⟩ := robin_spatial_mode_exists D L R hL hR hz'
      ((hf n).neg.div_const (ν : ℂ)) 0 0
    exact ⟨v, q, hv, fun x => by
      convert hq x using 1
      simp only [Pi.neg_apply]
      ring, hl, hr⟩
  choose V Q hv hq hl hr using hsolve
  let W (n : ℤ) (x : ℝ) := (z n * V n x - f n x) / (ν : ℂ)
  have hV n : Continuous (V n) := continuous_iff_continuousAt.2 (fun x => (hv n x).continuousAt)
  have hQ n : Continuous (Q n) := continuous_iff_continuousAt.2 (fun x => (hq n x).continuousAt)
  have hW n : Continuous (W n) := ((hV n).const_mul _ |>.sub (hf n)).div_const _
  have hm n x (hx : x ∈ D.closed) : ‖V n x‖ ≤ spectrumValueBound D ν Λ T f n ∧
      ‖Q n x‖ ≤ spectrumGradientBound D ν Λ T f n := by
    obtain ⟨a,b⟩ := robin_spatial_mode_pointwise_bounds D L R hL hR hν (hz n) (hf n) (hv n) (hq n)
      (hl n) (hr n) hx
    exact ⟨Real.le_sqrt_of_sq_le a, Real.le_sqrt_of_sq_le b⟩
  obtain ⟨sV, sVt, sVtt⟩ := spectra_envelope h₁ (fun n x hx =>
    mul_le_mul_of_nonneg_left (hm n x hx).1 (sq_nonneg _))
  obtain ⟨sQ, sQt⟩ := spectra_gradient_envelope h₂ (fun n x hx =>
    mul_le_mul_of_nonneg_left (hm n x hx).2 (by positivity))
  obtain ⟨B, hB, hBb⟩ := h₀
  let C (n : ℤ) := (1 + ‖z n‖) ^ 2 * spectrumValueBound D ν Λ T f n
  have hC : Summable C := h₁
  have hWenv : AdmitsEnvelope D W := by
    refine ⟨fun n => (C n + B n) / ν, (hC.add hB).div_const ν, fun n x hx => ?_⟩
    dsimp only [W]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hν.le]
    apply div_le_div_of_nonneg_right _ hν.le
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    apply add_le_add _ (hBb n x hx)
    have h : ‖z n‖ ≤ (1 + ‖z n‖) ^ 2 := by nlinarith only [norm_nonneg (z n), sq_nonneg ‖z n‖]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hm n x hx).1 (sq_nonneg _))
  let J := sumMode_classical hv hq hW sV sQ hWenv sVt
  obtain ⟨eq, eqL, eqR⟩ := robinSeries_satisfies hν.ne' (fun _ _ => rfl) hl hr sV sQ hWenv sVt
  refine ⟨sumMode T V, J, sumMode T (spectrumT T (spectrumT T V)), sumMode T (spectrumT T Q),
    ?_, ?_, ?_, fun _ hx t => sumMode_time sVt sVtt hx t, fun _ hx t => sumMode_time sQ sQt hx t,
    sumMode_continuous (fun n => ((hV n).mul_const _).mul_const _) sVtt,
    sumMode_continuous (fun n => (hQ n).mul_const _) sQt⟩
  · simpa only [J, z, spectralShift, sumMode_classical, sumMode, realMode, timePhase_eq_fourier] using eq
  · simpa only [J, sumMode_classical, zero_mul, Complex.zero_re, tsum_zero] using eqL
  · simpa only [J, sumMode_classical, zero_mul, Complex.zero_re, tsum_zero] using eqR

private def temporalCoefficient (T : ℝ) (h : ℝ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in 0..T, h x t * timePhase T (-n) t

private theorem temporalCoefficient_continuous {T : ℝ} {h : ℝ → ℝ → ℂ}
    (hc : Continuous (uncurry h)) (n : ℤ) : Continuous (temporalCoefficient T h n) := by
  have hψ : Continuous (timePhase T (-n)) :=
    continuous_iff_continuousAt.2 (fun t => (modeExp_deriv (timeFrequency T (-n)) 0 t).continuousAt)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (hc.mul (hψ.comp continuous_snd)) 0 T).const_mul _

private theorem temporalCoefficient_eq {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ → ℂ) (n : ℤ) (x : ℝ) :
    temporalCoefficient T h n x = fourierCoeffOn hT (h x) n := by
  rw [fourierCoeffOn_eq_integral]
  simp only [temporalCoefficient, timePhase_eq_fourier, sub_zero, Complex.real_smul, one_div, Complex.ofReal_inv]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [smul_eq_mul, fourier_coe_apply, sub_zero, mul_comm (h x t)]

private theorem temporalCoefficient_dt {T : ℝ} {h k : ℝ → ℝ → ℂ}
    (hc : Continuous (uncurry h)) (kc : Continuous (uncurry k))
    {x : ℝ} (hp : Periodic (h x) T) (hd : ∀ t, HasDerivAt (h x) (k x t) t) (n : ℤ) :
    temporalCoefficient T k n x = timeFrequency T n * temporalCoefficient T h n x := by
  have hψ : Continuous (timePhase T (-n)) :=
    continuous_iff_continuousAt.2 (fun t => (modeExp_deriv (timeFrequency T (-n)) 0 t).continuousAt)
  have he : timeFrequency T (-n) = -timeFrequency T n := by simp [timeFrequency, neg_div]
  have hcont {F : ℝ → ℝ → ℂ} (hF : Continuous (uncurry F)) : Continuous (fun t => F x t * timePhase T (-n) t) :=
    (hF.comp (continuous_const.prodMk continuous_id)).mul hψ
  have hD (t : ℝ) : HasDerivAt (fun y => h x y * timePhase T (-n) y)
      (timeFrequency T (-n) * (h x t * timePhase T (-n) t) + k x t * timePhase T (-n) t) t := by
    convert (hd t).mul (modeExp_deriv (timeFrequency T (-n)) 0 t) using 1
    · rfl
    · change timeFrequency T (-n) * (h x t * timePhase T (-n) t) + k x t * timePhase T (-n) t =
        k x t * timePhase T (-n) t + h x t * (timeFrequency T (-n) * timePhase T (-n) t)
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    (((hcont hc).const_mul (timeFrequency T (-n))).add (hcont kc) |>.intervalIntegrable 0 T)
  have hI : (∫ t in 0..T, timeFrequency T (-n) * (h x t * timePhase T (-n) t) +
        k x t * timePhase T (-n) t) = 0 := by
    have hl := hp 0
    have hr := timePhase_periodic T (-n) 0
    rw [zero_add] at hl hr
    simpa only [hl, hr, sub_self] using hi
  rw [intervalIntegral.integral_add (((hcont hc).const_mul _).intervalIntegrable _ _)
    ((hcont kc).intervalIntegrable _ _), intervalIntegral.integral_const_mul, he] at hI
  have H := congrArg (fun z : ℂ => (T : ℂ)⁻¹ * z) hI
  unfold temporalCoefficient
  linear_combination H

private theorem temporalCoefficient_bessel {T : ℝ} (hT : 0 < T) (D : Domain1D)
    {h : ℝ → ℝ → ℂ} (hc : Continuous (uncurry h)) :
    Summable (fun n => spaceL2 D (temporalCoefficient T h n) ^ 2) := by
  have hcont x : Continuous (h x) := hc.comp (continuous_const.prodMk continuous_id)
  have hTon := fun x => hasSum_sq_fourierCoeffOn hT (spaceL2_memLp (hcont x))
  have hfcont (n : ℤ) : Continuous (fun x => ‖temporalCoefficient T h n x‖ ^ 2) :=
    (temporalCoefficient_continuous hc n).norm.pow 2
  refine summable_of_sum_le (fun n => sq_nonneg _) (c :=
    ∫ x in D.a..D.b, T⁻¹ * ∫ t in 0..T, ‖h x t‖ ^ 2) (fun s => ?_)
  simp_rw [spaceL2_sq]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_mono_on D.hab.le
    · exact (continuous_finsetSum _ (fun n _ => hfcont n)).intervalIntegrable _ _
    · have hcont' : Continuous (fun x => ∫ t in 0..T, ‖h x t‖ ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc.norm.pow 2) 0 T
      exact (hcont'.const_mul _).intervalIntegrable _ _
    · intro x _
      have H := (hTon x).summable.sum_le_tsum s (fun n _ => sq_nonneg _)
      simpa only [temporalCoefficient_eq hT, (hTon x).tsum_eq, sub_zero, smul_eq_mul] using H
  · intro n _
    exact (hfcont n).intervalIntegrable _ _

private def temporalRate (T : ℝ) : ℝ := 2 * Real.pi / T

private theorem temporalRate_pos {T : ℝ} (hT : 0 < T) : 0 < temporalRate T :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) hT

private theorem norm_timeFrequency {T : ℝ} (hT : 0 < T) (n : ℤ) :
    ‖timeFrequency T n‖ = temporalRate T * |(n : ℝ)| := by
  have he : (2 * Real.pi * n / T : ℝ) = temporalRate T * (n : ℝ) := by
    simp only [temporalRate, div_eq_mul_inv]
    ring
  simp [timeFrequency, he, Complex.norm_real, abs_of_pos (temporalRate_pos hT)]

private theorem temporalPower_summable {T p : ℝ} (hT : 0 < T) (hp : 1 < p) :
    Summable (fun n : ℤ => ‖timeFrequency T n‖ ^ (-p)) := by
  have H := (Real.summable_abs_int_rpow hp).mul_left (temporalRate T ^ (-p))
  simpa only [one_div, ← Real.rpow_neg (abs_nonneg _), norm_timeFrequency hT,
    Real.mul_rpow (temporalRate_pos hT).le (abs_nonneg _)] using H

private theorem eventually_timeFrequency_ge_one {T : ℝ} (hT : 0 < T) :
    ∀ᶠ n : ℤ in cofinite, 1 ≤ ‖timeFrequency T n‖ := by
  obtain ⟨N, hN⟩ := exists_int_gt (1 / temporalRate T)
  filter_upwards [(Finset.Icc (-N) N).eventually_cofinite_notMem] with n hn
  have ha : (N : ℝ) < |(n : ℝ)| := by
    by_contra! h
    have hl := (abs_le.mp h).1
    have hr := (abs_le.mp h).2
    exact hn (Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩)
  have he := (div_lt_iff₀ (temporalRate_pos hT)).mp (hN.trans ha)
  rw [norm_timeFrequency hT]
  linarith only [he]

private theorem temporalCoefficient_norm_le {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ → ℂ}
    {x M : ℝ} (hcont : Continuous (h x)) (hM : ∀ t ∈ Icc 0 T, ‖h x t‖ ≤ M) (n : ℤ) :
    ‖temporalCoefficient T h n x‖ ≤ M := by
  have hψ : Continuous (timePhase T (-n)) :=
    continuous_iff_continuousAt.2 (fun t => (modeExp_deriv (timeFrequency T (-n)) 0 t).continuousAt)
  have hI := intervalIntegral.norm_integral_le_integral_norm (f := fun t => h x t * timePhase T (-n) t)
    (μ := volume) hT.le
  simp only [norm_mul, norm_timePhase, mul_one] at hI
  have hB := intervalIntegral.integral_mono_on (μ := volume) hT.le
    (hcont.norm.intervalIntegrable 0 T) (continuous_const.intervalIntegrable 0 T) hM
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hB
  rw [temporalCoefficient, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le]
  calc
    _ ≤ T⁻¹ * (T * M) := mul_le_mul_of_nonneg_left (hI.trans hB) (inv_nonneg.mpr hT.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

private theorem spectrumBounds_le (D : Domain1D) {ν Λ T : ℝ} (hν : 0 < ν)
    (f : ℤ → ℝ → ℂ) (n : ℤ) (hw : 1 ≤ ‖timeFrequency T n‖) :
    let w := ‖timeFrequency T n‖
    let F := spectrumForcingNorm D f n
    let c := Real.sqrt (2 / ν)
    spectrumValueBound D ν Λ T f n ≤ Real.sqrt (4 / D.length + 4 * c) * F * w ^ (-(3/4 : ℝ)) ∧
    spectrumGradientBound D ν Λ T f n ≤ Real.sqrt (c ^ 2 / D.length + 6 * c / ν) * F * w ^ (-(1/4 : ℝ)) := by
  let w := ‖timeFrequency T n‖
  let r := ‖spectralShift Λ T n‖
  let F := spectrumForcingNorm D f n
  let c := Real.sqrt (2 / ν)
  let A := 2 * F / r
  let B := Real.sqrt (2 / (ν * r)) * F
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hrw : w ≤ r := norm_spectrumT_le_shift Λ T n
  have hr : 0 < r := hw0.trans_le hrw
  have hF : 0 ≤ F := spaceL2_nonneg D (f n)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hlen := D.length_pos
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hA : A ≤ 2 * F * w ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg hw0.le, Real.rpow_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hF) hw0 hrw
  have hB : B ≤ c * F * w ^ (-(1/2 : ℝ)) := by
    have hC : 2 / (ν * r) = (2 / ν) * r⁻¹ := by ring
    have hw' : Real.sqrt r⁻¹ ≤ w ^ (-(1/2 : ℝ)) := by
      rw [Real.rpow_neg hw0.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
      exact inv_anti₀ (Real.sqrt_pos.2 hw0) (Real.sqrt_le_sqrt hrw)
    dsimp only [B]
    rw [hC, Real.sqrt_mul (by positivity : 0 ≤ 2 / ν)]
    calc
      _ = c * F * √r⁻¹ := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw' (mul_nonneg hc hF)
  have pow_square (e : ℝ) : (w ^ e) ^ 2 = w ^ (e * 2) := by
    rw [Real.rpow_mul hw0.le, Real.rpow_two]
  change Real.sqrt (A ^ 2 / D.length + 2 * B * A) ≤
      Real.sqrt (4 / D.length + 4 * c) * F * w ^ (-(3/4 : ℝ)) ∧
    Real.sqrt (B ^ 2 / D.length + 2 * (3 * F / ν) * B) ≤
      Real.sqrt (c ^ 2 / D.length + 6 * c / ν) * F * w ^ (-(1/4 : ℝ))
  constructor <;> apply Real.sqrt_le_iff.mpr <;> constructor
  · positivity
  · have hA' : A ≤ 2 * F * w ^ (-(3/4 : ℝ)) := hA.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (by norm_num)) (by positivity))
    have hAB : 2 * B * A ≤ 4 * c * F ^ 2 * w ^ (-(3/2 : ℝ)) := by
      have H := mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2)) hA hA0
        (by positivity)
      refine H.trans_eq ?_
      have H' := Real.rpow_add hw0 (-(1/2 : ℝ)) (-(1 : ℝ))
      norm_num at H'
      rw [H']
      ring
    have hAA := div_le_div_of_nonneg_right (pow_le_pow_left₀ hA0 hA' 2) D.length_pos.le
    refine (add_le_add hAA hAB).trans_eq ?_
    simp only [mul_pow, pow_square, Real.sq_sqrt (show 0 ≤ 4 / D.length + 4 * c by positivity)]
    norm_num
    ring
  · positivity
  · have hB' : B ≤ c * F * w ^ (-(1/4 : ℝ)) := hB.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (by norm_num)) (by positivity))
    have hBB := div_le_div_of_nonneg_right (pow_le_pow_left₀ hB0 hB' 2) D.length_pos.le
    have hPB := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * (3 * F / ν) by positivity)
    refine (add_le_add hBB hPB).trans_eq ?_
    simp only [mul_pow, pow_square, Real.sq_sqrt (show 0 ≤ c ^ 2 / D.length + 6 * c / ν by positivity)]
    norm_num
    ring

private theorem temporalCoefficient_dtt {T : ℝ} {h ht htt : ℝ → ℝ → ℂ}
    (hc : Continuous (uncurry h)) (htc : Continuous (uncurry ht)) (httc : Continuous (uncurry htt))
    (hp : ∀ x, Periodic (h x) T) (d1 : ∀ x t, HasDerivAt (h x) (ht x t) t)
    (d2 : ∀ x t, HasDerivAt (ht x) (htt x t) t) (n : ℤ) (x : ℝ) :
    temporalCoefficient T htt n x = timeFrequency T n ^ 2 * temporalCoefficient T h n x := by
  have hpt : Periodic (ht x) T := by
    intro t
    have H := (d1 x (t + T)).scomp t ((hasDerivAt_id t).add_const T)
    have he : h x ∘ (fun p => id p + T) = h x := funext (hp x)
    rw [he, one_smul] at H
    exact H.unique (d1 x t)
  rw [temporalCoefficient_dt htc httc hpt (d2 x), temporalCoefficient_dt hc htc (hp x) (d1 x)]
  ring

private theorem temporalPower_multiply_summable {T p : ℝ} (hT : 0 < T) (hp : 1 < 2 * p)
    {a : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n) (h : Summable (fun n => a n ^ 2)) :
    Summable (fun n : ℤ => a n * ‖timeFrequency T n‖ ^ (-p)) := by
  apply Real.summable_mul_of_Lp_Lq_of_nonneg Real.HolderConjugate.two_two ha
    (fun n => Real.rpow_nonneg (norm_nonneg _) _)
  · simpa only [Real.rpow_two] using h
  · have H := temporalPower_summable hT hp
    convert H using 1
    funext n
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring

private theorem spectralShift_weight_eventual (Λ T : ℝ) (hΛ : 0 ≤ Λ) {n : ℤ}
    (hw : 1 ≤ ‖timeFrequency T n‖) : 1 + ‖spectralShift Λ T n‖ ≤ (Λ + 2) * ‖timeFrequency T n‖ := by
  have hN := norm_add_le (Λ : ℂ) (timeFrequency T n)
  rw [Complex.norm_real, Real.norm_of_nonneg hΛ] at hN
  change 1 + ‖(Λ : ℂ) + timeFrequency T n‖ ≤ _
  have H : 1 + (Λ + ‖timeFrequency T n‖) ≤ (Λ + 2) * ‖timeFrequency T n‖ := by
    nlinarith only [hw, mul_nonneg hΛ (sub_nonneg.mpr hw)]
  linarith only [hN, H]

private theorem temporalCoefficient_envelopes (D : Domain1D) {ν Λ T : ℝ} (hν : 0 < ν)
    (hΛ : 0 < Λ) (hT : 0 < T) {h ht htt : ℝ → ℝ → ℂ}
    (hc : Continuous (uncurry h)) (htc : Continuous (uncurry ht)) (httc : Continuous (uncurry htt))
    (hp : ∀ x, Periodic (h x) T) (d1 : ∀ x t, HasDerivAt (h x) (ht x t) t)
    (d2 : ∀ x t, HasDerivAt (ht x) (htt x t) t) :
    let f := temporalCoefficient T h
    AdmitsEnvelope D f ∧
      Summable (fun n => (1 + ‖spectralShift Λ T n‖) ^ 2 * spectrumValueBound D ν Λ T f n) ∧
      Summable (fun n => (1 + ‖spectralShift Λ T n‖) * spectrumGradientBound D ν Λ T f n) := by
  let f := temporalCoefficient T h
  let f2 := temporalCoefficient T htt
  let W n := ‖timeFrequency T n‖
  let A n := spectrumForcingNorm D f2 n
  let c := Real.sqrt (2 / ν)
  have he n x : f2 n x = timeFrequency T n ^ 2 * f n x :=
    temporalCoefficient_dtt hc htc httc hp d1 d2 n x
  have ha n : A n = W n ^ 2 * spectrumForcingNorm D f n := by
    dsimp only [A, spectrumForcingNorm, W]
    rw [show f2 n = fun x => (timeFrequency T n ^ 2) * f n x from funext (he n)]
    rw [spaceL2_const_mul, norm_pow]
  have hA := temporalCoefficient_bessel hT D httc
  have hsV : Summable (fun n => A n * W n ^ (-(3/4 : ℝ))) :=
    temporalPower_multiply_summable hT (by norm_num) (fun n => spaceL2_nonneg D (f2 n)) hA
  have hsQ : Summable (fun n => A n * W n ^ (-(5/4 : ℝ))) :=
    temporalPower_multiply_summable hT (by norm_num) (fun n => spaceL2_nonneg D (f2 n)) hA
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := D.closed ×ˢ Icc 0 T) httc.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := D.closed ×ˢ Icc 0 T) hc.continuousOn
  have hv n x (hx : x ∈ D.closed) : W n ^ 2 * ‖f n x‖ ≤ M := by
    have H := temporalCoefficient_norm_le hT (httc.comp (continuous_const.prodMk continuous_id))
      (fun t ht => hM (x,t) ⟨hx, ht⟩) n
    rwa [show temporalCoefficient T htt n x = f2 n x from rfl, he n x, norm_mul, norm_pow] at H
  have hw n : 0 ≤ W n := norm_nonneg _
  change AdmitsEnvelope D f ∧ _
  refine ⟨?_, ?_, ?_⟩
  · let B (n : ℤ) := if 1 ≤ W n then M / W n ^ 2 else N
    refine ⟨B, ?_, ?_⟩
    · have hM0 : 0 ≤ M := (norm_nonneg (htt D.a 0)).trans (hM (D.a, 0) ⟨⟨le_rfl,D.hab.le⟩,⟨le_rfl,hT.le⟩⟩)
      apply ((temporalPower_summable hT (p := 2) (by norm_num)).mul_left M).of_norm_bounded_eventually
      filter_upwards [eventually_timeFrequency_ge_one hT] with n hn
      have hh : W n ≠ 0 := (zero_lt_one.trans_le hn).ne'
      change ‖B n‖ ≤ M * W n ^ (-(2 : ℝ))
      dsimp only [B]
      rw [ite_eq_left hn, Real.norm_of_nonneg (by positivity), Real.rpow_neg (hw n), Real.rpow_two, div_eq_mul_inv]
    · intro n x hx
      by_cases hn : 1 ≤ W n
      · dsimp only [B]
        rw [ite_eq_left hn]
        apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hn) 2)).mpr
        simpa only [mul_comm ‖f n x‖] using hv n x hx
      · dsimp only [B]
        rw [ite_eq_right hn]
        exact temporalCoefficient_norm_le hT (hc.comp (continuous_const.prodMk continuous_id))
          (fun t ht => hN (x,t) ⟨hx, ht⟩) n
  · let K := (Λ + 2) ^ 2 * Real.sqrt (4 / D.length + 4 * c)
    apply (hsV.mul_left K).of_norm_bounded_eventually
    filter_upwards [eventually_timeFrequency_ge_one hT] with n hn
    have H := (spectrumBounds_le D (Λ := Λ) hν f n hn).1
    have hP := spectralShift_weight_eventual Λ T hΛ.le hn
    have hv0 : 0 ≤ spectrumValueBound D ν Λ T f n := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hv0)]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hP 2) H hv0 (sq_nonneg _)).trans_eq ?_
    change ((Λ + 2) * W n) ^ 2 * (√(4 / D.length + 4 * c) * spectrumForcingNorm D f n * W n ^ (-(3/4 : ℝ))) = _
    rw [ha n]
    unfold K
    ring
  · let K := (Λ + 2) * Real.sqrt (c ^ 2 / D.length + 6 * c / ν)
    apply (hsQ.mul_left K).of_norm_bounded_eventually
    filter_upwards [eventually_timeFrequency_ge_one hT] with n hn
    have H := (spectrumBounds_le D (Λ := Λ) hν f n hn).2
    have hP := spectralShift_weight_eventual Λ T hΛ.le hn
    have hv0 : 0 ≤ spectrumGradientBound D ν Λ T f n := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hv0)]
    refine (mul_le_mul hP H hv0 (by positivity)).trans_eq ?_
    change (Λ + 2) * W n * (√(c ^ 2 / D.length + 6 * c / ν) * spectrumForcingNorm D f n * W n ^ (-(1/4 : ℝ))) = _
    have hPow := Real.rpow_add (zero_lt_one.trans_le hn) (2 : ℝ) (-(5/4 : ℝ))
    have hPow' := Real.rpow_add (zero_lt_one.trans_le hn) (1 : ℝ) (-(1/4 : ℝ))
    norm_num [Real.rpow_two] at hPow hPow'
    rw [ha n]
    unfold K
    calc
      _ = ((Λ + 2) * √(c ^ 2 / D.length + 6 * c / ν) * spectrumForcingNorm D f n) *
          (W n * W n ^ (-(1/4 : ℝ))) := by ring
      _ = _ := by rw [← hPow', hPow]; ring

private theorem temporalCoefficient_reconstruct {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ → ℂ}
    {x : ℝ} (hcont : Continuous (h x)) (hper : Periodic (h x) T)
    (hs : Summable (fun n => temporalCoefficient T h n x)) (t : ℝ) :
    ∑' n, temporalCoefficient T h n x * fourier n (t : AddCircle T) = h x t := by
  let _ : Fact (0 < T) := ⟨hT⟩
  have heq : h x 0 = h x T := by simpa only [zero_add] using (hper 0).symm
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIoc T 0 (h x),
    AddCircle.liftIoc_zero_continuous heq hcont.continuousOn⟩
  have he (n : ℤ) : fourierCoeff F n = temporalCoefficient T h n x := by
    change fourierCoeff (AddCircle.liftIoc T 0 (h x)) n = _
    have H := fourierCoeff_liftIoc_eq (a := 0) (T := T) (h x) n
    simpa only [zero_add, temporalCoefficient_eq hT] using H
  have hS : Summable (fourierCoeff F) := by rw [funext he]; exact hs
  have H := (has_pointwise_sum_fourier_series_of_summable hS (t : AddCircle T)).tsum_eq
  have hF : F (t : AddCircle T) = h x t := by
    let v := AddCircle.equivIoc T 0 (t : AddCircle T)
    have hv : ((v : ℝ) : AddCircle T) = (t : AddCircle T) := AddCircle.coe_equivIoc
    change F (t : AddCircle T) = hper.lift (t : AddCircle T)
    rw [← hv, Periodic.lift_coe]
    exact AddCircle.liftIoc_zero_coe_apply (by simpa only [zero_add] using v.property)
  simpa only [he, hF, smul_eq_mul] using H

/-- The constant-coefficient linear periodic Robin equation with zero boundary data. Only
continuity in space and two continuous derivatives in time of the source are used. -/
theorem linear_periodic_robin_homogeneous (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν Λ T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T) {h ht htt : ℝ → ℝ → ℝ}
    (hc : Continuous (uncurry h)) (htc : Continuous (uncurry ht)) (httc : Continuous (uncurry htt))
    (hp : ∀ x, Periodic (h x) T) (d1 : ∀ x t, HasDerivAt (h x) (ht x t) t)
    (d2 : ∀ x t, HasDerivAt (ht x) (htt x t) t) :
    ∃ (u : ℝ → ℝ → ℝ) (J : ParabolicC21PeriodicOn D T u) (utt uxt : ℝ → ℝ → ℝ),
      (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * u x t = h x t) ∧
      (∀ t, L.alpha * u D.a t - L.beta * J.ux D.a t = 0) ∧
      (∀ t, R.alpha * u D.b t + R.beta * J.ux D.b t = 0) ∧
      (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ut x) (utt x t) t) ∧
      (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ux x) (uxt x t) t) ∧
      ContinuousOn (fun p : ℝ × ℝ => utt p.1 p.2) (D.closed ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => uxt p.1 p.2) (D.closed ×ˢ univ) := by
  let H (x t : ℝ) : ℂ := h x t
  let Ht (x t : ℝ) : ℂ := ht x t
  let Htt (x t : ℝ) : ℂ := htt x t
  have hc' : Continuous (uncurry H) := Complex.continuous_ofReal.comp hc
  have htc' : Continuous (uncurry Ht) := Complex.continuous_ofReal.comp htc
  have httc' : Continuous (uncurry Htt) := Complex.continuous_ofReal.comp httc
  have hp' x : Periodic (H x) T := (hp x).comp (fun r : ℝ => (r : ℂ))
  obtain ⟨h₀, h₁, h₂⟩ := temporalCoefficient_envelopes D hν hΛ hT hc' htc' httc' hp'
    (fun x t => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (d1 x t))
    (fun x t => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (d2 x t))
  obtain ⟨u, J, utt, uxt, eq, props⟩ := linear_periodic_robin_of_spectrum D L R hL hR hν hΛ
    (temporalCoefficient_continuous hc') h₀ h₁ h₂
  refine ⟨u, J, utt, uxt, fun x hx t => (eq x hx t).trans ?_, props⟩
  obtain ⟨A, hA, hAb⟩ := h₀
  have hs : Summable (fun n => temporalCoefficient T H n x) := .of_norm_bounded hA (fun n => hAb n x hx)
  have hsum : Summable (fun n => temporalCoefficient T H n x * fourier n (t : AddCircle T)) := by
    apply Summable.of_norm_bounded hA
    intro n
    simpa only [← timePhase_eq_fourier, norm_mul, norm_timePhase, mul_one] using hAb n x hx
  have H' := Complex.reCLM.map_tsum hsum
  rw [temporalCoefficient_reconstruct hT (hc'.comp (continuous_const.prodMk continuous_id)) (hp' x) hs] at H'
  exact H'.symm

private def robinTraceFactor (B : BoundaryOp1D) (D : Domain1D) : ℝ :=
  B.alpha * D.length ^ 2 + 2 * B.beta * D.length

private theorem robinTraceFactor_pos {B : BoundaryOp1D} (hb : B.IsStrictRobinOrDirichlet) (D : Domain1D) :
    0 < robinTraceFactor B D :=
  add_pos_of_pos_of_nonneg (mul_pos hb.1 (sq_pos_of_pos D.length_pos))
    (mul_nonneg (mul_nonneg (by norm_num) hb.2) D.length_pos.le)

private theorem iteratedDeriv_robin_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {i : ℕ}
    (hi : i < 3) (t : ℝ) : HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_nat_iff_iteratedDeriv.mp hf).2 i hi t).hasDerivAt

private def traceLift (a b : ℝ → ℝ) (L R : BoundaryOp1D) (i : ℕ) (x t : ℝ) : ℝ :=
  a x * iteratedDeriv i L.g t + b x * iteratedDeriv i R.g t

private theorem traceLift_continuous {a b : ℝ → ℝ} {L R : BoundaryOp1D}
    (ha : Continuous a) (hb : Continuous b) (hL : ContDiff ℝ 3 L.g) (hR : ContDiff ℝ 3 R.g)
    {i : ℕ} (hi : i ≤ 3) : Continuous (uncurry (traceLift a b L R i)) :=
  ((ha.comp continuous_fst).mul ((hL.continuous_iteratedDeriv i (by exact_mod_cast hi)).comp continuous_snd)).add
    ((hb.comp continuous_fst).mul ((hR.continuous_iteratedDeriv i (by exact_mod_cast hi)).comp continuous_snd))

private theorem traceLift_time {a b : ℝ → ℝ} {L R : BoundaryOp1D}
    (hL : ContDiff ℝ 3 L.g) (hR : ContDiff ℝ 3 R.g) {i : ℕ} (hi : i < 3) (x t : ℝ) :
    HasDerivAt (traceLift a b L R i x) (traceLift a b L R (i+1) x t) t :=
  ((iteratedDeriv_robin_hasDerivAt hL hi t).const_mul _).add
    ((iteratedDeriv_robin_hasDerivAt hR hi t).const_mul _)

private theorem traceLift_space {a b : ℝ → ℝ} {a' b' : ℝ} {L R : BoundaryOp1D} {x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun y => traceLift a b L R i y t)
      (a' * iteratedDeriv i L.g t + b' * iteratedDeriv i R.g t) x :=
  (ha.mul_const _).add (hb.mul_const _)

private theorem traceLift_periodic {a b : ℝ → ℝ} {L R : BoundaryOp1D} {T : ℝ}
    (hL : Periodic L.g T) (hR : Periodic R.g T) (i : ℕ) (x : ℝ) :
    Periodic (traceLift a b L R i x) T := by
  intro t
  unfold traceLift
  have hj {f : ℝ → ℝ} (hf : Periodic f T) : Periodic (iteratedDeriv i f) T := by
    intro s
    have H := congrFun (iteratedDeriv_comp_add_const (f := f) (n := i) (s := T)) s
    rw [show (fun y => f (y + T)) = f from funext hf] at H
    exact H.symm
  rw [hj hL t, hj hR t]

/-- The linear periodic problem on the closed interval, with independent inhomogeneous Robin
traces. The boundary lift uses two quadratic polynomials with zero value and derivative at the
opposite endpoint. No differentiability in space of the forcing is needed. -/
theorem linear_periodic_robin (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν Λ T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T) {h ht htt : ℝ → ℝ → ℝ}
    (hc : Continuous (uncurry h)) (htc : Continuous (uncurry ht)) (httc : Continuous (uncurry htt))
    (hp : ∀ x, Periodic (h x) T) (d1 : ∀ x t, HasDerivAt (h x) (ht x t) t)
    (d2 : ∀ x t, HasDerivAt (ht x) (htt x t) t)
    (gL : ContDiff ℝ 3 L.g) (gR : ContDiff ℝ 3 R.g)
    (pL : Periodic L.g T) (pR : Periodic R.g T) :
    ∃ (u : ℝ → ℝ → ℝ) (J : ParabolicC21PeriodicOn D T u) (utt uxt : ℝ → ℝ → ℝ),
      (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * u x t = h x t) ∧
      (∀ t, L.evalLeft (u D.a t) (J.ux D.a t) t = 0) ∧
      (∀ t, R.evalRight (u D.b t) (J.ux D.b t) t = 0) ∧
      (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ut x) (utt x t) t) ∧
      (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ux x) (uxt x t) t) ∧
      ContinuousOn (fun p : ℝ × ℝ => utt p.1 p.2) (D.closed ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => uxt p.1 p.2) (D.closed ×ˢ univ) := by
  let cL := robinTraceFactor L D
  let cR := robinTraceFactor R D
  let a (x : ℝ) := (D.b - x) ^ 2 / cL
  let b (x : ℝ) := (x - D.a) ^ 2 / cR
  let a1 (x : ℝ) := -2 * (D.b - x) / cL
  let b1 (x : ℝ) := 2 * (x - D.a) / cR
  let a2 (_ : ℝ) := 2 / cL
  let b2 (_ : ℝ) := 2 / cR
  have ha1 (x : ℝ) : HasDerivAt a (a1 x) x := by
    have H := (((hasDerivAt_id x).const_sub D.b).fun_pow 2).div_const cL
    convert H using 1
    · rfl
    · dsimp [a1]
      ring
  have hb1 (x : ℝ) : HasDerivAt b (b1 x) x := by
    have H := (((hasDerivAt_id x).sub_const D.a).fun_pow 2).div_const cR
    convert H using 1
    · rfl
    · dsimp [b1]
      ring
  have ha2 (x : ℝ) : HasDerivAt a1 (a2 x) x := by
    simpa [a1, a2] using (((hasDerivAt_id x).const_sub D.b).const_mul (-2)).div_const cL
  have hb2 (x : ℝ) : HasDerivAt b1 (b2 x) x := by
    simpa [b2] using (((hasDerivAt_id x).sub_const D.a).const_mul 2).div_const cR
  let V := traceLift a b L R
  let X := traceLift a1 b1 L R
  let XX := traceLift a2 b2 L R
  have hVc i (hi : i ≤ 3) : Continuous (uncurry (V i)) := traceLift_continuous
    (continuous_iff_continuousAt.2 (fun x => (ha1 x).continuousAt))
    (continuous_iff_continuousAt.2 (fun x => (hb1 x).continuousAt)) gL gR hi
  have hXc i (hi : i ≤ 3) : Continuous (uncurry (X i)) := traceLift_continuous
    (continuous_iff_continuousAt.2 (fun x => (ha2 x).continuousAt))
    (continuous_iff_continuousAt.2 (fun x => (hb2 x).continuousAt)) gL gR hi
  have hXXc i (hi : i ≤ 3) : Continuous (uncurry (XX i)) :=
    traceLift_continuous continuous_const continuous_const gL gR hi
  let F (i : ℕ) (f : ℝ → ℝ → ℝ) (x t : ℝ) := f x t - V (i+1) x t + ν * XX i x t - Λ * V i x t
  have hFc i (hi : i < 3) {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) : Continuous (uncurry (F i f)) :=
    ((hf.sub (hVc (i+1) (by omega))).add ((hXXc i (by omega)).const_mul ν)).sub
      ((hVc i (by omega)).const_mul Λ)
  have hFd i (hi : i < 2) {f f' : ℝ → ℝ → ℝ} {x t : ℝ} (hf : HasDerivAt (f x) (f' x t) t) :
      HasDerivAt (F i f x) (F (i+1) f' x t) t :=
    ((hf.sub (traceLift_time gL gR (i := i+1) (by omega) x t)).add
      ((traceLift_time gL gR (i := i) (by omega) x t).const_mul ν)).sub
      ((traceLift_time gL gR (i := i) (by omega) x t).const_mul Λ)
  have hFp x : Periodic (F 0 h x) T := by
    intro t
    dsimp only [F, V, XX]
    rw [hp x t, traceLift_periodic (a:=a) (b:=b) pL pR (0+1) x t,
      traceLift_periodic (a:=a2) (b:=b2) pL pR 0 x t, traceLift_periodic (a:=a) (b:=b) pL pR 0 x t]
  obtain ⟨v,J,vtt,vxt,e,eL,eR,dt,dx,ct,cx⟩ :=
    linear_periodic_robin_homogeneous D L R hL hR hν hΛ hT (hFc 0 (by decide) hc)
      (hFc 1 (by decide) htc) (hFc 2 (by decide) httc) hFp
      (fun x t => hFd 0 (by decide) (d1 x t)) (fun x t => hFd 1 (by decide) (d2 x t))
  let U (x t : ℝ) := v x t + V 0 x t
  let K : ParabolicC21PeriodicOn D T U := {
    periodic x hx t := congrArg₂ (· + ·) (J.periodic x hx t) (traceLift_periodic pL pR 0 x t)
    continuous := J.continuous.add (hVc 0 (by decide)).continuousOn
    ux x t := J.ux x t + X 0 x t
    uxx x t := J.uxx x t + XX 0 x t
    ut x t := J.ut x t + V 1 x t
    continuous_ux := J.continuous_ux.add (hXc 0 (by decide)).continuousOn
    continuous_uxx := J.continuous_uxx.add (hXXc 0 (by decide)).continuousOn
    continuous_ut := J.continuous_ut.add (hVc 1 (by decide)).continuousOn
    space1 x hx t := (J.space1 x hx t).add (traceLift_space (ha1 x) (hb1 x) 0 t).hasDerivWithinAt
    space2 x hx t := (J.space2 x hx t).add (traceLift_space (ha2 x) (hb2 x) 0 t).hasDerivWithinAt
    time x hx t := (J.time x hx t).add (traceLift_time gL gR (by decide : 0 < 3) x t) }
  refine ⟨U, K, fun x t => vtt x t + V 2 x t, fun x t => vxt x t + X 1 x t, ?_, ?_, ?_,
    fun x hx t => (dt x hx t).add (traceLift_time gL gR (by decide : 1 < 3) x t),
    fun x hx t => (dx x hx t).add (traceLift_time gL gR (by decide : 0 < 3) x t),
    ct.add (hVc 2 (by decide)).continuousOn, cx.add (hXc 1 (by decide)).continuousOn⟩
  · intro x hx t
    have H := e x hx t
    dsimp only [K, U, F] at H ⊢
    linarith
  · intro t
    have he := eL t
    have h := div_self (robinTraceFactor_pos hL D).ne'
    have hL' : L.alpha * V 0 D.a t - L.beta * X 0 D.a t = L.g t := by
      dsimp [V, X, traceLift, a, b, a1, b1]
      simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul, add_zero, iteratedDeriv_zero]
      have H : (L.alpha * (D.b - D.a)^2 + 2 * L.beta * (D.b - D.a)) / cL = 1 := h
      linear_combination (L.g t) * H
    dsimp only [BoundaryOp1D.evalLeft, U, K]
    linarith
  · intro t
    have he := eR t
    have h := div_self (robinTraceFactor_pos hR D).ne'
    have hR' : R.alpha * V 0 D.b t + R.beta * X 0 D.b t = R.g t := by
      dsimp [V, X, traceLift, a, b, a1, b1]
      simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul, zero_add, iteratedDeriv_zero, mul_zero]
      have H : (R.alpha * (D.b - D.a)^2 + 2 * R.beta * (D.b - D.a)) / cR = 1 := h
      linear_combination (R.g t) * H
    dsimp only [BoundaryOp1D.evalRight, U, K]
    linarith

private def robinConstant (D : Domain1D) (T c : ℝ) : ParabolicC21PeriodicOn D T (fun _ _ => c) where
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

/-- The uniform estimate for the linear periodic Robin inverse, valid also with a spatial
first-order term. The wall signs use positivity of the original Robin coefficients. -/
theorem linear_periodic_robin_abs_le {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T B : ℝ}
    {u h : ℝ → ℝ → ℝ} (b : ℝ → ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T)
    (hl : L.IsStrictRobinOrDirichlet) (hr : R.IsStrictRobinOrDirichlet)
    (U : ParabolicC21PeriodicOn D T u)
    (hbcL : ∀ t, L.alpha * u D.a t - L.beta * U.ux D.a t = 0)
    (hbcR : ∀ t, R.alpha * u D.b t + R.beta * U.ux D.b t = 0)
    (hpde : ∀ x ∈ D.interior, ∀ t, U.ut x t - ν * U.uxx x t + b x * U.ux x t + Λ * u x t = h x t)
    (hH : ∀ x ∈ D.interior, ∀ t, |h x t| ≤ B) : ∀ x ∈ D.closed, ∀ t, |u x t| ≤ B / Λ := by
  have hx₀ : (D.a + D.b) / 2 ∈ D.interior := ⟨by linarith [D.hab], by linarith [D.hab]⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hH _ hx₀ 0)
  let P : Parabolic1DProblem := {
    dom := D
    timeMode := .periodic T hT
    eps := ν
    heps := hν
    nu := ν
    hnu := hν
    drift := b
    reaction := fun _ _ v => Λ * v
    source := fun _ _ => 0
    bcLeft := { L with g := fun _ => 0 }
    bcRight := { R with g := fun _ => 0 } }
  have hnon := div_nonneg hB hΛ.le
  have hL0 := mul_nonneg hl.1.le hnon
  have hR0 := mul_nonneg hr.1.le hnon
  have hres : PeriodicResidualLE (P := P) U.toWeak (robinConstant D T (B/Λ)).toWeak := by
    constructor
    · intro x hx t
      change U.ut x t - ν * U.uxx x t + b x * U.ux x t + Λ * u x t - 0 ≤
        0 - ν * 0 + b x * 0 + Λ * (B/Λ) - 0
      simp only [mul_zero, sub_zero, add_zero, zero_add, mul_div_cancel₀ _ hΛ.ne']
      rw [hpde x hx t]
      exact (le_abs_self _).trans (hH x hx t)
    · intro t
      change L.alpha * u D.a t - L.beta * U.ux D.a t - 0 ≤ L.alpha * (B / Λ) - L.beta * 0 - 0
      simpa only [hbcL t, sub_zero, mul_zero] using hL0
    · intro t
      change R.alpha * u D.b t + R.beta * U.ux D.b t - 0 ≤ R.alpha * (B / Λ) + R.beta * 0 - 0
      simpa only [hbcR t, sub_zero, mul_zero, add_zero] using hR0
  have hres' : PeriodicResidualLE (P := P) (robinConstant D T (-(B/Λ))).toWeak U.toWeak := by
    constructor
    · intro x hx t
      change 0 - ν * 0 + b x * 0 + Λ * (-(B/Λ)) - 0 ≤
        U.ut x t - ν * U.uxx x t + b x * U.ux x t + Λ * u x t - 0
      simp only [mul_zero, sub_zero, mul_neg, add_zero, zero_add, mul_div_cancel₀ _ hΛ.ne']
      rw [hpde x hx t]
      exact (abs_le.mp (hH x hx t)).1
    · intro t
      change L.alpha * (-(B/Λ)) - L.beta * 0 - 0 ≤ L.alpha * u D.a t - L.beta * U.ux D.a t - 0
      simpa only [hbcL t, sub_zero, mul_zero, mul_neg] using neg_nonpos.mpr hL0
    · intro t
      change R.alpha * (-(B/Λ)) + R.beta * 0 - 0 ≤ R.alpha * u D.b t + R.beta * U.ux D.b t - 0
      simpa only [hbcR t, sub_zero, mul_zero, add_zero, mul_neg] using neg_nonpos.mpr hR0
  intro x hx t
  exact abs_le.mpr ⟨parabolic_periodic_comparison hT _ _ hl hr hres'
    (fun _ _ _ hlt => mul_lt_mul_of_pos_left hlt hΛ) x hx t,
    parabolic_periodic_comparison hT _ _ hl hr hres
    (fun _ _ _ hlt => mul_lt_mul_of_pos_left hlt hΛ) x hx t⟩

private def robinSubJet {D T f g} (U : ParabolicC21PeriodicOn D T f) (V : ParabolicC21PeriodicOn D T g) :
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

private def robinShiftJet {D T f} (U : ParabolicC21PeriodicOn D T f) (s : ℝ) :
    ParabolicC21PeriodicOn D T (fun x t => f x (t+s)) where
  periodic x hx t := by simpa only [add_right_comm t s T] using U.periodic x hx (t+s)
  continuous := U.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    (fun _ hx => ⟨hx.1, trivial⟩)
  ux x t := U.ux x (t+s)
  uxx x t := U.uxx x (t+s)
  ut x t := U.ut x (t+s)
  continuous_ux := U.continuous_ux.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    (fun _ hx => ⟨hx.1, trivial⟩)
  continuous_uxx := U.continuous_uxx.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    (fun _ hx => ⟨hx.1, trivial⟩)
  continuous_ut := U.continuous_ut.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    (fun _ hx => ⟨hx.1, trivial⟩)
  space1 x hx t := U.space1 x hx (t+s)
  space2 x hx t := U.space2 x hx (t+s)
  time x hx t := by
    simpa only [one_smul, id_eq, Function.comp_def] using (U.time x hx (t+s)).scomp t ((hasDerivAt_id t).add_const s)

private theorem robinBoundDerivative {f g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t, HasDerivAt f (g t) t) (hb : ∀ s t, |f (t+s) - f t| ≤ M * |s|) (t : ℝ) : |g t| ≤ M := by
  have hL : LipschitzWith ⟨M, hM⟩ f := LipschitzWith.of_dist_le_mul fun x y => by
    have H := hb (x-y) y
    rw [show y+(x-y) = x by ring] at H
    rw [Real.dist_eq, Real.dist_eq]
    change |f x - f y| ≤ M * |x-y|
    exact H
  have H := norm_deriv_le_of_lipschitz hL (x₀ := t)
  change ‖deriv f t‖ ≤ M at H
  simpa only [(hf t).deriv, Real.norm_eq_abs] using H

private theorem robinTimeDifferenceBound {f g : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, |g t| ≤ M) (s t : ℝ) :
    |f (t+s) - f t| ≤ M * |s| := by
  have H := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => by simpa only [Real.norm_eq_abs] using hg x)
    (mem_univ t) (mem_univ (t+s))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using H

/-- The uniform estimate commutes with time differentiation. This first derivative estimate
uses translations and therefore needs no time derivative of the second spatial derivative. -/
theorem linear_periodic_robin_time_abs_le {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T B : ℝ}
    {u h ht : ℝ → ℝ → ℝ} (b : ℝ → ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T)
    (hl : L.IsStrictRobinOrDirichlet) (hr : R.IsStrictRobinOrDirichlet)
    (U : ParabolicC21PeriodicOn D T u)
    (hbcL : ∀ t, L.alpha * u D.a t - L.beta * U.ux D.a t = 0)
    (hbcR : ∀ t, R.alpha * u D.b t + R.beta * U.ux D.b t = 0)
    (hpde : ∀ x ∈ D.interior, ∀ t, U.ut x t - ν * U.uxx x t + b x * U.ux x t + Λ * u x t = h x t)
    (hd : ∀ x ∈ D.interior, ∀ t, HasDerivAt (h x) (ht x t) t)
    (hH : ∀ x ∈ D.interior, ∀ t, |ht x t| ≤ B) : ∀ x ∈ D.closed, ∀ t, |U.ut x t| ≤ B / Λ := by
  have hx₀ : (D.a + D.b) / 2 ∈ D.interior := ⟨by linarith [D.hab], by linarith [D.hab]⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hH _ hx₀ 0)
  intro x hx t
  apply robinBoundDerivative (div_nonneg hB hΛ.le) (U.time x hx)
  intro s τ
  let V := robinSubJet (robinShiftJet U s) U
  have hL (r : ℝ) : L.alpha * (u D.a (r+s) - u D.a r) - L.beta * V.ux D.a r = 0 := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hbcL (r+s) - hbcL r
  have hR (r : ℝ) : R.alpha * (u D.b (r+s) - u D.b r) + R.beta * V.ux D.b r = 0 := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hbcR (r+s) - hbcR r
  have hE (y : ℝ) (hy : y ∈ D.interior) (r : ℝ) :
      V.ut y r - ν * V.uxx y r + b y * V.ux y r + Λ * (u y (r+s) - u y r) = h y (r+s) - h y r := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hpde y hy (r+s) - hpde y hy r
  exact (linear_periodic_robin_abs_le b hν hΛ hT hl hr V hL hR hE
    (fun y hy r => robinTimeDifferenceBound (hd y hy) (hH y hy) s r) x hx τ).trans_eq (by ring)

/-- The second time jet has the same maximum-principle estimate. The two time differences
are taken before passing to derivatives. -/
theorem linear_periodic_robin_time2_abs_le {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T B : ℝ}
    {u utt h ht htt : ℝ → ℝ → ℝ} (b : ℝ → ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T)
    (hl : L.IsStrictRobinOrDirichlet) (hr : R.IsStrictRobinOrDirichlet)
    (U : ParabolicC21PeriodicOn D T u)
    (hbcL : ∀ t, L.alpha * u D.a t - L.beta * U.ux D.a t = 0)
    (hbcR : ∀ t, R.alpha * u D.b t + R.beta * U.ux D.b t = 0)
    (hpde : ∀ x ∈ D.interior, ∀ t, U.ut x t - ν * U.uxx x t + b x * U.ux x t + Λ * u x t = h x t)
    (hd : ∀ x ∈ D.interior, ∀ t, HasDerivAt (h x) (ht x t) t)
    (hdd : ∀ x ∈ D.interior, ∀ t, HasDerivAt (ht x) (htt x t) t)
    (hu : ∀ x ∈ D.closed, ∀ t, HasDerivAt (U.ut x) (utt x t) t)
    (hH : ∀ x ∈ D.interior, ∀ t, |htt x t| ≤ B) : ∀ x ∈ D.closed, ∀ t, |utt x t| ≤ B / Λ := by
  have hx₀ : (D.a + D.b) / 2 ∈ D.interior := ⟨by linarith [D.hab], by linarith [D.hab]⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hH _ hx₀ 0)
  intro x hx t
  apply robinBoundDerivative (div_nonneg hB hΛ.le) (hu x hx)
  intro s τ
  let V := robinSubJet (robinShiftJet U s) U
  have hL (r : ℝ) : L.alpha * (u D.a (r+s) - u D.a r) - L.beta * V.ux D.a r = 0 := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hbcL (r+s) - hbcL r
  have hR (r : ℝ) : R.alpha * (u D.b (r+s) - u D.b r) + R.beta * V.ux D.b r = 0 := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hbcR (r+s) - hbcR r
  have hE (y : ℝ) (hy : y ∈ D.interior) (r : ℝ) :
      V.ut y r - ν * V.uxx y r + b y * V.ux y r + Λ * (u y (r+s) - u y r) = h y (r+s) - h y r := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hpde y hy (r+s) - hpde y hy r
  have hdt y (hy : y ∈ D.interior) r :
      HasDerivAt (fun t => h y (t+s) - h y t) (ht y (r+s) - ht y r) r := by
    have H := (hd y hy (r+s)).scomp r ((hasDerivAt_id r).add_const s)
    have H' : HasDerivAt (fun t => h y (t+s)) (ht y (r+s)) r := by
      simpa only [one_smul, id_eq, Function.comp_def] using H
    exact H'.sub (hd y hy r)
  exact (linear_periodic_robin_time_abs_le b hν hΛ hT hl hr V hL hR hE hdt
    (fun y hy r => robinTimeDifferenceBound (hdd y hy) (hH y hy) s r) x hx τ).trans_eq (by ring)

private def robinClamp (D : Domain1D) (x : ℝ) : ℝ := max D.a (min x D.b)

private theorem robinClamp_mem (D : Domain1D) (x : ℝ) : robinClamp D x ∈ D.closed :=
  ⟨le_max_left _ _, max_le D.hab.le (min_le_right _ _)⟩

private theorem robinClamp_eq {D : Domain1D} {x : ℝ} (hx : x ∈ D.closed) : robinClamp D x = x := by
  simp only [robinClamp, min_eq_left hx.2, max_eq_right hx.1]

private theorem continuous_robinClamp (D : Domain1D) : Continuous (robinClamp D) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The nonhomogeneous linear inverse with data defined only through their restriction to the
closed cylinder. No regularity outside the spatial interval is imposed. -/
theorem linear_periodic_robin_on (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν Λ T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T) {h ht htt : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (uncurry h) (D.closed ×ˢ univ))
    (htc : ContinuousOn (uncurry ht) (D.closed ×ˢ univ))
    (httc : ContinuousOn (uncurry htt) (D.closed ×ˢ univ))
    (hp : ∀ x ∈ D.closed, Periodic (h x) T) (d1 : ∀ x ∈ D.closed, ∀ t, HasDerivAt (h x) (ht x t) t)
    (d2 : ∀ x ∈ D.closed, ∀ t, HasDerivAt (ht x) (htt x t) t)
    (gL : ContDiff ℝ 3 L.g) (gR : ContDiff ℝ 3 R.g)
    (pL : Periodic L.g T) (pR : Periodic R.g T) :
    ∃ (u : ℝ → ℝ → ℝ) (J : ParabolicC21PeriodicOn D T u) (utt uxt : ℝ → ℝ → ℝ),
      (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * u x t = h x t) ∧
      (∀ t, L.evalLeft (u D.a t) (J.ux D.a t) t = 0) ∧
      (∀ t, R.evalRight (u D.b t) (J.ux D.b t) t = 0) ∧
      (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ut x) (utt x t) t) ∧
      (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ux x) (uxt x t) t) ∧
      ContinuousOn (fun p : ℝ × ℝ => utt p.1 p.2) (D.closed ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => uxt p.1 p.2) (D.closed ×ˢ univ) := by
  have hlift {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (uncurry f) (D.closed ×ˢ univ)) :
      Continuous (uncurry (fun x => f (robinClamp D x))) :=
    hf.comp_continuous (((continuous_robinClamp D).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨robinClamp_mem D p.1, trivial⟩)
  obtain ⟨u, J, utt, uxt, e, props⟩ := linear_periodic_robin D L R hL hR hν hΛ hT
    (hlift hc) (hlift htc) (hlift httc) (fun x => hp _ (robinClamp_mem D x))
    (fun x t => d1 _ (robinClamp_mem D x) t) (fun x t => d2 _ (robinClamp_mem D x) t)
    gL gR pL pR
  exact ⟨u, J, utt, uxt, fun x hx t => by simpa only [robinClamp_eq hx] using e x hx t, props⟩

/-- The conjugated problem retains the outward derivative multipliers, and rescales the
inhomogeneous traces by the weight at the corresponding endpoint. -/
def toLiouvilleRobin (P : Parabolic1DProblem) : Parabolic1DProblem :=
  { P.toLiouvilleDirichlet with
    bcLeft := {
      alpha := P.bcLeft.alpha - P.bcLeft.beta * liouvilleSlope P P.dom.a
      beta := P.bcLeft.beta
      g := fun t => P.bcLeft.g t / liouvilleWeight P P.dom.a }
    bcRight := {
      alpha := P.bcRight.alpha + P.bcRight.beta * liouvilleSlope P P.dom.b
      beta := P.bcRight.beta
      g := fun t => P.bcRight.g t / liouvilleWeight P P.dom.b } }

/-- The two original Robin residuals are exactly the conjugated residuals multiplied by
a positive endpoint weight. Both formulas use differentiation in increasing `x`. -/
theorem liouville_robin_boundary_eq (P : Parabolic1DProblem) (t l lx r rx : ℝ) :
    P.bcLeft.evalLeft (liouvilleWeight P P.dom.a * l)
      (liouvilleWeight P P.dom.a * (lx + liouvilleSlope P P.dom.a * l)) t =
        liouvilleWeight P P.dom.a * (toLiouvilleRobin P).bcLeft.evalLeft l lx t ∧
    P.bcRight.evalRight (liouvilleWeight P P.dom.b * r)
      (liouvilleWeight P P.dom.b * (rx + liouvilleSlope P P.dom.b * r)) t =
        liouvilleWeight P P.dom.b * (toLiouvilleRobin P).bcRight.evalRight r rx t := by
  constructor
  · dsimp [toLiouvilleRobin, BoundaryOp1D.evalLeft]
    field_simp [(liouvilleWeight_pos P P.dom.a).ne']
    ring
  · dsimp [toLiouvilleRobin, BoundaryOp1D.evalRight]
    field_simp [(liouvilleWeight_pos P P.dom.b).ne']
    ring

private theorem robinSlopeBound {D : Domain1D} {f : ℝ → ℝ} {A B : ℝ}
    (J : StrongSpaceC2On D f) (hA : ∀ x ∈ D.closed, |f x| ≤ A)
    (hB : ∀ x ∈ D.closed, |J.fxx x| ≤ B) :
    ∀ x ∈ D.closed, |J.fx x| ≤ 2 * A / D.length + B * D.length := by
  obtain ⟨c, hc, hder⟩ := exists_hasDerivAt_eq_slope f J.fx D.hab J.continuousOn (fun x hx =>
    (J.deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
  have hc' : c ∈ D.closed := Ioo_subset_Icc_self hc
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB c hc')
  have hL : 0 < D.length := sub_pos.mpr D.hab
  have hed : J.fx c = (f D.b - f D.a) / D.length := hder
  intro x hx
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le J.deriv2
    (fun y hy => by simpa [Real.norm_eq_abs] using hB y hy) (convex_Icc D.a D.b) hc' hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at H
  have hdist : |x - c| ≤ D.length := abs_le.mpr
    ⟨by linarith [hx.1, hc.2, show D.length = D.b-D.a from rfl],
      by linarith [hx.2, hc.1, show D.length = D.b-D.a from rfl]⟩
  have hxc : |J.fx c| ≤ 2 * A / D.length := by
    rw [hed, abs_div, abs_of_pos hL]
    apply div_le_div_of_nonneg_right _ hL.le
    exact (abs_sub _ _).trans (by linarith [hA D.a ⟨le_rfl, D.hab.le⟩, hA D.b ⟨D.hab.le, le_rfl⟩])
  calc
    |J.fx x| = |J.fx c + (J.fx x - J.fx c)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hxc (H.trans (mul_le_mul_of_nonneg_left hdist hb)))

private theorem continuousOn_space_slice {D : Domain1D} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ)) (t : ℝ) :
    ContinuousOn (fun x => f x t) D.closed :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, trivial⟩)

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

private theorem robinTimeDifferenceGeometric {D : Domain1D} {T A B q : ℝ}
    {z : ℕ → ℝ → ℝ → ℝ} (J : ∀ n, ParabolicC21PeriodicOn D T (z n))
    (utt : ℕ → ℝ → ℝ → ℝ)
    (hutt : ∀ n x, x ∈ D.closed → ∀ t, HasDerivAt ((J n).ut x) (utt n x t) t)
    (hq : 0 ≤ q)
    (h0 : ∀ n x, x ∈ D.closed → ∀ t, |z (n+1) x t - z n x t| ≤ q^n * A)
    (h2 : ∀ n x, x ∈ D.closed → ∀ t, |utt n x t| ≤ B) :
    ∀ n x, x ∈ D.closed → ∀ t,
      |(J (n+1)).ut x t - (J n).ut x t| ≤ (2*A+2*B) * ((1+q)/2)^n := by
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
  have hder (i : ℕ) (s : ℝ) : HasDerivAt (z i x) ((J i).ut x s) s :=
    (J i).time x hx s
  have H := abs_first_deriv_le_of_abs_fun_and_second (B := 2*B)
    (f := fun s => z (n+1) x s - z n x s)
    (f' := fun s => (J (n+1)).ut x s - (J n).ut x s)
    (f'' := fun s => utt (n+1) x s - utt n x s)
    (fun s => (hder (n+1) s).sub (hder n s))
    (fun s => (hutt (n+1) x hx s).sub
      (hutt n x hx s))
    (fun s => (h0 n x hx s).trans (mul_le_mul_of_nonneg_right hqpow hA))
    (fun s => (abs_sub _ _).trans ((add_le_add (h2 (n+1) x hx s) (h2 n x hx s)).trans_eq (by ring))) t hδ
  refine H.trans_eq ?_
  field_simp [hδ.ne']
  ring

private theorem robinIterationLimit {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T A B K q : ℝ}
    {z : ℕ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hν : 0 < ν) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hq : 0 ≤ q) (hq' : q < 1)
    (J : ∀ n, ParabolicC21PeriodicOn D T (z n)) (utt : ℕ → ℝ → ℝ → ℝ)
    (hutt : ∀ n x, x ∈ D.closed → ∀ t, HasDerivAt ((J n).ut x) (utt n x t) t)
    (hZ : ∀ n x, x ∈ D.closed → ∀ t,
      (J (n+1)).ut x t - ν*(J (n+1)).uxx x t + Λ*z (n+1) x t = F x t (z n x t))
    (hF : ∀ x ∈ D.closed, ∀ t p r, |F x t p - F x t r| ≤ K * |p-r|)
    (h0 : ∀ n x, x ∈ D.closed → ∀ t, |z (n+1) x t - z n x t| ≤ q^n * A)
    (h2 : ∀ n x, x ∈ D.closed → ∀ t, |utt n x t| ≤ B)
    (hL : ∀ n t, L.evalLeft (z n D.a t) ((J n).ux D.a t) t = 0)
    (hR : ∀ n t, R.evalRight (z n D.b t) ((J n).ux D.b t) t = 0) :
    ∃ (u : ℝ → ℝ → ℝ) (U : ParabolicC21PeriodicOn D T u),
      (∀ t, L.evalLeft (u D.a t) (U.ux D.a t) t = 0) ∧
      (∀ t, R.evalRight (u D.b t) (U.ux D.b t) t = 0) ∧
      ∀ x ∈ D.closed, ∀ t, U.ut x t - ν*U.uxx x t + Λ*u x t = F x t (u x t) := by
  have ha : D.a ∈ D.closed := ⟨le_rfl, D.hab.le⟩
  have hb : D.b ∈ D.closed := ⟨D.hab.le, le_rfl⟩
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (h0 0 D.a ha 0)
  let S := D.closed ×ˢ (univ : Set ℝ)
  let ρ := (1+q)/2
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  have hqd (n : ℕ) : q^n ≤ ρ^n := pow_le_pow_left₀ hq (by dsimp [ρ]; linarith) n
  let C := 2*A+2*B
  let E := (C + (Λ*ρ+K)*A)/ν
  let Fₓ := fun n (p : ℝ × ℝ) => (J n).ux p.1 p.2
  let Fₓₓ := fun n (p : ℝ × ℝ) => (J n).uxx p.1 p.2
  have ht := robinTimeDifferenceGeometric J utt hutt hq h0 h2
  have hxx (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      |(J (n+2)).uxx x t - (J (n+1)).uxx x t| ≤ E * ρ^n := by
    have H₁ := hZ (n+1) x hx t
    have H₀ := hZ n x hx t
    have he : ν*((J (n+2)).uxx x t - (J (n+1)).uxx x t) =
        ((J (n+2)).ut x t - (J (n+1)).ut x t) + Λ*(z (n+2) x t-z (n+1) x t) -
          (F x t (z (n+1) x t)-F x t (z n x t)) := by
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
        (by rw [abs_mul, abs_of_nonneg hΛ]; exact mul_le_mul_of_nonneg_left hb₂ hΛ)) hb₃)
    apply le_of_mul_le_mul_left _ hν
    calc
      _ ≤ C*ρ^(n+1) + Λ*(ρ^(n+1)*A) + K*(ρ^n*A) := hmul
      _ ≤ ν * (E * ρ^n) := by
        have he' : ν * (E * ρ^n) = (C + (Λ*ρ+K)*A) * ρ^n := by dsimp [E]; field_simp [hν.ne']
        rw [he']
        rw [pow_succ]
        nlinarith [mul_nonneg hC (mul_nonneg (pow_nonneg hρ n) (sub_nonneg.mpr hρ'.le))]
  let G := 2 * (ρ * A) / D.length + E * D.length
  have hxD (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      |(J (n+2)).ux x t - (J (n+1)).ux x t| ≤ G * ρ^n := by
    have H := robinSlopeBound ((robinSubJet (J (n+2)) (J (n+1))).space t)
      (fun y hy => (h0 (n+1) y hy t).trans ((mul_le_mul_of_nonneg_right (hqd (n+1)) hA).trans_eq (by rw [pow_succ])))
      (fun y hy => hxx n y hy t) x hx
    refine H.trans_eq ?_
    dsimp [G]
    ring
  have sq : Summable (fun n : ℕ => q^n) := summable_geometric_of_lt_one hq hq'
  have sr : Summable (fun n : ℕ => ρ^n) := summable_geometric_of_lt_one hρ hρ'
  obtain ⟨u, huc, hu⟩ := exists_uniform_limit_of_summable_differences (S := S)
    (fun n => (J n).continuous) (sq.mul_right A) (fun n p hp => by simpa [Real.norm_eq_abs] using h0 n p.1 hp.1 p.2)
  obtain ⟨ut, hutc, hut⟩ := exists_uniform_limit_of_summable_differences (S := S)
    (fun n => (J n).continuous_ut) (sr.mul_left C) (fun n p hp => by
      rw [Real.norm_eq_abs]
      exact ht n p.1 hp.1 p.2)
  obtain ⟨ux, huxc, hux⟩ := exists_uniform_limit_of_summable_differences (S := S) (f := fun n => Fₓ (n+1))
    (fun n => (J (n+1)).continuous_ux) (sr.mul_left G) (fun n p hp => by
      simpa [Fₓ, Real.norm_eq_abs] using hxD n p.1 hp.1 p.2)
  obtain ⟨uxx, huxxc, huxx⟩ := exists_uniform_limit_of_summable_differences (S := S) (f := fun n => Fₓₓ (n+1))
    (fun n => (J (n+1)).continuous_uxx) (sr.mul_left E) (fun n p hp => by
      simpa [Fₓₓ, Real.norm_eq_abs] using hxx n p.1 hp.1 p.2)
  have huv (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : Tendsto (fun n => z n x t) atTop (𝓝 (u (x,t))) :=
    hu.tendsto_at ⟨hx, trivial⟩
  have huv' (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : Tendsto (fun n => z (n+1) x t) atTop (𝓝 (u (x,t))) :=
    (huv x hx t).comp (tendsto_add_atTop_nat 1)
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
      exact (J n).periodic x hx t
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
  refine ⟨fun x t => u (x,t), U, ?_, ?_, fun x hx t => ?_⟩
  · intro t
    have H := (((tendsto_const_nhds (x := L.alpha)).mul (huv' D.a ha t)).sub
      ((tendsto_const_nhds (x := L.beta)).mul (hux.tendsto_at (show (D.a,t) ∈ S from ⟨ha,trivial⟩)))).sub
      (tendsto_const_nhds (x := L.g t))
    have he : (fun n => L.alpha * z (n+1) D.a t - L.beta * Fₓ (n+1) (D.a,t) - L.g t) =
        fun _ : ℕ => (0 : ℝ) := funext fun n => hL (n+1) t
    rw [he] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  · intro t
    have H := (((tendsto_const_nhds (x := R.alpha)).mul (huv' D.b hb t)).add
      ((tendsto_const_nhds (x := R.beta)).mul (hux.tendsto_at (show (D.b,t) ∈ S from ⟨hb,trivial⟩)))).sub
      (tendsto_const_nhds (x := R.g t))
    have he : (fun n => R.alpha * z (n+1) D.b t + R.beta * Fₓ (n+1) (D.b,t) - R.g t) =
        fun _ : ℕ => (0 : ℝ) := funext fun n => hR (n+1) t
    rw [he] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  · have hf : Continuous (F x t) := by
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

private structure RobinTimeJet2 (D : Domain1D) (f : ℝ → ℝ → ℝ) where
  dt : ℝ → ℝ → ℝ
  dtt : ℝ → ℝ → ℝ
  continuous_dt : ContinuousOn (uncurry dt) (D.closed ×ˢ univ)
  continuous_dtt : ContinuousOn (uncurry dtt) (D.closed ×ˢ univ)
  deriv1 : ∀ x ∈ D.closed, ∀ t, HasDerivAt (f x) (dt x t) t
  deriv2 : ∀ x ∈ D.closed, ∀ t, HasDerivAt (dt x) (dtt x t) t

private abbrev RobinStatePoint := (ℝ × ℝ) × ℝ

private def robinPath {D : Domain1D} {u : ℝ → ℝ → ℝ} (U : RobinTimeJet2 D u)
    (H : RobinStatePoint → ℝ) (hH : ContDiff ℝ 2 H)
    (hu : ContinuousOn (uncurry u) (D.closed ×ˢ univ)) :
    RobinTimeJet2 D (fun x t => H ((x,t),u x t)) := by
  let p (x t : ℝ) : RobinStatePoint := ((x,t),u x t)
  let e (x t : ℝ) : RobinStatePoint := ((0,1),U.dt x t)
  let a (x t : ℝ) : RobinStatePoint := ((0,0),U.dtt x t)
  let dH := fderiv ℝ H
  let ddH := fderiv ℝ dH
  have hdH : ContDiff ℝ 1 dH := hH.fderiv_right (by decide)
  have hddH : Continuous ddH := hdH.continuous_fderiv (by decide)
  have hp : ContinuousOn (uncurry p) (D.closed ×ˢ univ) := continuousOn_id.prodMk hu
  have he : ContinuousOn (uncurry e) (D.closed ×ˢ univ) := continuousOn_const.prodMk U.continuous_dt
  have ha : ContinuousOn (uncurry a) (D.closed ×ˢ univ) := continuousOn_const.prodMk U.continuous_dtt
  have hp' (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : HasDerivAt (p x) (e x t) t :=
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).prodMk (U.deriv1 x hx t)
  have he' (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : HasDerivAt (e x) (a x t) t :=
    (hasDerivAt_const t (0,1)).prodMk (U.deriv2 x hx t)
  refine ⟨fun x t => dH (p x t) (e x t),
    fun x t => ddH (p x t) (e x t) (e x t) + dH (p x t) (a x t),
    (hdH.continuous.comp_continuousOn hp).clm_apply he,
    (((hddH.comp_continuousOn hp).clm_apply he).clm_apply he).add ((hdH.continuous.comp_continuousOn hp).clm_apply ha),
    fun x hx t => ?_, fun x hx t => ?_⟩
  · exact ((hH.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (hp' x hx t))
  · have hh := ((hdH.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (hp' x hx t)).clm_apply (he' x hx t)
    exact hh

private theorem robinVariable_abs_le {D : Domain1D} {L R : BoundaryOp1D} {ν T B : ℝ}
    {u h : ℝ → ℝ → ℝ} (b c : ℝ → ℝ) (hν : 0 < ν) (hc : ∀ x ∈ D.interior, 0 < c x) (hT : 0 < T)
    (hl : L.IsStrictRobinOrDirichlet) (hr : R.IsStrictRobinOrDirichlet)
    (U : ParabolicC21PeriodicOn D T u)
    (hbcL : ∀ t, L.alpha * u D.a t - L.beta * U.ux D.a t = 0)
    (hbcR : ∀ t, R.alpha * u D.b t + R.beta * U.ux D.b t = 0)
    (hpde : ∀ x ∈ D.interior, ∀ t, U.ut x t - ν * U.uxx x t + b x * U.ux x t + c x * u x t = h x t)
    (hH : ∀ x ∈ D.interior, ∀ t, |h x t| ≤ c x * B) (hB : 0 ≤ B) : ∀ x ∈ D.closed, ∀ t, |u x t| ≤ B := by
  let P : Parabolic1DProblem := {
    dom := D
    timeMode := .periodic T hT
    eps := ν
    heps := hν
    nu := ν
    hnu := hν
    drift := b
    reaction := fun x _ v => c x * v
    source := fun _ _ => 0
    bcLeft := { L with g := fun _ => 0 }
    bcRight := { R with g := fun _ => 0 } }
  have hL0 := mul_nonneg hl.1.le hB
  have hR0 := mul_nonneg hr.1.le hB
  have hres : PeriodicResidualLE (P := P) U.toWeak (robinConstant D T (B)).toWeak := by
    constructor
    · intro x hx t
      change U.ut x t - ν * U.uxx x t + b x * U.ux x t + c x * u x t - 0 ≤
        0 - ν * 0 + b x * 0 + c x * B - 0
      simp only [mul_zero, sub_zero, add_zero, zero_add]
      rw [hpde x hx t]
      exact (le_abs_self _).trans (hH x hx t)
    · intro t
      change L.alpha * u D.a t - L.beta * U.ux D.a t - 0 ≤ L.alpha * (B) - L.beta * 0 - 0
      simpa only [hbcL t, sub_zero, mul_zero] using hL0
    · intro t
      change R.alpha * u D.b t + R.beta * U.ux D.b t - 0 ≤ R.alpha * (B) + R.beta * 0 - 0
      simpa only [hbcR t, sub_zero, mul_zero, add_zero] using hR0
  have hres' : PeriodicResidualLE (P := P) (robinConstant D T (-(B))).toWeak U.toWeak := by
    constructor
    · intro x hx t
      change 0 - ν * 0 + b x * 0 + c x * (-B) - 0 ≤
        U.ut x t - ν * U.uxx x t + b x * U.ux x t + c x * u x t - 0
      simp only [mul_zero, sub_zero, mul_neg, add_zero, zero_add]
      rw [hpde x hx t]
      exact (abs_le.mp (hH x hx t)).1
    · intro t
      change L.alpha * (-(B)) - L.beta * 0 - 0 ≤ L.alpha * u D.a t - L.beta * U.ux D.a t - 0
      simpa only [hbcL t, sub_zero, mul_zero, mul_neg] using neg_nonpos.mpr hL0
    · intro t
      change R.alpha * (-(B)) + R.beta * 0 - 0 ≤ R.alpha * u D.b t + R.beta * U.ux D.b t - 0
      simpa only [hbcR t, sub_zero, mul_zero, add_zero, mul_neg] using neg_nonpos.mpr hR0
  intro x hx t
  exact abs_le.mpr ⟨parabolic_periodic_comparison hT _ _ hl hr hres'
    (fun x hx _ hlt => mul_lt_mul_of_pos_left hlt (hc x hx)) x hx t,
    parabolic_periodic_comparison hT _ _ hl hr hres
    (fun x hx _ hlt => mul_lt_mul_of_pos_left hlt (hc x hx)) x hx t⟩

private theorem robinVariable_time_abs_le {D : Domain1D} {L R : BoundaryOp1D} {ν T B : ℝ}
    {u h ht : ℝ → ℝ → ℝ} (b c : ℝ → ℝ) (hν : 0 < ν) (hc : ∀ x ∈ D.interior, 0 < c x) (hT : 0 < T)
    (hl : L.IsStrictRobinOrDirichlet) (hr : R.IsStrictRobinOrDirichlet)
    (U : ParabolicC21PeriodicOn D T u)
    (hbcL : ∀ t, L.alpha * u D.a t - L.beta * U.ux D.a t = 0)
    (hbcR : ∀ t, R.alpha * u D.b t + R.beta * U.ux D.b t = 0)
    (hpde : ∀ x ∈ D.interior, ∀ t, U.ut x t - ν * U.uxx x t + b x * U.ux x t + c x * u x t = h x t)
    (hd : ∀ x ∈ D.interior, ∀ t, HasDerivAt (h x) (ht x t) t)
    (hH : ∀ x ∈ D.interior, ∀ t, |ht x t| ≤ c x * B) (hB : 0 ≤ B) : ∀ x ∈ D.closed, ∀ t, |U.ut x t| ≤ B := by
  intro x hx t
  apply robinBoundDerivative hB (U.time x hx)
  intro s τ
  let V := robinSubJet (robinShiftJet U s) U
  have hL (r : ℝ) : L.alpha * (u D.a (r+s) - u D.a r) - L.beta * V.ux D.a r = 0 := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hbcL (r+s) - hbcL r
  have hR (r : ℝ) : R.alpha * (u D.b (r+s) - u D.b r) + R.beta * V.ux D.b r = 0 := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hbcR (r+s) - hbcR r
  have hE (y : ℝ) (hy : y ∈ D.interior) (r : ℝ) :
      V.ut y r - ν * V.uxx y r + b y * V.ux y r + c y * (u y (r+s) - u y r) = h y (r+s) - h y r := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hpde y hy (r+s) - hpde y hy r
  exact (robinVariable_abs_le b c hν hc hT hl hr V hL hR hE
    (fun y hy r => robinTimeDifferenceBound (hd y hy) (hH y hy) s r |>.trans_eq (by ring)) (mul_nonneg hB (abs_nonneg _)) x hx τ)

private theorem robinVariable_time2_abs_le {D : Domain1D} {L R : BoundaryOp1D} {ν T B : ℝ}
    {u utt h ht htt : ℝ → ℝ → ℝ} (b c : ℝ → ℝ) (hν : 0 < ν) (hc : ∀ x ∈ D.interior, 0 < c x) (hT : 0 < T)
    (hl : L.IsStrictRobinOrDirichlet) (hr : R.IsStrictRobinOrDirichlet)
    (U : ParabolicC21PeriodicOn D T u)
    (hbcL : ∀ t, L.alpha * u D.a t - L.beta * U.ux D.a t = 0)
    (hbcR : ∀ t, R.alpha * u D.b t + R.beta * U.ux D.b t = 0)
    (hpde : ∀ x ∈ D.interior, ∀ t, U.ut x t - ν * U.uxx x t + b x * U.ux x t + c x * u x t = h x t)
    (hd : ∀ x ∈ D.interior, ∀ t, HasDerivAt (h x) (ht x t) t)
    (hdd : ∀ x ∈ D.interior, ∀ t, HasDerivAt (ht x) (htt x t) t)
    (hu : ∀ x ∈ D.closed, ∀ t, HasDerivAt (U.ut x) (utt x t) t)
    (hH : ∀ x ∈ D.interior, ∀ t, |htt x t| ≤ c x * B) (hB : 0 ≤ B) : ∀ x ∈ D.closed, ∀ t, |utt x t| ≤ B := by
  intro x hx t
  apply robinBoundDerivative hB (hu x hx)
  intro s τ
  let V := robinSubJet (robinShiftJet U s) U
  have hL (r : ℝ) : L.alpha * (u D.a (r+s) - u D.a r) - L.beta * V.ux D.a r = 0 := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hbcL (r+s) - hbcL r
  have hR (r : ℝ) : R.alpha * (u D.b (r+s) - u D.b r) + R.beta * V.ux D.b r = 0 := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hbcR (r+s) - hbcR r
  have hE (y : ℝ) (hy : y ∈ D.interior) (r : ℝ) :
      V.ut y r - ν * V.uxx y r + b y * V.ux y r + c y * (u y (r+s) - u y r) = h y (r+s) - h y r := by
    dsimp [V, robinSubJet, robinShiftJet]
    linear_combination hpde y hy (r+s) - hpde y hy r
  have hdt y (hy : y ∈ D.interior) r :
      HasDerivAt (fun t => h y (t+s) - h y t) (ht y (r+s) - ht y r) r := by
    have H := (hd y hy (r+s)).scomp r ((hasDerivAt_id r).add_const s)
    have H' : HasDerivAt (fun t => h y (t+s)) (ht y (r+s)) r := by
      simpa only [one_smul, id_eq, Function.comp_def] using H
    exact H'.sub (hd y hy r)
  exact (robinVariable_time_abs_le b c hν hc hT hl hr V hL hR hE hdt
    (fun y hy r => robinTimeDifferenceBound (hdd y hy) (hH y hy) s r |>.trans_eq (by ring)) (mul_nonneg hB (abs_nonneg _)) x hx τ)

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

private structure RobinSolveStep (D : Domain1D) (L R : BoundaryOp1D) (ν Λ T : ℝ)
    (f : ℝ → ℝ → ℝ) where
  u : ℝ → ℝ → ℝ
  jet : ParabolicC21PeriodicOn D T u
  tt : ℝ → ℝ → ℝ
  continuous_tt : ContinuousOn (uncurry tt) (D.closed ×ˢ univ)
  deriv_tt : ∀ x ∈ D.closed, ∀ t, HasDerivAt (jet.ut x) (tt x t) t
  equation : ∀ x ∈ D.closed, ∀ t, jet.ut x t - ν*jet.uxx x t + Λ*u x t = f x t
  left : ∀ t, L.evalLeft (u D.a t) (jet.ux D.a t) t = 0
  right : ∀ t, R.evalRight (u D.b t) (jet.ux D.b t) t = 0

private theorem robinSolveStep_exists {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T)
    (gL : ContDiff ℝ 3 L.g) (gR : ContDiff ℝ 3 R.g) (pL : Periodic L.g T) (pR : Periodic R.g T)
    {f : ℝ → ℝ → ℝ} (hc : ContinuousOn (uncurry f) (D.closed ×ˢ univ))
    (hp : ∀ x ∈ D.closed, Periodic (f x) T) (J : RobinTimeJet2 D f) :
    Nonempty (RobinSolveStep D L R ν Λ T f) := by
  obtain ⟨u, U, utt, _, he, hl, hr, hdt, _, hct, _⟩ := linear_periodic_robin_on D L R hL hR hν hΛ hT
    hc J.continuous_dt J.continuous_dtt hp J.deriv1 J.deriv2 gL gR pL pR
  exact ⟨⟨u,U,utt,hct,hdt,he,hl,hr⟩⟩

private def RobinSolveStep.timeJet {D L R ν Λ T f} (U : RobinSolveStep D L R ν Λ T f) :
    RobinTimeJet2 D U.u := ⟨U.jet.ut,U.tt,U.jet.continuous_ut,U.continuous_tt,U.jet.time,U.deriv_tt⟩

private theorem robinSolveIteration {P : Parabolic1DProblem} {Λ T q C K I : ℝ}
    (hΛ : 0 < Λ) (hT : 0 < T) (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hL : P.bcLeft.IsStrictRobinOrDirichlet) (hR : P.bcRight.IsStrictRobinOrDirichlet)
    (hL' : (toLiouvilleRobin P).bcLeft.IsStrictRobinOrDirichlet)
    (hR' : (toLiouvilleRobin P).bcRight.IsStrictRobinOrDirichlet)
    (gL : ContDiff ℝ 3 P.bcLeft.g) (gR : ContDiff ℝ 3 P.bcRight.g)
    (pL : Periodic P.bcLeft.g T) (pR : Periodic P.bcRight.g T)
    (hb : Differentiable ℝ P.drift) (hW : ContDiff ℝ 2 (liouvilleWeight P))
    (hc : ∀ x ∈ P.dom.closed, 0 < Λ - liouvilleCorrection P x)
    (hI : ∀ x ∈ P.dom.closed, (liouvilleWeight P x)⁻¹ ≤ I)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ {u : ℝ → ℝ → ℝ}, ContinuousOn (uncurry u) (P.dom.closed ×ˢ univ) →
      ContinuousOn (uncurry (fun x t => F x t (u x t))) (P.dom.closed ×ˢ univ))
    (hp : ∀ x v, Periodic (fun t => F x t v) T)
    (hlip : ∀ x ∈ P.dom.closed, ∀ t p r, |F x t p - F x t r| ≤ K * |p-r|)
    (hcontract : ∀ x ∈ P.dom.closed, ∀ t p r,
      |F x t p - F x t r| ≤ (Λ - liouvilleCorrection P x) * q * |p-r|)
    (hjets : ∀ {u : ℝ → ℝ → ℝ} (U : RobinTimeJet2 P.dom u),
      ContinuousOn (uncurry u) (P.dom.closed ×ˢ univ) →
      ∃ V : RobinTimeJet2 P.dom (fun x t => F x t (u x t)), ∀ x ∈ P.dom.closed, ∀ t,
        |liouvilleWeight P x * V.dt x t| ≤ (Λ - liouvilleCorrection P x) * (C + q * |liouvilleWeight P x * U.dt x t|) ∧
        |liouvilleWeight P x * V.dtt x t| ≤ (Λ - liouvilleCorrection P x) *
          (C * (1 + |liouvilleWeight P x * U.dt x t|)^2 + q * |liouvilleWeight P x * U.dtt x t|)) :
    ∃ (u : ℝ → ℝ → ℝ) (U : ParabolicC21PeriodicOn P.dom T u),
      (∀ t, (toLiouvilleRobin P).bcLeft.evalLeft (u P.dom.a t) (U.ux P.dom.a t) t = 0) ∧
      (∀ t, (toLiouvilleRobin P).bcRight.evalRight (u P.dom.b t) (U.ux P.dom.b t) t = 0) ∧
      ∀ x ∈ P.dom.closed, ∀ t, U.ut x t - P.nu*U.uxx x t + Λ*u x t = F x t (u x t) := by
  let Q := toLiouvilleRobin P
  let D := P.dom
  let W := liouvilleWeight P
  let c := fun x => Λ - liouvilleCorrection P x
  have hw (x : ℝ) : 0 < W x := liouvilleWeight_pos P x
  have hai : ∀ x ∈ D.interior, 0 < c x := fun x hx => hc x (Ioo_subset_Icc_self hx)
  have solve {f : ℝ → ℝ → ℝ} := robinSolveStep_exists (D := D) (L := Q.bcLeft) (R := Q.bcRight)
    hL' hR' P.hnu hΛ hT (gL.div_const (W D.a)) (gR.div_const (W D.b))
    (fun t => congrArg (· / W D.a) (pL t)) (fun t => congrArg (· / W D.b) (pR t)) (f := f)
  let S := (f : ℝ → ℝ → ℝ) × RobinSolveStep D Q.bcLeft Q.bcRight P.nu Λ T f
  let Z₀ : S := ⟨fun _ _ => 0, Classical.choice (solve continuousOn_const (fun _ _ _ => rfl)
    ⟨fun _ _ => 0, fun _ _ => 0, continuousOn_const, continuousOn_const,
      fun _ _ t => hasDerivAt_const t _, fun _ _ t => hasDerivAt_const t _⟩)⟩
  let V (s : S) := Classical.choose (hjets s.2.timeJet s.2.jet.continuous)
  let step (s : S) : S := ⟨fun x t => F x t (s.2.u x t), Classical.choice
    (solve (hF s.2.jet.continuous) (fun x hx t => by rw [s.2.jet.periodic x hx t]; exact hp x _ t) (V s))⟩
  let seq : ℕ → S := fun n => step^[n] Z₀
  let z (n : ℕ) := (seq n).2.u
  let J (n : ℕ) := (seq n).2.jet
  let tt (n : ℕ) := (seq n).2.tt
  have hseq (n : ℕ) : seq (n+1) = step (seq n) := Function.iterate_succ_apply' step n _
  have hE (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      (J n).ut x t - P.nu*(J n).uxx x t + Λ*z n x t = (seq n).1 x t := (seq n).2.equation x hx t
  have hZ (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      (J (n+1)).ut x t - P.nu*(J (n+1)).uxx x t + Λ*z (n+1) x t = F x t (z n x t) := by
    rw [hE (n+1) x hx t, hseq]
  let Y (n : ℕ) := classicalMul (J n) hW
  have hY (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      (Y n).ut x t - P.nu*(Y n).uxx x t + P.drift x*(Y n).ux x t+c x*(W x*z n x t) =
        W x * (seq n).1 x t := by
    dsimp [Y, classicalMul]
    rw [(liouvilleWeight_hasDerivAt hb.continuous x).deriv,
      show deriv W = (fun y => W y * liouvilleSlope P y) from funext fun y => (liouvilleWeight_hasDerivAt hb.continuous y).deriv,
      (liouvilleWeight_second_hasDerivAt hb x).deriv]
    have he := hE n x hx t
    dsimp [c, liouvilleSlope, liouvilleCorrection]
    field_simp [P.hnu.ne']
    linear_combination 16 * P.nu * W x * he
  have hyL (n : ℕ) (t : ℝ) : P.bcLeft.evalLeft (W D.a*z n D.a t) ((Y n).ux D.a t) t = 0 := by
    change P.bcLeft.evalLeft _ (deriv W D.a*z n D.a t+ W D.a*(J n).ux D.a t) t = 0
    rw [(liouvilleWeight_hasDerivAt hb.continuous _).deriv,
      show W D.a * liouvilleSlope P D.a * z n D.a t + W D.a * (J n).ux D.a t =
        W D.a * ((J n).ux D.a t + liouvilleSlope P D.a * z n D.a t) by ring,
      (liouville_robin_boundary_eq P t _ _ 0 0).1, (seq n).2.left t, mul_zero]
  have hyR (n : ℕ) (t : ℝ) : P.bcRight.evalRight (W D.b*z n D.b t) ((Y n).ux D.b t) t = 0 := by
    change P.bcRight.evalRight _ (deriv W D.b*z n D.b t+ W D.b*(J n).ux D.b t) t = 0
    rw [(liouvilleWeight_hasDerivAt hb.continuous _).deriv,
      show W D.b * liouvilleSlope P D.b * z n D.b t + W D.b * (J n).ux D.b t =
        W D.b * ((J n).ux D.b t + liouvilleSlope P D.b * z n D.b t) by ring,
      (liouville_robin_boundary_eq P t 0 0 _ _).2, (seq n).2.right t, mul_zero]
  have hdiff (n m : ℕ) :
      let U := robinSubJet (Y n) (Y m)
      (∀ t, P.bcLeft.alpha * (W D.a*z n D.a t - W D.a*z m D.a t) - P.bcLeft.beta*U.ux D.a t = 0) ∧
      (∀ t, P.bcRight.alpha * (W D.b*z n D.b t - W D.b*z m D.b t) + P.bcRight.beta*U.ux D.b t = 0) ∧
      (∀ x ∈ D.interior, ∀ t, U.ut x t - P.nu*U.uxx x t + P.drift x*U.ux x t +
        c x*(W x*z n x t - W x*z m x t) = W x*((seq n).1 x t - (seq m).1 x t)) := by
    refine ⟨fun t => ?_, fun t => ?_, fun x hx t => ?_⟩
    · dsimp [robinSubJet]; unfold BoundaryOp1D.evalLeft at hyL
      linear_combination hyL n t - hyL m t
    · dsimp [robinSubJet]; unfold BoundaryOp1D.evalRight at hyR
      linear_combination hyR n t - hyR m t
    · dsimp [robinSubJet]
      linear_combination hY n x (Ioo_subset_Icc_self hx) t - hY m x (Ioo_subset_Icc_self hx) t
  obtain ⟨A, hA, hA'⟩ := periodic_strip_bound hT (robinSubJet (Y 1) (Y 0)).continuous (robinSubJet (Y 1) (Y 0)).periodic
  have hG (n : ℕ) : ∀ x ∈ D.closed, ∀ t,
      |W x*z (n+1) x t - W x*z n x t| ≤ q^n * A := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using hA'
    | succ n ih =>
      obtain ⟨hleft,hright,hpde⟩ := hdiff (n+2) (n+1)
      apply robinVariable_abs_le P.drift c P.hnu hai hT hL hR (robinSubJet (Y (n+2)) (Y (n+1))) hleft hright hpde _
        (mul_nonneg (pow_nonneg hq _) hA)
      intro x hx t
      have hf (k : ℕ) : (seq (k+1)).1 x t = F x t (z k x t) := by rw [hseq]
      rw [hf (n+1), hf n]
      calc
        _ ≤ W x * (c x*q*|z (n+1) x t-z n x t|) := by
          rw [abs_mul, abs_of_pos (hw x)]
          exact mul_le_mul_of_nonneg_left (hcontract x (Ioo_subset_Icc_self hx) t _ _) (hw x).le
        _ = c x*q*|W x*z (n+1) x t-W x*z n x t| := by rw [← mul_sub, abs_mul, abs_of_pos (hw x)]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (ih x (Ioo_subset_Icc_self hx) t) (mul_nonneg (hai x hx).le hq)).trans_eq (by rw [pow_succ]; ring)
  have hp₁ (x : ℝ) (hx : x ∈ D.closed) := periodic_of_time_derivative ((Y 0).periodic x hx) ((Y 0).time x hx)
  have hdtt (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :
      HasDerivAt ((Y n).ut x) (W x*tt n x t) t := ((seq n).2.deriv_tt x hx t).const_mul _
  obtain ⟨B₁,hB₁,hB₁'⟩ := periodic_strip_bound hT (Y 0).continuous_ut hp₁
  obtain ⟨B₂,hB₂,hB₂'⟩ := periodic_strip_bound (f := fun x t => W x*tt 0 x t) hT
    ((hW.continuous.comp continuous_fst).continuousOn.mul (seq 0).2.continuous_tt)
    (fun x hx => periodic_of_time_derivative (hp₁ x hx) (hdtt 0 x hx))
  let A₁ := (C+B₁)/(1-q)
  let A₂ := (C*(1+A₁)^2+B₂)/(1-q)
  have ha₁ : 0 ≤ A₁ := div_nonneg (add_nonneg hC hB₁) (sub_nonneg.mpr hq'.le)
  have ha₂ : 0 ≤ A₂ := div_nonneg (add_nonneg (mul_nonneg hC (sq_nonneg _)) hB₂) (sub_nonneg.mpr hq'.le)
  have he₁ : C+q*A₁+B₁ = A₁ := by dsimp [A₁]; field_simp [(sub_pos.mpr hq').ne']; ring
  have he₂ : C*(1+A₁)^2+q*A₂+B₂ = A₂ := by dsimp only [A₂]; field_simp [(sub_pos.mpr hq').ne']; ring
  have htime (n : ℕ) : ∀ x ∈ D.closed, ∀ t,
      |(Y n).ut x t| ≤ A₁ ∧ |W x*tt n x t| ≤ A₂ := by
    induction n with
    | zero =>
      intro x hx t
      exact ⟨(hB₁' x hx t).trans (by linarith [mul_nonneg hq ha₁]),
        (hB₂' x hx t).trans (by linarith [mul_nonneg hq ha₂, mul_nonneg hC (sq_nonneg (1+A₁))])⟩
    | succ n ih =>
      let v := V (seq n)
      let H := robinSubJet (Y (n+1)) (Y 0)
      obtain ⟨hleft,hright,hEq⟩ := hdiff (n+1) 0
      have he (x : ℝ) (hx : x ∈ D.interior) (t : ℝ) :
          H.ut x t-P.nu*H.uxx x t+P.drift x*H.ux x t+c x*(W x*z (n+1) x t-W x*z 0 x t) =
          W x*F x t (z n x t) := by
        rw [hEq x hx t, hseq]
        exact congrArg (W x * ·) (sub_zero _)
      have hd₁ (x : ℝ) (hx : x ∈ D.interior) (t : ℝ) := (v.deriv1 x (Ioo_subset_Icc_self hx) t).const_mul (W x)
      have hd₂ (x : ℝ) (hx : x ∈ D.interior) (t : ℝ) := (v.deriv2 x (Ioo_subset_Icc_self hx) t).const_mul (W x)
      have hg (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) :=
        Classical.choose_spec (hjets (seq n).2.timeJet (seq n).2.jet.continuous) x hx t
      have h₁ (x : ℝ) (hx : x ∈ D.interior) (t : ℝ) : |W x*v.dt x t| ≤ c x*(C+q*A₁) := by
        have hx' := Ioo_subset_Icc_self hx
        exact (hg x hx' t).1.trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left (ih x hx' t).1 hq) C) (hai x hx).le)
      have h₂ (x : ℝ) (hx : x ∈ D.interior) (t : ℝ) : |W x*v.dtt x t| ≤ c x*(C*(1+A₁)^2+q*A₂) := by
        have hx' := Ioo_subset_Icc_self hx
        exact (hg x hx' t).2.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (add_le_add_right (ih x hx' t).1 1) 2) hC) (mul_le_mul_of_nonneg_left (ih x hx' t).2 hq)) (hai x hx).le)
      have ht₁ := robinVariable_time_abs_le P.drift c P.hnu hai hT hL hR H hleft hright he hd₁ h₁
        (add_nonneg hC (mul_nonneg hq ha₁))
      have ht₂ := robinVariable_time2_abs_le P.drift c P.hnu hai hT hL hR H hleft hright he hd₁ hd₂
        (fun x hx t => (hdtt (n+1) x hx t).sub (hdtt 0 x hx t)) h₂ (by positivity)
      intro x hx t
      constructor
      · calc
          |(Y (n+1)).ut x t| = |H.ut x t + (Y 0).ut x t| := by dsimp [H,robinSubJet]; congr 1; ring
          _ ≤ A₁ := (abs_add_le ..).trans ((add_le_add (ht₁ x hx t) (hB₁' x hx t)).trans_eq he₁)
      · calc
          |W x*tt (n+1) x t| = |W x*tt (n+1) x t-W x*tt 0 x t+W x*tt 0 x t| := by congr 1; ring
          _ ≤ A₂ := (abs_add_le ..).trans ((add_le_add (ht₂ x hx t) (hB₂' x hx t)).trans_eq he₂)
  have cancel (x v : ℝ) : |v| = (W x)⁻¹ * |W x*v| := by rw [abs_mul, abs_of_pos (hw x), ← mul_assoc, inv_mul_cancel₀ (hw x).ne', one_mul]
  have hI₀ : 0 ≤ I := (inv_nonneg.mpr (hw D.a).le).trans (hI D.a ⟨le_rfl, D.hab.le⟩)
  apply robinIterationLimit (A := I*A) (B := I*A₂) P.hnu hΛ.le hK hq hq' J tt (fun n => (seq n).2.deriv_tt) hZ hlip _ _
    (fun n => (seq n).2.left) (fun n => (seq n).2.right)
  · intro n x hx t
    rw [cancel x, mul_sub]
    exact (mul_le_mul (hI x hx) (hG n x hx t) (abs_nonneg _) hI₀).trans_eq (by ring)
  · intro n x hx t
    rw [cancel x]
    exact mul_le_mul (hI x hx) (htime n x hx t).2 (abs_nonneg _) hI₀

private def robinScaleTime {D : Domain1D} {u : ℝ → ℝ → ℝ} (U : RobinTimeJet2 D u)
    {w : ℝ → ℝ} (hw : Continuous w) : RobinTimeJet2 D (fun x t => w x*u x t) where
  dt x t := w x*U.dt x t
  dtt x t := w x*U.dtt x t
  continuous_dt := (hw.comp continuous_fst).continuousOn.mul U.continuous_dt
  continuous_dtt := (hw.comp continuous_fst).continuousOn.mul U.continuous_dtt
  deriv1 x hx t := (U.deriv1 x hx t).const_mul _
  deriv2 x hx t := (U.deriv2 x hx t).const_mul _

private def robinForcing {r : ℝ → ℝ → ℝ → ℝ} (r₀ M : ℝ) (c : ℝ → ℝ) (x t v : ℝ) :=
  c x * v - truncatedReaction r r₀ M x t v

private theorem robinForcing_slope {r : ℝ → ℝ → ℝ → ℝ} {M r₀ L : ℝ} {c : ℝ → ℝ} {x t : ℝ}
    (hM : 0 ≤ M) (hc : L ≤ c x)
    (hs : ∀ v ∈ Icc (-(M+1/2)) (M+1/2), ∃ d ∈ Icc r₀ L, HasDerivAt (r x t) d v)
    (v : ℝ) : ∃ d ∈ Icc 0 (c x-r₀), HasDerivAt (robinForcing (r := r) r₀ M c x t) d v := by
  obtain ⟨d,hdr,hder⟩ := truncatedReaction_hasDerivAt hM hs v
  exact ⟨c x-d, ⟨sub_nonneg.mpr (hdr.2.trans hc), sub_le_sub_left hdr.1 _⟩,
    by
      have H := ((hasDerivAt_id v).const_mul (c x)).sub hder
      rw [mul_one] at H
      exact H⟩

private theorem robinForcing_lipschitz {r : ℝ → ℝ → ℝ → ℝ} {M r₀ L : ℝ} {c : ℝ → ℝ} {x t : ℝ}
    (hM : 0 ≤ M) (hc : L ≤ c x)
    (hs : ∀ v ∈ Icc (-(M+1/2)) (M+1/2), ∃ d ∈ Icc r₀ L, HasDerivAt (r x t) d v)
    (u v : ℝ) : |robinForcing (r := r) r₀ M c x t u - robinForcing (r := r) r₀ M c x t v| ≤
      (c x-r₀)*|u-v| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := deriv (robinForcing (r := r) r₀ M c x t)) _ _ (mem_univ v) (mem_univ u)
  · intro z _
    obtain ⟨_,_,hd⟩ := robinForcing_slope hM hc hs z
    exact hd.hasDerivWithinAt.congr_deriv hd.deriv.symm
  · intro z _
    obtain ⟨d,hdb,hd⟩ := robinForcing_slope hM hc hs z
    rw [hd.deriv, Real.norm_eq_abs, abs_of_nonneg hdb.1]
    exact hdb.2

private theorem robinForcing_time_jet {D : Domain1D} {r : ℝ → ℝ → ℝ → ℝ} {M r₀ L T : ℝ}
    {c : ℝ → ℝ} (hM : 0 ≤ M) (hT : 0 < T) (hc : Continuous c)
    (hr : ContDiff ℝ 4 (fun p : RobinStatePoint => r p.1.1 p.1.2 p.2))
    (hp : ∀ x v, Periodic (fun t => r x t v) T)
    (hcL : ∀ x ∈ D.closed, L ≤ c x)
    (hs : ∀ x ∈ D.closed, ∀ t v, v ∈ Icc (-(M+1/2)) (M+1/2) →
      ∃ d ∈ Icc r₀ L, HasDerivAt (r x t) d v) :
    ∃ C ≥ 0, ∀ {u : ℝ → ℝ → ℝ} (U : RobinTimeJet2 D u),
      ContinuousOn (uncurry u) (D.closed ×ˢ univ) →
      ∃ J : RobinTimeJet2 D (fun x t => robinForcing (r := r) r₀ M c x t (u x t)),
        ∀ x ∈ D.closed, ∀ t,
        |J.dt x t| ≤ C + (c x-r₀)*|U.dt x t| ∧
        |J.dtt x t| ≤ C*(1+|U.dt x t|)^2 + (c x-r₀)*|U.dtt x t| := by
  let G := fun p : RobinStatePoint => truncatedReaction r r₀ M p.1.1 p.1.2 p.2 - r₀*p.2
  have hG : ContDiff ℝ 2 G := (truncation_parts_smooth r₀ M hr).1.of_le (by decide)
  obtain ⟨C₁,hC₁,hB₁⟩ := truncatedReaction_sub_linear_derivative_bound (D := D) (r₀ := r₀) hM hT hr hp (j := 1) (by decide)
  obtain ⟨C₂,hC₂,hB₂⟩ := truncatedReaction_sub_linear_derivative_bound (D := D) (r₀ := r₀) hM hT hr hp (j := 2) (by decide)
  let C := C₁+C₂
  refine ⟨C, add_nonneg hC₁ hC₂, fun {u} U hu => ?_⟩
  let V := robinPath U G hG hu
  let S := robinScaleTime U (w := fun x => c x-r₀) (hc.sub continuous_const)
  let J : RobinTimeJet2 D (fun x t => robinForcing (r := r) r₀ M c x t (u x t)) := {
    dt x t := S.dt x t - V.dt x t
    dtt x t := S.dtt x t - V.dtt x t
    continuous_dt := S.continuous_dt.sub V.continuous_dt
    continuous_dtt := S.continuous_dtt.sub V.continuous_dtt
    deriv1 x hx t := by
      apply ((S.deriv1 x hx t).sub (V.deriv1 x hx t)).congr_of_eventuallyEq
      exact Eventually.of_forall fun s => by dsimp [G,robinForcing]; ring
    deriv2 x hx t := (S.deriv2 x hx t).sub (V.deriv2 x hx t) }
  refine ⟨J, fun x hx t => ?_⟩
  let d := fderiv ℝ G ((x,t),u x t)
  let e : RobinStatePoint := ((0,1),U.dt x t)
  let a := fderiv ℝ (fderiv ℝ G) ((x,t),u x t) e e
  let k := (c x-r₀) - d ((0,0),1)
  have split (t' v : ℝ) : d ((0,t'),v) = d ((0,t'),0) + v*d ((0,0),1) := by
    have hl : d ((0,0),v) = v * d ((0,0),1) := by
      change d ((0,0),v) = v • d ((0,0),1)
      rw [← map_smul]
      congr 1
      simp
    rw [← hl, ← map_add]
    simp
  have hk : 0 ≤ k ∧ k ≤ c x-r₀ := by
    obtain ⟨m,hm,hd⟩ := robinForcing_slope hM (hcL x hx) (hs x hx t) (u x t)
    have he : HasDerivAt (fun v => (c x-r₀)*v-G ((x,t),v)) k (u x t) := by
      have hh := ((hasDerivAt_const (u x t) (x,t)).prodMk (hasDerivAt_id (u x t)))
      have h := (hG.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt (u x t) hh
      have H := ((hasDerivAt_id (u x t)).const_mul (c x-r₀)).sub h
      rw [mul_one] at H
      exact H
    have H := (he.congr_of_eventuallyEq (Eventually.of_forall fun v => by dsimp [G,robinForcing]; ring)).unique hd
    exact H ▸ hm
  have bound₁ : |d ((0,1),0)| ≤ C := by
    have H := hB₁ x hx t (u x t)
    rw [norm_iteratedFDeriv_one] at H
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    change ‖d‖ * ‖(((0,1),0) : RobinStatePoint)‖ ≤ C
    simpa [C, Prod.norm_def, Real.norm_eq_abs] using H.trans (le_add_of_nonneg_right hC₂)
  have bound₂ : |a| ≤ C*(1+|U.dt x t|)^2 := by
    have H := (iteratedFDeriv ℝ 2 G ((x,t),u x t)).le_opNorm (fun _ => e)
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two, ← pow_two] at H
    have he : ‖e‖ ≤ 1+|U.dt x t| := by
      simp only [e, Prod.norm_def, norm_zero, norm_one, Real.norm_eq_abs, zero_le_one, max_eq_right, max_le_iff]
      exact ⟨by linarith [abs_nonneg (U.dt x t)], by linarith⟩
    rw [← Real.norm_eq_abs]
    exact H.trans (mul_le_mul ((hB₂ x hx t (u x t)).trans (le_add_of_nonneg_left hC₁))
      (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _) (add_nonneg hC₁ hC₂))
  have h1 : J.dt x t = k*U.dt x t - d ((0,1),0) := by
    change (c x-r₀)*U.dt x t-d ((0,1),U.dt x t) = _
    rw [split]; dsimp [k]; ring
  have h2 : J.dtt x t = k*U.dtt x t - a := by
    change (c x-r₀)*U.dtt x t-(a+d ((0,0),U.dtt x t)) = _
    rw [split, show d ((0,0),0) = 0 from map_zero d]
    dsimp [k]; ring
  constructor
  · rw [h1]
    exact (abs_sub ..).trans ((add_le_add (by rw [abs_mul, abs_of_nonneg hk.1]; exact mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _)) bound₁).trans_eq (add_comm ..))
  · rw [h2]
    exact (abs_sub ..).trans ((add_le_add (by rw [abs_mul, abs_of_nonneg hk.1]; exact mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _)) bound₂).trans_eq (add_comm ..))

/-- The reaction minus source is the zeroth order term; only this difference needs
joint smoothness and time periodicity. The two boundary data are independent. -/
structure PeriodicRobinData (P : Parabolic1DProblem) (T : ℝ) : Prop where
  bulk_smooth : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => P.reaction p.1.1 p.1.2 p.2 - P.source p.1.1 p.1.2)
  bulk_periodic : ∀ x v, Periodic (fun t => P.reaction x t v - P.source x t) T
  left_smooth : ContDiff ℝ 3 P.bcLeft.g
  right_smooth : ContDiff ℝ 3 P.bcRight.g
  left_periodic : Periodic P.bcLeft.g T
  right_periodic : Periodic P.bcRight.g T

/-- Lower and upper residual inequalities at all interior points and both walls. -/
def PeriodicRobinBarriers (P : Parabolic1DProblem) (T : ℝ) (α β : ℝ → ℝ → ℝ) : Prop :=
  ∃ (L : WeakParabolicPeriodicOn P.dom T α) (H : WeakParabolicPeriodicOn P.dom T β),
    L.ResidualLE (P := P) 0 ∧
    (∀ x ∈ P.dom.interior, ∀ t, 0 ≤ P.stdResidual x t (β x t) (H.ut x t) (H.ux x t) (H.uxx x t)) ∧
    (∀ t, P.bcLeft.evalLeft (α P.dom.a t) (L.ux P.dom.a t) t ≤ 0 ∧
      0 ≤ P.bcLeft.evalLeft (β P.dom.a t) (H.ux P.dom.a t) t) ∧
    ∀ t, P.bcRight.evalRight (α P.dom.b t) (L.ux P.dom.b t) t ≤ 0 ∧
      0 ≤ P.bcRight.evalRight (β P.dom.b t) (H.ux P.dom.b t) t

private theorem robinCorrection_cont {P : Parabolic1DProblem} (hb : ContDiff ℝ 1 P.drift) :
    Continuous (liouvilleCorrection P) := (hb.continuous.pow 2 |>.div_const _).sub
      ((hb.deriv' : ContDiff ℝ 0 (deriv P.drift)).continuous.div_const _)

private theorem robinWeight_smooth {P : Parabolic1DProblem} (hb : ContDiff ℝ 1 P.drift) :
    ContDiff ℝ 2 (liouvilleWeight P) := by
  have hp : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (liouvillePotential P) := by
    have H := liouvillePotential_hasDerivAt hb.continuous
    refine contDiff_succ_iff_deriv.mpr ⟨fun x => (H x).differentiableAt, fun h => by norm_num at h, ?_⟩
    rw [show deriv (liouvillePotential P) = liouvilleSlope P from funext fun x => (H x).deriv]
    exact hb.div_const _
  exact hp.exp

/-- Classical periodic Robin existence, enclosure, and band uniqueness for prescribed
spatial drift. The two wall tests are in the original and the conjugated coordinates;
reaction slopes are tested only in the original coordinates. -/
theorem parabolic_periodic_robin_exists_unique {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (hT : 0 < T) (A : PeriodicRobinData P T) (hb : ContDiff ℝ 1 P.drift)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hl' : 0 < (toLiouvilleRobin P).bcLeft.alpha)
    (hr' : 0 < (toLiouvilleRobin P).bcRight.alpha)
    (hbar : PeriodicRobinBarriers P T α β) (hbox : PeriodicDirichletSampling P α β) :
    PeriodicDirichletExistence P T α β := by
  obtain ⟨L, H, hL, hH, hLb, hRb⟩ := hbar
  obtain ⟨M, r₀, Λ₀, hr₀, hbox, hsl⟩ := hbox
  let D := P.dom
  let W := liouvilleWeight P
  let Q := toLiouvilleRobin P
  let P₀ := { P with reaction := fun x t v => P.reaction x t v - P.source x t, source := fun _ _ => 0 }
  let r := P₀.reaction
  have ha : D.a ∈ D.closed := ⟨le_rfl, D.hab.le⟩
  have hM : 0 ≤ M := by
    have H := (hbox D.a ha 0).1
    linarith [H.1,H.2]
  have hM' : (0 : ℝ) ∈ Icc (-(M+1/2)) (M+1/2) := ⟨by linarith, by linarith⟩
  obtain ⟨_,hΛ₀,_⟩ := hsl D.a ha 0 0 hM'
  have hΛ₀' := hΛ₀.1.trans hΛ₀.2
  have hW := robinWeight_smooth hb
  have hw (x : ℝ) : 0 < W x := liouvilleWeight_pos P x
  have hi : Continuous (fun x => (W x)⁻¹) := hW.continuous.inv₀ (fun x => (hw x).ne')
  obtain ⟨I,hI⟩ := (isCompact_Icc : IsCompact D.closed).exists_bound_of_continuousOn hi.continuousOn
  have hI' (x : ℝ) (hx : x ∈ D.closed) : (W x)⁻¹ ≤ I := by
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw x))] using hI x hx
  have hco := robinCorrection_cont hb
  obtain ⟨E,hE⟩ := (isCompact_Icc : IsCompact D.closed).exists_bound_of_continuousOn hco.continuousOn
  have hE₀ := (norm_nonneg _).trans (hE D.a ha)
  let Λ := Λ₀ + E + 1
  let c (x : ℝ) := Λ - liouvilleCorrection P x
  let K := Λ + E
  let q := 1-r₀/K
  have hΛ : 0 < Λ := by dsimp [Λ]; linarith
  have hK : 0 < K := by dsimp [K]; linarith
  have hc : Continuous c := continuous_const.sub hco
  have hClo (x : ℝ) (hx : x ∈ D.closed) : Λ₀ ≤ c x := by
    have := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hE x hx)).2
    dsimp [c,Λ]; linarith
  have hChi (x : ℝ) (hx : x ∈ D.closed) : c x ≤ K := by
    have := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hE x hx)).1
    dsimp [c,K]; linarith
  have hcpos (x : ℝ) (hx : x ∈ D.closed) : 0 < c x := hr₀.trans_le (hΛ₀'.trans (hClo x hx))
  have hq : 0 ≤ q := by
    dsimp [q]
    have := hΛ₀'.trans ((hClo D.a ha).trans (hChi D.a ha))
    exact sub_nonneg.mpr ((div_le_iff₀ hK).mpr (by simpa using this))
  have hq' : q < 1 := by dsimp [q]; linarith [div_pos hr₀ hK]
  have hbudget (x : ℝ) (hx : x ∈ D.closed) : c x-r₀ ≤ c x*q := by
    dsimp [q]
    have H : c x*(r₀/K) ≤ r₀ := ((mul_le_mul_of_nonneg_right (hChi x hx) (div_nonneg hr₀.le hK.le))).trans_eq (by field_simp)
    linarith [mul_sub (c x) 1 (r₀/K)]
  have hsl' (x : ℝ) (hx : x ∈ D.closed) (t v : ℝ) (hv : v ∈ Icc (-(M+1/2)) (M+1/2)) :
      ∃ d ∈ Icc r₀ Λ₀, HasDerivAt (r x t) d v := by
    obtain ⟨d,hd,he⟩ := hsl x hx t v hv
    exact ⟨d,hd, he.sub_const _⟩
  let f := robinForcing (r := r) r₀ M c
  let F (x t v : ℝ) := (W x)⁻¹ * f x t (W x*v)
  have hfs : ContDiff ℝ 4 (fun p : RobinStatePoint => r p.1.1 p.1.2 p.2) := A.bulk_smooth
  have hfp : ∀ x v, Periodic (fun t => r x t v) T := A.bulk_periodic
  have hft := (truncation_parts_smooth r₀ M hfs).2.continuous
  have hF {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (uncurry u) (D.closed ×ˢ univ)) :
      ContinuousOn (uncurry (fun x t => F x t (u x t))) (D.closed ×ˢ univ) := by
    have hw' := (hW.continuous.comp continuous_fst).continuousOn.mul hu
    exact ((hi.comp continuous_fst).continuousOn).mul
      ((((hc.comp continuous_fst).continuousOn).mul hw').sub
      (hft.comp_continuousOn (continuousOn_id.prodMk hw')))
  have hFp (x v : ℝ) : Periodic (fun t => F x t v) T := fun t =>
    congrArg (fun z => (W x)⁻¹ * (c x*(W x*v)-z)) (truncatedReaction_periodic hfp r₀ M x (W x*v) t)
  have hFl (x : ℝ) (hx : x ∈ D.closed) (t u v : ℝ) : |F x t u-F x t v| ≤ (c x-r₀)*|u-v| := by
    dsimp only [F]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (hw x))]
    have H := robinForcing_lipschitz hM (hClo x hx) (hsl' x hx t) (W x*u) (W x*v)
    rw [← mul_sub, abs_mul, abs_of_pos (hw x)] at H
    exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (hw x).le)).trans_eq (by field_simp [(hw x).ne'])
  obtain ⟨C,hC,hjet⟩ := robinForcing_time_jet (c := c) hM hT hc hfs hfp hClo hsl'
  let B := C/r₀
  have hB := div_nonneg hC hr₀.le
  have hBC (x : ℝ) (hx : x ∈ D.closed) : C ≤ c x*B := by
    calc
      C = r₀ * B := by dsimp [B]; field_simp
      _ ≤ c x*B := mul_le_mul_of_nonneg_right (hΛ₀'.trans (hClo x hx)) hB
  have hJ {u : ℝ → ℝ → ℝ} (U : RobinTimeJet2 D u) (hu : ContinuousOn (uncurry u) (D.closed ×ˢ univ)) :
      ∃ V : RobinTimeJet2 D (fun x t => F x t (u x t)), ∀ x ∈ D.closed, ∀ t,
        |W x*V.dt x t| ≤ c x*(B+q*|W x*U.dt x t|) ∧
        |W x*V.dtt x t| ≤ c x*(B*(1+|W x*U.dt x t|)^2+q*|W x*U.dtt x t|) := by
    let Y := robinScaleTime U hW.continuous
    obtain ⟨J,hJ⟩ := hjet Y ((hW.continuous.comp continuous_fst).continuousOn.mul hu)
    let V := robinScaleTime J hi
    refine ⟨V,fun x hx t => ?_⟩
    have hwV (v : ℝ) : W x * ((W x)⁻¹ * v) = v := by rw [← mul_assoc, mul_inv_cancel₀ (hw x).ne', one_mul]
    have e₁ : W x*V.dt x t = J.dt x t := hwV _
    have e₂ : W x*V.dtt x t = J.dtt x t := hwV _
    rw [e₁,e₂]
    change |J.dt x t| ≤ c x*(B+q*|Y.dt x t|) ∧
      |J.dtt x t| ≤ c x*(B*(1+|Y.dt x t|)^2+q*|Y.dtt x t|)
    constructor
    · exact (hJ x hx t).1.trans ((add_le_add (hBC x hx)
        (mul_le_mul_of_nonneg_right (hbudget x hx) (abs_nonneg _))).trans_eq (by ring))
    · exact (hJ x hx t).2.trans ((add_le_add (mul_le_mul_of_nonneg_right (hBC x hx) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (hbudget x hx) (abs_nonneg _))).trans_eq (by ring))
  have hd := hb.differentiable (by decide)
  obtain ⟨v,V,hVl,hVr,hV⟩ := robinSolveIteration (P := P) (I := I) hΛ hT hq hq' hB hK.le
    hl hr ⟨hl',hl.2⟩ ⟨hr',hr.2⟩ A.left_smooth A.right_smooth A.left_periodic A.right_periodic hd hW hcpos hI'
    hF hFp (fun x hx t u v => (hFl x hx t u v).trans
      (mul_le_mul_of_nonneg_right (by linarith [hChi x hx]) (abs_nonneg _)))
    (fun x hx t u v => (hFl x hx t u v).trans (mul_le_mul_of_nonneg_right (hbudget x hx) (abs_nonneg _))) hJ
  let u (x t : ℝ) := W x*v x t
  let U := classicalMul V hW
  have he (x t : ℝ) : W x * F x t (v x t) = c x * u x t - truncatedReaction r r₀ M x t (u x t) := by
    dsimp [F,f,robinForcing,u]
    rw [← mul_assoc, mul_inv_cancel₀ (hw x).ne', one_mul]
  let P₁ := { P₀ with reaction := truncatedReaction r r₀ M }
  have hsol : IsClassicalPeriodicSolution P₁ T u := by
    refine ⟨U,fun x hx t => ?_,fun t => ?_,fun t => ?_⟩
    · have h := liouville_residual_eq P₁ x t (v x t) (V.ut x t) (V.ux x t) (V.uxx x t)
      change P₁.stdResidual x t (u x t) (W x*V.ut x t) (deriv W x*v x t+W x*V.ux x t)
        (deriv (deriv W) x*v x t+2*deriv W x*V.ux x t+W x*V.uxx x t) = 0
      rw [show deriv W = (fun y => W y*liouvilleSlope P y) from funext fun y => (liouvilleWeight_hasDerivAt hb.continuous y).deriv,
        (liouvilleWeight_second_hasDerivAt hd x).deriv]
      have h' := hV x (Ioo_subset_Icc_self hx) t
      have H := he x t
      have hR : P₁.toLiouvilleDirichlet.stdResidual x t (v x t) (V.ut x t) (V.ux x t) (V.uxx x t) = 0 := by
        change V.ut x t - P.nu*V.uxx x t + 0*V.ux x t +
          (liouvilleCorrection P x*v x t+truncatedReaction r r₀ M x t (u x t)/W x) - 0/W x = 0
        simp only [zero_mul, add_zero, zero_div, sub_zero]
        calc
          _ = F x t (v x t) - c x*v x t + truncatedReaction r r₀ M x t (u x t)/W x := by
            dsimp [c]; linarith
          _ = 0 := by
            apply (mul_left_cancel₀ (hw x).ne')
            rw [mul_zero, mul_add, mul_sub, H, mul_div_cancel₀ _ (hw x).ne']
            dsimp [u]; ring
      dsimp only at h
      rw [hR, mul_zero] at h
      change P₁.stdResidual x t (W x*v x t) (W x*V.ut x t)
        (W x*(V.ux x t+liouvilleSlope P x*v x t))
        (W x*(V.uxx x t+2*liouvilleSlope P x*V.ux x t+
          (liouvilleSlope P x^2+deriv P.drift x/(2*P.nu))*v x t)) = 0 at h
      convert h using 2 <;> ring
    · change P.bcLeft.evalLeft (W D.a*v D.a t) (deriv W D.a*v D.a t+W D.a*V.ux D.a t) t = 0
      rw [(liouvilleWeight_hasDerivAt hb.continuous _).deriv,
        show W D.a*liouvilleSlope P D.a*v D.a t+W D.a*V.ux D.a t =
          W D.a*(V.ux D.a t+liouvilleSlope P D.a*v D.a t) by ring,
        (liouville_robin_boundary_eq P t _ _ 0 0).1, hVl t, mul_zero]
    · change P.bcRight.evalRight (W D.b*v D.b t) (deriv W D.b*v D.b t+W D.b*V.ux D.b t) t = 0
      rw [(liouvilleWeight_hasDerivAt hb.continuous _).deriv,
        show W D.b*liouvilleSlope P D.b*v D.b t+W D.b*V.ux D.b t =
          W D.b*(V.ux D.b t+liouvilleSlope P D.b*v D.b t) by ring,
        (liouville_robin_boundary_eq P t 0 0 _ _).2, hVr t, mul_zero]
  have hres (x t z zt zx zxx : ℝ) : P₀.stdResidual x t z zt zx zxx = P.stdResidual x t z zt zx zxx := by
    dsimp [P₀,Parabolic1DProblem.stdResidual]; ring
  have hL₀ : L.ResidualLE (P := P₀) 0 := fun x hx t => (hres ..).trans_le (hL x hx t)
  have hH₀ (x : ℝ) (hx : x ∈ D.interior) (t : ℝ) : 0 ≤ P₀.stdResidual x t (β x t) (H.ut x t) (H.ux x t) (H.uxx x t) :=
    (hH x hx t).trans_eq (hres ..).symm
  obtain ⟨⟨U₀,hU₀,hUl,hUr⟩,hband,huniq⟩ := truncated_periodic_recover (P := P₀) hr₀ hT
    (fun x hx => hsl' x (Ioo_subset_Icc_self hx)) L H hL₀ hH₀ hl hr hLb hRb hbox hsol
  refine ⟨u, ⟨U₀, fun x hx t => (hres ..).symm.trans (hU₀ x hx t), hUl,hUr⟩,hband,fun w hw hwb => ?_⟩
  obtain ⟨J,hJ,hJl,hJr⟩ := hw
  exact huniq w ⟨J,fun x hx t => (hres ..).trans (hJ x hx t),hJl,hJr⟩ hwb

/-- The drift-free specialization requires only positivity of the original wall operators. -/
theorem parabolic_periodic_robin_nodrift_exists_unique {P : Parabolic1DProblem} {T : ℝ} {α β : ℝ → ℝ → ℝ}
    (hT : 0 < T) (h0 : P.drift = 0) (A : PeriodicRobinData P T)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hbar : PeriodicRobinBarriers P T α β) (hbox : PeriodicDirichletSampling P α β) :
    PeriodicDirichletExistence P T α β := by
  have hb : ContDiff ℝ 1 P.drift := h0 ▸ contDiff_const
  apply parabolic_periodic_robin_exists_unique hT A hb hl hr _ _ hbar hbox
  · simpa [toLiouvilleRobin, liouvilleSlope, h0] using hl.1
  · simpa [toLiouvilleRobin, liouvilleSlope, h0] using hr.1


end
end M8aRobinQL


namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter
open scoped Interval Topology

noncomputable section

def h2TimeWeight (T : ℝ) (n : ℤ) := 1 + ‖timeFrequency T n‖ ^ 2

private def h2TimeSpectrum (D : Domain1D) (T : ℝ) (f : ℤ → ℝ → ℂ) : Prop :=
  Summable (fun n => (h2TimeWeight T n * spaceL2 D (f n)) ^ 2)

private def h2TimeSpectrumNorm (D : Domain1D) (T : ℝ) (f : ℤ → ℝ → ℂ) : ℝ :=
  √(∑' n, (h2TimeWeight T n * spaceL2 D (f n)) ^ 2)

private theorem h2TimeWeight_pos (T : ℝ) (n : ℤ) : 0 < h2TimeWeight T n := by
  unfold h2TimeWeight
  positivity

private theorem h2TimeSpectrum_ω4 {D : Domain1D} {T : ℝ} {f : ℤ → ℝ → ℂ}
    (hf : h2TimeSpectrum D T f) :
    Summable (fun n => ‖timeFrequency T n‖ ^ 4 * (spaceL2 D (f n)) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hf
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (spaceL2_nonneg D (f n)))
    (mul_le_mul_of_nonneg_right (by unfold h2TimeWeight; linarith) (spaceL2_nonneg D (f n))) 2

private theorem h2ShiftLower {Λ T : ℝ} (n : ℤ) : Λ ≤ ‖spectralShift Λ T n‖ := by
  simpa only [spectralShift_re] using Complex.re_le_norm (spectralShift Λ T n)

private theorem robinMode_h2_l2 {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {f V Q : ℤ → ℝ → ℂ}
    (hf : ∀ n, Continuous (f n))
    (hv : ∀ n x, HasDerivAt (V n) (Q n x) x)
    (hq : ∀ n x, HasDerivAt (Q n) ((spectralShift Λ T n * V n x - f n x) / ν) x)
    (hl : ∀ n, modeLeft L (V n D.a) (Q n D.a) = 0)
    (hr : ∀ n, modeRight R (V n D.b) (Q n D.b) = 0) (n : ℤ) :
    spaceL2 D (V n) ≤ Λ⁻¹ * spaceL2 D (f n) ∧
      spaceL2 D (Q n) ≤ √(2 / (ν * Λ)) * spaceL2 D (f n) := by
  have hz : 0 < (spectralShift Λ T n).re := by rwa [spectralShift_re]
  have he := (robin_spatial_mode_energy_bounds D L R hL hR hν (spectralShift Λ T n)
    (hf n) (hv n) (hq n) (hl n) (hr n)).1
  have hvC : Continuous (V n) := continuous_iff_continuousAt.2 (fun x => (hv n x).continuousAt)
  have hei : (∫ x in D.a..D.b, (f n x * star (V n x)).re) =
      (∫ x in D.a..D.b, f n x * star (V n x)).re :=
    intervalIntegral.intervalIntegral_re (((hf n).mul hvC.star).intervalIntegrable _ _)
  rw [hei, ← spaceL2_sq, ← spaceL2_sq, spectralShift_re] at he
  have hC := spaceL2_cauchy D (hf n) hvC
  have hE := he.trans ((Complex.re_le_norm _).trans hC)
  have hV : 0 ≤ spaceL2 D (V n) := spaceL2_nonneg ..
  have hQ : 0 ≤ spaceL2 D (Q n) := spaceL2_nonneg ..
  have hF : 0 ≤ spaceL2 D (f n) := spaceL2_nonneg ..
  constructor
  · rw [← div_eq_inv_mul, le_div_iff₀ hΛ]
    rcases hV.eq_or_lt with h | h
    · simpa only [← h, zero_mul] using hF
    · apply (mul_le_mul_iff_right₀ h).mp
      nlinarith only [hE, mul_nonneg hν.le (sq_nonneg (spaceL2 D (Q n)))]
  · have H := (spaceL2_mode D L R hL hR hν hz (hf n) (hv n) (hq n) (hl n) (hr n)).2
    apply H.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hF)
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hν hΛ)
      (mul_le_mul_of_nonneg_left (h2ShiftLower n) hν.le)

private theorem robinMode_h2_gradient_t2 {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {f V Q : ℤ → ℝ → ℂ}
    (hf : ∀ n, Continuous (f n))
    (hv : ∀ n x, HasDerivAt (V n) (Q n x) x)
    (hq : ∀ n x, HasDerivAt (Q n) ((spectralShift Λ T n * V n x - f n x) / ν) x)
    (hl : ∀ n, modeLeft L (V n D.a) (Q n D.a) = 0)
    (hr : ∀ n, modeRight R (V n D.b) (Q n D.b) = 0)
    (hs : h2TimeSpectrum D T f) :
    let G := fun n => (spaceL2 D (spectrumT T (spectrumT T Q) n)) ^ 2
    Summable G ∧ (∑' n, G n) ≤ (√(2 / (ν * Λ))) ^ 2 *
      (∑' n, ‖timeFrequency T n‖ ^ 4 * (spaceL2 D (f n)) ^ 2) := by
  dsimp only
  let A (n : ℤ) := ‖timeFrequency T n‖ ^ 4 * (spaceL2 D (f n)) ^ 2
  let c := √(2 / (ν * Λ))
  have hA : Summable A := h2TimeSpectrum_ω4 hs
  have hbound n : (spaceL2 D (spectrumT T (spectrumT T Q) n)) ^ 2 ≤ c ^ 2 * A n := by
    have H := (robinMode_h2_l2 hL hR hν hΛ hf hv hq hl hr n).2
    have he : spectrumT T (spectrumT T Q) n = fun x => timeFrequency T n ^ 2 * Q n x := by
      funext x
      unfold spectrumT
      ring
    rw [he, spaceL2_const_mul, norm_pow, mul_pow]
    have hp := pow_le_pow_left₀ (spaceL2_nonneg D (Q n)) H 2
    rw [mul_pow] at hp
    refine (mul_le_mul_of_nonneg_left hp (sq_nonneg (‖timeFrequency T n‖ ^ 2))).trans_eq ?_
    dsimp only [A, c]
    ring
  have hsum := Summable.of_nonneg_of_le (fun n => sq_nonneg _) hbound (hA.mul_left (c ^ 2))
  refine ⟨hsum, ?_⟩
  rw [← tsum_mul_left]
  exact hsum.tsum_le_tsum hbound (hA.mul_left (c ^ 2))

def h2TimeEmbedWeight (T : ℝ) (n : ℤ) := (√(h2TimeWeight T n))⁻¹

private theorem h2TimeEmbedWeight_nonneg (T : ℝ) (n : ℤ) : 0 ≤ h2TimeEmbedWeight T n :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem h2TimeEmbedWeight_summable {T : ℝ} (hT : 0 < T) :
    Summable (fun n => (h2TimeEmbedWeight T n) ^ 2) := by
  apply (temporalPower_summable hT (p := 2) (by norm_num)).of_norm_bounded_eventually
  filter_upwards [eventually_timeFrequency_ge_one hT] with n hn
  have hw : 0 < ‖timeFrequency T n‖ := zero_lt_one.trans_le hn
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg hw.le, Real.rpow_two, h2TimeEmbedWeight,
    inv_pow, Real.sq_sqrt (h2TimeWeight_pos T n).le]
  exact inv_anti₀ (sq_pos_of_pos hw) (by unfold h2TimeWeight; linarith)

private theorem robinH2_series_bound {D : Domain1D} {T : ℝ} {f : ℤ → ℝ → ℂ}
    (hT : 0 < T) (hs : h2TimeSpectrum D T f) :
    let A n := (h2TimeWeight T n * spaceL2 D (f n)) * h2TimeEmbedWeight T n
    Summable A ∧ (∑' n, A n) ≤ h2TimeSpectrumNorm D T f * √(∑' n, (h2TimeEmbedWeight T n) ^ 2) := by
  let a n := h2TimeWeight T n * spaceL2 D (f n)
  let b := h2TimeEmbedWeight T
  have hA₀ n : 0 ≤ a n := mul_nonneg (h2TimeWeight_pos T n).le (spaceL2_nonneg D (f n))
  have hB₀ n : 0 ≤ b n := h2TimeEmbedWeight_nonneg T n
  have ha : Summable (fun n => a n ^ 2) := hs
  have hb : Summable (fun n => (b n) ^ 2) := h2TimeEmbedWeight_summable hT
  have h := Real.summable_mul_of_Lp_Lq_of_nonneg Real.HolderConjugate.two_two hA₀ hB₀
    (by simpa only [Real.rpow_two] using ha) (by simpa only [Real.rpow_two] using hb)
  refine ⟨h, h.tsum_le_of_sum_le (fun s => ?_)⟩
  apply (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (ha.sum_le_tsum s (fun n _ => sq_nonneg _)))
    (Real.sqrt_le_sqrt (hb.sum_le_tsum s (fun n _ => sq_nonneg _))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The factor on the two pointwise homogeneous Robin estimates when every mode shift is
bounded below by the real parameter `Λ`. -/
def robinH2_valueConst (D : Domain1D) (ν Λ : ℝ) : ℝ :=
  √((2 / Λ) ^ 2 / D.length + 2 * √(2 / (ν * Λ)) * (2 / Λ))

def robinH2_gradientConst (D : Domain1D) (ν Λ : ℝ) : ℝ :=
  √((√(2 / (ν * Λ))) ^ 2 / D.length + 2 * (3 / ν) * √(2 / (ν * Λ)))

private theorem robinH2_bounds {D : Domain1D} {ν Λ T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (f : ℤ → ℝ → ℂ) (n : ℤ) :
    spectrumValueBound D ν Λ T f n ≤ robinH2_valueConst D ν Λ * spaceL2 D (f n) ∧
      spectrumGradientBound D ν Λ T f n ≤ robinH2_gradientConst D ν Λ * spaceL2 D (f n) := by
  let F := spaceL2 D (f n)
  let r := ‖spectralShift Λ T n‖
  let a := 2 / Λ
  let b := √(2 / (ν * Λ))
  have hF : 0 ≤ F := spaceL2_nonneg ..
  have hr : Λ ≤ r := h2ShiftLower n
  have har : 2 * F / r ≤ a * F := by
    rw [mul_comm a F, ← mul_div_assoc, mul_comm F 2]
    exact div_le_div_of_nonneg_left (by positivity) hΛ hr
  have hbr : √(2 / (ν * r)) * F ≤ b * F :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hν hΛ)
        (mul_le_mul_of_nonneg_left hr hν.le))) hF
  have hapos : 0 ≤ 2 * F / r := div_nonneg (by positivity) (hΛ.le.trans hr)
  have hbpos : 0 ≤ √(2 / (ν * r)) * F := by positivity
  constructor
  · change √((2 * F / r) ^ 2 / D.length + 2 * (√(2 / (ν * r)) * F) * (2 * F / r)) ≤ _
    apply (Real.sqrt_le_sqrt (add_le_add
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hapos har 2) D.length_pos.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left hbr (by norm_num)) har hapos (by positivity)))).trans_eq
    rw [show (a * F) ^ 2 / D.length + 2 * (b * F) * (a * F) =
      (a ^ 2 / D.length + 2 * b * a) * F ^ 2 by ring, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hF]
    rfl
  · change √((√(2 / (ν * r)) * F) ^ 2 / D.length + 2 * (3 * F / ν) * (√(2 / (ν * r)) * F)) ≤ _
    apply (Real.sqrt_le_sqrt (add_le_add
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hbpos hbr 2) D.length_pos.le)
      (mul_le_mul_of_nonneg_left hbr (by positivity)))).trans_eq
    rw [show (b * F) ^ 2 / D.length + 2 * (3 * F / ν) * (b * F) =
      (b ^ 2 / D.length + 2 * (3 / ν) * b) * F ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hF]
    rfl

private theorem robinH2_series_continuous {D : Domain1D} {T K : ℝ} {f V : ℤ → ℝ → ℂ}
    (hT : 0 < T) (hK : 0 ≤ K) (hs : h2TimeSpectrum D T f)
    (hV : ∀ n x, x ∈ D.closed → ‖V n x‖ ≤ K * spaceL2 D (f n)) :
    let B := K * h2TimeSpectrumNorm D T f * √(∑' n, (h2TimeEmbedWeight T n) ^ 2)
    AdmitsEnvelope D V ∧ AdmitsEnvelope D (spectrumT T V) ∧
      ∀ x ∈ D.closed, ∀ t, ‖sumMode T V x t‖ ≤ B ∧ ‖sumMode T (spectrumT T V) x t‖ ≤ B := by
  let A n := (h2TimeWeight T n * spaceL2 D (f n)) * h2TimeEmbedWeight T n
  obtain ⟨hA, hB⟩ := robinH2_series_bound hT hs
  have hA' : Summable (fun n => K * A n) := hA.mul_left K
  have hdom (j : ℕ) (hj : j ≤ 1) (n : ℤ) :
      ‖timeFrequency T n‖ ^ j * spaceL2 D (f n) ≤ A n := by
    have H := h2TimeWeight_pos T n
    have hr : 0 < √(h2TimeWeight T n) := Real.sqrt_pos.2 H
    have hw : ‖timeFrequency T n‖ ^ j ≤ √(h2TimeWeight T n) := by
      apply Real.le_sqrt_of_sq_le
      interval_cases j
      · simp only [pow_zero, one_pow, h2TimeWeight]
        linarith only [sq_nonneg ‖timeFrequency T n‖]
      · simp only [pow_one, h2TimeWeight]
        linarith
    have hsqrt : A n = √(h2TimeWeight T n) * spaceL2 D (f n) := by
      dsimp only [A, h2TimeEmbedWeight]
      apply mul_left_injective₀ hr.ne'
      change h2TimeWeight T n * spaceL2 D (f n) * (√(h2TimeWeight T n))⁻¹ * √(h2TimeWeight T n) = _
      rw [mul_assoc (h2TimeWeight T n * spaceL2 D (f n)), inv_mul_cancel₀ hr.ne', mul_one]
      linear_combination (spaceL2 D (f n)) * (Real.mul_self_sqrt H.le).symm
    rw [hsqrt]
    exact mul_le_mul_of_nonneg_right hw (spaceL2_nonneg ..)
  have h0 n x hx : ‖V n x‖ ≤ K * A n := (hV n x hx).trans
    (mul_le_mul_of_nonneg_left (by simpa only [pow_zero, one_mul] using hdom 0 (by decide) n) hK)
  have h1 (n : ℤ) (x : ℝ) (hx : x ∈ D.closed) : ‖spectrumT T V n x‖ ≤ K * A n := by
    rw [spectrumT, norm_mul]
    calc
      _ ≤ (K * spaceL2 D (f n)) * ‖timeFrequency T n‖ :=
        mul_le_mul_of_nonneg_right (hV n x hx) (norm_nonneg _)
      _ = K * (‖timeFrequency T n‖ * spaceL2 D (f n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hdom 1 le_rfl n) hK
  have hfin {W : ℤ → ℝ → ℂ} (hW : ∀ n x, x ∈ D.closed → ‖W n x‖ ≤ K * A n)
      (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : ‖sumMode T W x t‖ ≤
      K * h2TimeSpectrumNorm D T f * √(∑' n, (h2TimeEmbedWeight T n) ^ 2) := by
    have H := (sumMode_summable (V := W) ⟨_, hA', hW⟩ hx t).hasSum.norm_le_of_bounded
      hA'.hasSum (fun n => (norm_realMode T n (W n) x t).trans (hW n x hx))
    unfold sumMode
    rw [tsum_mul_left] at H
    rw [mul_assoc]
    exact H.trans (mul_le_mul_of_nonneg_left hB hK)
  exact ⟨⟨_, hA', h0⟩, ⟨_, hA', h1⟩, fun x hx t => ⟨hfin h0 x hx t, hfin h1 x hx t⟩⟩

private theorem spaceL2_primitive {D : Domain1D} {f : ℝ → ℂ} (hf : Continuous f)
    {x : ℝ} (hx : x ∈ D.closed) : ‖∫ y in D.a..x, f y‖ ≤ √D.length * spaceL2 D f := by
  have hnorm := intervalIntegral.norm_integral_le_integral_norm hx.1 (f := f) (μ := volume)
  have hi := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hx.1 hx.2
    (ae_of_all _ fun y => norm_nonneg (f y)) (hf.norm.intervalIntegrable D.a D.b)
  let F : ℝ → ℂ := fun y => (‖f y‖ : ℂ)
  have hF : Continuous F := Complex.continuous_ofReal.comp hf.norm
  have H := spaceL2_cauchy D hF (v := fun _ => 1) continuous_const
  have H' := Complex.re_le_norm (∫ y in D.a..D.b, F y)
  change RCLike.re (K := ℂ) (∫ y in D.a..D.b, F y) ≤ _ at H'
  rw [← intervalIntegral.intervalIntegral_re (hF.intervalIntegrable D.a D.b)] at H'
  have h1 : spaceL2 D (fun _ => (1 : ℂ)) = √D.length := by
    simp only [spaceL2, norm_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, Domain1D.length]
  have h2 : spaceL2 D F = spaceL2 D f := by
    simp only [spaceL2, F, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  simp only [star_one, mul_one, h1, h2] at H
  exact hnorm.trans (hi.trans (H'.trans (H.trans_eq (mul_comm ..))))

private theorem h2IntegralComm {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℂ} (hF : Continuous (uncurry F)) :
    (∫ x in a..b, ∫ t in c..d, F x t) = ∫ t in c..d, ∫ x in a..b, F x t := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem h2TemporalPrimitiveCoeff {D : Domain1D} {T : ℝ} (hT : 0 < T)
    {h : ℝ → ℝ → ℂ} (hc : Continuous (uncurry h)) {x : ℝ} (hx : x ∈ D.closed) (n : ℤ) :
    temporalCoefficient T (fun _ t => ∫ y in D.a..x, h y t) n x =
      ∫ y in D.a..x, temporalCoefficient T h n y := by
  unfold temporalCoefficient
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hψ : Continuous (timePhase T (-n)) := by
    exact continuous_iff_continuousAt.2 (fun t => (modeExp_deriv (timeFrequency T (-n)) 0 t).continuousAt)
  exact (h2IntegralComm hx.1 hT.le (F := fun y t => h y t * timePhase T (-n) t)
    (hc.mul (hψ.comp continuous_snd))).symm

private theorem h2IntegralTsum {a b : ℝ} (hab : a ≤ b) {F : ℤ → ℝ → ℝ} {M : ℤ → ℝ}
    (hF : ∀ n, Continuous (F n)) (hM : Summable M) (hM₀ : ∀ n, 0 ≤ M n)
    (hb : ∀ n x, x ∈ Icc a b → ‖F n x‖ ≤ M n) :
    (∫ x in a..b, ∑' n, F n x) = ∑' n, ∫ x in a..b, F n x := by
  simp only [intervalIntegral.integral_of_le hab]
  apply integral_tsum (fun n => (hF n).aestronglyMeasurable)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun n => ENNReal.ofReal (M n) * volume (Ioc a b)) ?_)
  · rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hM₀ hM, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · intro n
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb n x (Ioc_subset_Icc_self hx))

private theorem robinH2_primitive_reconstruct {D : Domain1D} {T : ℝ} (hT : 0 < T)
    {h : ℝ → ℝ → ℂ} (hc : Continuous (uncurry h)) (hp : ∀ x, Periodic (h x) T)
    (hs : h2TimeSpectrum D T (temporalCoefficient T h)) {x : ℝ} (hx : x ∈ D.closed) (t : ℝ) :
    sumMode T (fun n x => ∫ y in D.a..x, temporalCoefficient T h n y) x t =
      (∫ y in D.a..x, h y t).re := by
  let f := temporalCoefficient T h
  let H (_ t : ℝ) := ∫ y in D.a..x, h y t
  have hC : Continuous (H x) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t y => h y t) (hc.comp continuous_swap) D.a x
  have hP : Periodic (H x) T := by
    intro s
    change (∫ y in D.a..x, h y (s + T)) = ∫ y in D.a..x, h y s
    exact intervalIntegral.integral_congr (fun y _ => hp y s)
  have hf n : Continuous (f n) := temporalCoefficient_continuous hc n
  have hcoef n : temporalCoefficient T H n x = ∫ y in D.a..x, f n y := h2TemporalPrimitiveCoeff hT hc hx n
  obtain ⟨env, _, _⟩ := robinH2_series_continuous (V := fun n x => ∫ y in D.a..x, f n y) hT
    (Real.sqrt_nonneg _) hs (fun n _ hx' => spaceL2_primitive (hf n) hx')
  obtain ⟨B,hB,hBx⟩ := env
  have hS : Summable (fun n => temporalCoefficient T H n x) := Summable.of_norm_bounded hB
    (fun n => by rw [hcoef]; exact hBx n x hx)
  have hS' : Summable (fun n => temporalCoefficient T H n x * timePhase T n t) := by
    apply Summable.of_norm_bounded hB
    intro n
    rw [norm_mul, norm_timePhase, mul_one, hcoef]
    exact hBx n x hx
  have H' := Complex.reCLM.map_tsum hS'
  have hrec := temporalCoefficient_reconstruct hT hC hP hS t
  simp only [← timePhase_eq_fourier] at hrec
  rw [hrec] at H'
  simpa only [Complex.reCLM_apply, hcoef, H, sumMode, realMode] using H'.symm

private theorem h2ZSeries {D : Domain1D} {Λ T : ℝ} {V : ℤ → ℝ → ℂ}
    (sV : AdmitsEnvelope D V) (sVt : AdmitsEnvelope D (spectrumT T V)) :
    let Y n x := spectralShift Λ T n * V n x
    AdmitsEnvelope D Y ∧ ∀ x ∈ D.closed, ∀ t,
      sumMode T Y x t = sumMode T (spectrumT T V) x t + Λ * sumMode T V x t := by
  obtain ⟨A,hA,hAb⟩ := sV
  obtain ⟨B,hB,hBb⟩ := sVt
  refine ⟨⟨fun n => |Λ| * A n + B n, (hA.mul_left _).add hB, fun n x hx => ?_⟩, fun x hx t => ?_⟩
  · have H := norm_add_le ((Λ : ℂ) * V n x) (spectrumT T V n x)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at H
    exact (by simpa only [spectralShift, add_mul, spectrumT, mul_comm (timeFrequency T n)] using H :
      ‖spectralShift Λ T n * V n x‖ ≤ |Λ| * ‖V n x‖ + ‖spectrumT T V n x‖).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hAb n x hx) (abs_nonneg _)) (hBb n x hx))
  · unfold sumMode
    rw [← tsum_mul_left, ← (sumMode_summable ⟨B,hB,hBb⟩ hx t).tsum_add
      ((sumMode_summable ⟨A,hA,hAb⟩ hx t).mul_left Λ)]
    apply tsum_congr
    intro n
    simp only [spectralShift, spectrumT, realMode, add_mul, mul_assoc, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

set_option maxHeartbeats 1500000 in
private theorem h2SpatialRecovery {D : Domain1D} {ν Λ T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {h : ℝ → ℝ → ℝ} (hc : Continuous (uncurry h)) (hp : ∀ x, Periodic (h x) T)
    {V Q : ℤ → ℝ → ℂ}
    (hs : h2TimeSpectrum D T (temporalCoefficient T (fun x t => (h x t : ℂ))))
    (hvC : ∀ n, Continuous (V n))
    (hq : ∀ n x, HasDerivAt (Q n)
      ((spectralShift Λ T n * V n x - temporalCoefficient T (fun x t => (h x t : ℂ)) n x) / ν) x)
    (sV : AdmitsEnvelope D V) (sVt : AdmitsEnvelope D (spectrumT T V)) (sQ : AdmitsEnvelope D Q) :
    let W x t := (sumMode T (spectrumT T V) x t + Λ * sumMode T V x t - h x t) / ν
    ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => sumMode T Q y t) (W x t) D.closed x := by
  let H (x t : ℝ) : ℂ := h x t
  let f := temporalCoefficient T H
  let Y n x := spectralShift Λ T n * V n x
  let W x t := (sumMode T (spectrumT T V) x t + Λ * sumMode T V x t - h x t) / ν
  have hC : Continuous (uncurry H) := Complex.continuous_ofReal.comp hc
  have hF n : Continuous (f n) := temporalCoefficient_continuous hC n
  have hY n : Continuous (Y n) := (hvC n).const_mul _
  obtain ⟨sY, heY⟩ := h2ZSeries (Λ := Λ) sV sVt
  obtain ⟨A,hA,hAb⟩ := sY
  have hW : ContinuousOn (uncurry W) (D.closed ×ˢ univ) :=
    (((sumMode_continuous (fun n => (hvC n).mul_const _) sVt).add
      ((sumMode_continuous hvC sV).const_mul _)).sub hc.continuousOn).div_const _
  have hA0 n : 0 ≤ A n := (norm_nonneg (Y n D.a)).trans (hAb n D.a ⟨le_rfl, D.hab.le⟩)
  have hi {x : ℝ} (hx : x ∈ D.closed) (t : ℝ) :
      sumMode T Q x t = sumMode T Q D.a t + ∫ y in D.a..x, W y t := by
    have hb y (hy : y ∈ uIcc D.a x) : y ∈ D.closed := by
      rw [uIcc_of_le hx.1] at hy
      exact ⟨hy.1, hy.2.trans hx.2⟩
    have he n : realMode T n (Q n) x t - realMode T n (Q n) D.a t =
        (realMode T n (fun y => ∫ z in D.a..y, Y n z) x t -
          realMode T n (fun y => ∫ z in D.a..y, f n z) x t) / ν := by
      have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hq n y)
        (((hY n).sub (hF n)).div_const (ν : ℂ) |>.intervalIntegrable D.a x)
      have hn : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
      rw [show (fun y => (Y n y - f n y) / (ν : ℂ)) =
          (fun y => (Y n y - f n y) * (ν : ℂ)⁻¹) from funext (fun y => div_eq_mul_inv ..),
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub ((hY n).intervalIntegrable ..) ((hF n).intervalIntegrable ..)] at hd
      have heq : Q n x * timePhase T n t - Q n D.a * timePhase T n t =
          (((∫ y in D.a..x, Y n y) * timePhase T n t - (∫ y in D.a..x, f n y) * timePhase T n t) / (ν : ℂ)) := by
        rw [← sub_mul, ← hd]
        field_simp
      simpa only [Complex.sub_re, Complex.div_ofReal_re, realMode] using congrArg Complex.re heq
    have hI n : (∫ y in D.a..x, realMode T n (Y n) y t) =
        realMode T n (fun y => ∫ z in D.a..y, Y n z) x t := by
      change (∫ y in D.a..x, RCLike.re (K := ℂ) (Y n y * timePhase T n t)) = _
      rw [intervalIntegral.intervalIntegral_re (((hY n).mul_const _).intervalIntegrable ..),
        intervalIntegral.integral_mul_const]
      rfl
    have hsI : Summable (fun n => ∫ y in D.a..x, realMode T n (Y n) y t) := by
      apply Summable.of_norm_bounded (hA.mul_left (x - D.a))
      intro n
      apply (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
      have hR : Continuous (fun y => realMode T n (Y n) y t) :=
        (realMode_continuous T n (hY n)).comp (continuous_id.prodMk continuous_const)
      have h := intervalIntegral.integral_mono_on hx.1 (hR.norm.intervalIntegrable D.a x)
        (continuous_const.intervalIntegrable (μ := volume) D.a x) (fun y hy =>
          (norm_realMode T n (Y n) y t).trans (hAb n y ⟨hy.1,hy.2.trans hx.2⟩))
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
    have hfR : AdmitsEnvelope D (fun n x => ∫ y in D.a..x, f n y) :=
      (robinH2_series_continuous (V := fun n x => ∫ y in D.a..x, f n y) hT (Real.sqrt_nonneg _) hs
        (fun n _ hy => spaceL2_primitive (hF n) hy)).1
    have ha : D.a ∈ D.closed := ⟨le_rfl, D.hab.le⟩
    have hS := congrArg (fun F : ℤ → ℝ => ∑' n, F n) (funext he)
    simp_rw [← hI] at hS
    rw [(sumMode_summable sQ hx t).tsum_sub (sumMode_summable sQ ha t), tsum_div_const,
      hsI.tsum_sub (sumMode_summable hfR hx t)] at hS
    rw [← h2IntegralTsum hx.1 (F := fun n y => realMode T n (Y n) y t)
      (fun n => (realMode_continuous T n (hY n)).comp
      (continuous_id.prodMk continuous_const)) hA hA0 (fun n y hy =>
        (norm_realMode T n (Y n) y t).trans (hAb n y ⟨hy.1,hy.2.trans hx.2⟩))] at hS
    change sumMode T Q x t - sumMode T Q D.a t =
      ((∫ y in D.a..x, sumMode T Y y t) - sumMode T (fun n x => ∫ y in D.a..x, f n y) x t) / ν at hS
    rw [robinH2_primitive_reconstruct hT hC (fun y => (hp y).comp (fun r : ℝ => (r : ℂ))) hs hx t] at hS
    have hreal : (∫ y in D.a..x, H y t).re = ∫ y in D.a..x, h y t :=
      (intervalIntegral.intervalIntegral_re ((hC.comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..)).symm
    rw [hreal] at hS
    have hYC : ContinuousOn (fun y => sumMode T Y y t) (uIcc D.a x) :=
      (sumMode_continuous hY ⟨A,hA,hAb⟩).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hb y hy, mem_univ _⟩)
    have hhC : Continuous (fun y => h y t) := hc.comp (continuous_id.prodMk continuous_const)
    rw [← intervalIntegral.integral_sub hYC.intervalIntegrable (hhC.intervalIntegrable D.a x),
      ← intervalIntegral.integral_div] at hS
    have hw : (∫ y in D.a..x, (sumMode T Y y t - h y t) / ν) = ∫ y in D.a..x, W y t :=
      intervalIntegral.integral_congr (fun y hy => by rw [heY y (hb y hy) t])
    rw [hw] at hS
    linarith
  change ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => sumMode T Q y t) (W x t) D.closed x
  intro x hx t
  let G (y : ℝ) := W (robinClamp D y) t
  have hCG : Continuous G := hW.comp_continuous ((continuous_robinClamp D).prodMk continuous_const)
    (fun y => ⟨robinClamp_mem D y, mem_univ _⟩)
  have hg (y : ℝ) (hy : y ∈ D.closed) : G y = W y t := by rw [show G y = W (robinClamp D y) t from rfl, robinClamp_eq hy]
  have hD := intervalIntegral.integral_hasDerivAt_right (hCG.intervalIntegrable D.a x)
    (hCG.stronglyMeasurableAtFilter _ _) hCG.continuousAt
  rw [hg x hx] at hD
  have he (y : ℝ) (hy : y ∈ D.closed) :
      sumMode T Q y t = sumMode T Q D.a t + ∫ z in D.a..y, G z := by
    have H : (∫ z in D.a..y, W z t) = ∫ z in D.a..y, G z :=
      intervalIntegral.integral_congr (fun z hz => (hg z (by
        rw [uIcc_of_le hy.1] at hz; exact ⟨hz.1, hz.2.trans hy.2⟩)).symm)
    exact (hi hy t).trans (congrArg (sumMode T Q D.a t + ·) H)
  exact (hD.const_add (sumMode T Q D.a t)).hasDerivWithinAt.congr he (he x hx)

private theorem linear_periodic_robin_h2_on_continuous (D : Domain1D) (L R : BoundaryOp1D)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    {ν Λ T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hT : 0 < T) {h : ℝ → ℝ → ℝ}
    (hc : Continuous (uncurry h)) (hp : ∀ x, Periodic (h x) T)
    (hs : h2TimeSpectrum D T (temporalCoefficient T (fun x t => (h x t : ℂ)))) :
    ∃ V Q : ℤ → ℝ → ℂ,
      let f := temporalCoefficient T (fun x t => (h x t : ℂ))
      let u := sumMode T V
      let qt := sumMode T (spectrumT T Q)
      let B := h2TimeSpectrumNorm D T f * √(∑' n, (h2TimeEmbedWeight T n) ^ 2)
      let G := fun n => (spaceL2 D (spectrumT T (spectrumT T Q) n)) ^ 2
      ∃ J : ParabolicC21PeriodicOn D T u,
        J.ux = sumMode T Q ∧
        (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * u x t = h x t) ∧
        (∀ t, L.alpha * u D.a t - L.beta * J.ux D.a t = 0) ∧
        (∀ t, R.alpha * u D.b t + R.beta * J.ux D.b t = 0) ∧
        (∀ x ∈ D.closed, ∀ t, HasDerivAt (J.ux x) (qt x t) t) ∧
        ContinuousOn (uncurry qt) (D.closed ×ˢ univ) ∧
        (∀ x ∈ D.closed, ∀ t, ‖u x t‖ ≤ robinH2_valueConst D ν Λ * B ∧
          ‖J.ut x t‖ ≤ robinH2_valueConst D ν Λ * B ∧
          ‖J.ux x t‖ ≤ robinH2_gradientConst D ν Λ * B ∧
          ‖qt x t‖ ≤ robinH2_gradientConst D ν Λ * B) ∧
        Summable G ∧ (∑' n, G n) ≤ (√(2 / (ν * Λ))) ^ 2 *
          (∑' n, ‖timeFrequency T n‖ ^ 4 * (spaceL2 D (f n)) ^ 2) := by
  let H (x t : ℝ) : ℂ := h x t
  let f := temporalCoefficient T H
  let z := spectralShift Λ T
  have hC : Continuous (uncurry H) := Complex.continuous_ofReal.comp hc
  have hf n : Continuous (f n) := temporalCoefficient_continuous hC n
  have hz n : 0 < (z n).re := by simpa only [z, spectralShift_re] using hΛ
  have hsolve (n : ℤ) : ∃ v q : ℝ → ℂ,
      (∀ x, HasDerivAt v (q x) x) ∧ (∀ x, HasDerivAt q ((z n * v x - f n x) / ν) x) ∧
      modeLeft L (v D.a) (q D.a) = 0 ∧ modeRight R (v D.b) (q D.b) = 0 := by
    have hz' : 0 < ((z n) / (ν : ℂ)).re := by
      simpa only [Complex.div_ofReal_re] using div_pos (hz n) hν
    obtain ⟨v,q,hv,hq,hl,hr⟩ := robin_spatial_mode_exists D L R hL hR hz'
      ((hf n).neg.div_const (ν : ℂ)) 0 0
    exact ⟨v, q, hv, fun x => by
      convert hq x using 1
      simp only [Pi.neg_apply]
      ring, hl, hr⟩
  choose V Q hv hq hl hr using hsolve
  have hV n : Continuous (V n) := continuous_iff_continuousAt.2 (fun x => (hv n x).continuousAt)
  have hQ n : Continuous (Q n) := continuous_iff_continuousAt.2 (fun x => (hq n x).continuousAt)
  have hm n x (hx : x ∈ D.closed) : ‖V n x‖ ≤ spectrumValueBound D ν Λ T f n ∧
      ‖Q n x‖ ≤ spectrumGradientBound D ν Λ T f n := by
    obtain ⟨a,b⟩ := robin_spatial_mode_pointwise_bounds D L R hL hR hν (hz n) (hf n) (hv n) (hq n)
      (hl n) (hr n) hx
    exact ⟨Real.le_sqrt_of_sq_le a, Real.le_sqrt_of_sq_le b⟩
  obtain ⟨sV,sVt,bV⟩ := robinH2_series_continuous hT (Real.sqrt_nonneg _) hs
    (fun n x hx => (hm n x hx).1.trans (robinH2_bounds hν hΛ f n).1)
  obtain ⟨sQ,sQt,bQ⟩ := robinH2_series_continuous hT (Real.sqrt_nonneg _) hs
    (fun n x hx => (hm n x hx).2.trans (robinH2_bounds hν hΛ f n).2)
  have hzero : AdmitsEnvelope D (fun _ _ => 0) := ⟨0, summable_zero, by simp⟩
  obtain ⟨_, eL, eR⟩ := robinSeries_satisfies (Λ := Λ) (f := fun n x => z n * V n x)
    (W := fun _ _ => 0) hν.ne' (fun n x => by simp [z, spectralShift]) hl hr sV sQ hzero sVt
  let W x t := (sumMode T (spectrumT T V) x t + Λ * sumMode T V x t - h x t) / ν
  let J : ParabolicC21PeriodicOn D T (sumMode T V) := {
    periodic := fun x _ t => by
      unfold sumMode
      congr 1
      funext n
      rw [realMode, realMode, timePhase_periodic T n t]
    continuous := sumMode_continuous hV sV
    ux := sumMode T Q
    uxx := W
    ut := sumMode T (spectrumT T V)
    continuous_ux := sumMode_continuous hQ sQ
    continuous_uxx := (((sumMode_continuous (fun n => (hV n).mul_const _) sVt).add
      ((sumMode_continuous hV sV).const_mul _)).sub hc.continuousOn).div_const _
    continuous_ut := sumMode_continuous (fun n => (hV n).mul_const _) sVt
    space1 := fun _ hx t => sumMode_space hv hQ sV sQ hx t
    space2 := h2SpatialRecovery hν hT hc hp hs hV hq sV sVt sQ
    time := fun _ hx t => sumMode_time sV sVt hx t }
  refine ⟨V,Q,J,rfl,?_,?_,?_,(fun _ hx t => sumMode_time sQ sQt hx t),
    sumMode_continuous (fun n => (hQ n).mul_const _) sQt,?_,
    robinMode_h2_gradient_t2 hL hR hν hΛ hf hv hq hl hr hs⟩
  · intro x _ t
    change sumMode T (spectrumT T V) x t - ν * W x t + Λ * sumMode T V x t = h x t
    dsimp only [W]
    field_simp
    ring
  · simpa only [J, zero_mul, Complex.zero_re, tsum_zero] using eL
  · simpa only [J, zero_mul, Complex.zero_re, tsum_zero] using eR
  · intro x hx t
    exact ⟨by simpa only [robinH2_valueConst, mul_assoc] using (bV x hx t).1,
      by simpa only [J, robinH2_valueConst, mul_assoc] using (bV x hx t).2,
      by simpa only [J, robinH2_gradientConst, mul_assoc] using (bQ x hx t).1,
      by simpa only [robinH2_gradientConst, mul_assoc] using (bQ x hx t).2⟩

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval

noncomputable section

abbrev cylMeasure (D : Domain1D) (T : ℝ) [Fact (0 < T)] :
    Measure (ℝ × AddCircle T) := (volume.restrict (Ioc D.a D.b)).prod haarAddCircle

private theorem cyl_memLp (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℝ × AddCircle T → ℂ} (hf : Continuous f) : MemLp f 2 (cylMeasure D T) := by
  have : IsFiniteMeasure (volume.restrict (Ioc D.a D.b)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Ioc]⟩
  have hK : IsCompact (D.closed ×ˢ (univ : Set (AddCircle T))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, _, hM⟩ := (hK.bddAbove_image hf.norm.continuousOn).exists_ge 0
  apply MemLp.of_bound hf.aestronglyMeasurable M
  have ha : ∀ᵐ x ∂(volume.restrict (Ioc D.a D.b)), x ∈ Ioc D.a D.b :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
  exact hM _ ⟨p, ⟨Ioc_subset_Icc_self hp, mem_univ _⟩, rfl⟩

private def cylMode (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    (n : ℤ) (f : ℝ → ℂ) (hf : Continuous f) : Lp ℂ 2 (cylMeasure D T) :=
  (cyl_memLp D T ((hf.comp continuous_fst).mul ((fourier n).continuous.comp continuous_snd))).toLp
    (fun p => f p.1 * fourier n p.2)

private theorem cylMode_inner (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (m n : ℤ) :
    ⟪cylMode D T m f hf, cylMode D T n g hg⟫_ℂ =
      (∫ x in D.a..D.b, ⟪f x, g x⟫_ℂ) * ⟪fourierLp (T := T) 2 m, fourierLp 2 n⟫_ℂ := by
  rw [L2.inner_def, intervalIntegral.integral_of_le D.hab.le, L2.inner_def]
  calc
    _ = ∫ p, ⟪f p.1, g p.1⟫_ℂ * ⟪fourier m p.2, fourier n p.2⟫_ℂ ∂(cylMeasure D T) := by
      apply integral_congr_ae
      have hm : (cylMode D T m f hf : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
          fun p => f p.1 * fourier m p.2 := MemLp.coeFn_toLp _
      have hn : (cylMode D T n g hg : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
          fun p => g p.1 * fourier n p.2 := MemLp.coeFn_toLp _
      filter_upwards [hm, hn] with p hm hn
      rw [hm, hn]
      simp only [RCLike.inner_apply, map_mul]
      ring
    _ = _ := by
      rw [cylMeasure, integral_prod_mul (fun x => ⟪f x, g x⟫_ℂ)
        (fun t : AddCircle T => ⟪fourier m t, fourier n t⟫_ℂ)]
      congr 1
      apply integral_congr_ae
      filter_upwards [coeFn_fourierLp 2 m, coeFn_fourierLp 2 n] with t hm hn
      rw [hm, hn]

private theorem cylMode_norm_sq (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    (n : ℤ) {f : ℝ → ℂ} (hf : Continuous f) :
    ‖cylMode D T n f hf‖ ^ 2 = (spaceL2 D f) ^ 2 := by
  have h := cylMode_inner D T hf hf n n
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, orthonormal_fourier.1 n] at h
  have h' : (‖cylMode D T n f hf‖ : ℂ) ^ 2 = ∫ x in D.a..D.b, ⟪f x, f x⟫_ℂ := by
    change (‖cylMode D T n f hf‖ : ℂ) ^ 2 = _ * (↑(1 : ℝ) : ℂ) ^ 2 at h
    simpa only [Complex.ofReal_one, one_pow, mul_one] using h
  have hr := congrArg (RCLike.re (K := ℂ)) h'
  rw [← intervalIntegral.intervalIntegral_re] at hr
  · rw [spaceL2_sq]
    change ((‖cylMode D T n f hf‖ : ℂ) ^ 2).re = _ at hr
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hr
    simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using hr
  · exact (hf.norm.pow 2 |> Complex.continuous_ofReal.comp).intervalIntegrable _ _ |>.congr
      (fun x _ => by
        change ((‖f x‖ ^ 2 : ℝ) : ℂ) = ⟪f x, f x⟫_ℂ
        exact (Complex.ofReal_pow _ _).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).symm)

private theorem cylMode_hasSum (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℤ → ℝ → ℂ} (hf : ∀ n, Continuous (f n))
    (hs : Summable fun n => (spaceL2 D (f n)) ^ 2) :
    ∃ U : Lp ℂ 2 (cylMeasure D T),
      HasSum (fun n => cylMode D T n (f n) (hf n)) U ∧
      ‖U‖ ^ 2 = ∑' n, (spaceL2 D (f n)) ^ 2 := by
  let E := Lp ℂ 2 (cylMeasure D T)
  let F (n : ℤ) := cylMode D T n (f n) (hf n)
  let G (n : ℤ) : Submodule ℂ E := ℂ ∙ F n
  let w (n : ℤ) : G n := ⟨F n, Submodule.mem_span_singleton_self _⟩
  have ho : OrthogonalFamily ℂ (fun n => G n) (fun n => (G n).subtypeₗᵢ) := by
    intro i j hij u v
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp v.property
    change ⟪(u : E), (v : E)⟫_ℂ = 0
    rw [← ha, ← hb, inner_smul_left, inner_smul_right]
    have he := cylMode_inner D T (hf i) (hf j) i j
    rw [orthonormal_fourier.2 hij, mul_zero] at he
    simp only [F, he, mul_zero]
  have hw (n : ℤ) : ‖w n‖ ^ 2 = (spaceL2 D (f n)) ^ 2 := cylMode_norm_sq D T n (hf n)
  have H := (ho.summable_iff_norm_sq_summable w).2 (hs.congr (fun n => (hw n).symm))
  refine ⟨∑' n, F n, H.hasSum, ?_⟩
  apply tendsto_nhds_unique (H.hasSum.norm.pow 2)
  refine hs.hasSum.congr (fun s => ?_)
  change (∑ n ∈ s, (spaceL2 D (f n)) ^ 2) = ‖∑ n ∈ s, (G n).subtypeₗᵢ (w n)‖ ^ 2
  rw [ho.norm_sum w s]
  exact Finset.sum_congr rfl fun n _ => (hw n).symm

def cylTest (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    (φ : ℝ × AddCircle T → ℂ) (hφ : Continuous φ) : Lp ℂ 2 (cylMeasure D T) :=
  (cyl_memLp D T hφ.star).toLp (fun p => star (φ p))

private theorem cylTest_cylMode (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℝ → ℂ} (hf : Continuous f) (n : ℤ) {φ : ℝ × AddCircle T → ℂ} (hφ : Continuous φ) :
    ⟪cylTest D T φ hφ, cylMode D T n f hf⟫_ℂ =
      ∫ p, f p.1 * fourier n p.2 * φ p ∂(cylMeasure D T) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have h₁ : (cylTest D T φ hφ : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => star (φ p) := MemLp.coeFn_toLp _
  have h₂ : (cylMode D T n f hf : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => f p.1 * fourier n p.2 := MemLp.coeFn_toLp _
  filter_upwards [h₁, h₂] with p hp hq
  rw [hp, hq, RCLike.inner_apply]
  change _ * star (star (φ p)) = _
  rw [star_star]

private theorem cylMode_time_ibp (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℝ → ℂ} (hf : Continuous f) (n : ℤ) {φ ψ : ℝ × AddCircle T → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hd : ∀ x t : ℝ, HasDerivAt (fun s : ℝ => φ (x, (s : AddCircle T))) (ψ (x, t)) t) :
    ⟪cylTest D T φ hφ, cylMode D T n (fun x => f x * timeFrequency T n)
      (hf.mul_const _)⟫_ℂ = -⟪cylTest D T ψ hψ, cylMode D T n f hf⟫_ℂ := by
  rw [cylTest_cylMode, cylTest_cylMode]
  have hL : Continuous (fun p : ℝ × AddCircle T =>
      f p.1 * timeFrequency T n * fourier n p.2 * φ p) :=
    (((hf.mul_const _).comp continuous_fst).mul ((fourier n).continuous.comp continuous_snd)).mul hφ
  have hR : Continuous (fun p : ℝ × AddCircle T => f p.1 * fourier n p.2 * ψ p) :=
    ((hf.comp continuous_fst).mul ((fourier n).continuous.comp continuous_snd)).mul hψ
  rw [cylMeasure, integral_prod _ ((cyl_memLp D T hL).integrable (by norm_num)),
    integral_prod _ ((cyl_memLp D T hR).integrable (by norm_num)), ← integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0,
    zero_add, ← smul_neg]
  congr 1
  let A (t : ℝ) := f x * timePhase T n t
  let A' (t : ℝ) := f x * timeFrequency T n * timePhase T n t
  let B (t : ℝ) := φ (x, (t : AddCircle T))
  let B' (t : ℝ) := ψ (x, (t : AddCircle T))
  have hA (t : ℝ) : HasDerivAt A (A' t) t := by
    convert (modeExp_deriv (timeFrequency T n) 0 t).const_mul (f x) using 1 <;>
      simp [A, A', timePhase, mul_assoc]
  have hcoe : Continuous (fun t : ℝ => (t : AddCircle T)) := AddCircle.continuous_mk' T
  have hL' : Continuous (fun t => A' t * B t) := by
    simp only [A', B, timePhase_eq_fourier]
    exact hL.comp (continuous_const.prodMk hcoe)
  have hR' : Continuous (fun t => A t * B' t) := by
    simp only [A, B', timePhase_eq_fourier]
    exact hR.comp (continuous_const.prodMk hcoe)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hA t).mul (hd x t)) ((hL'.add hR').intervalIntegrable 0 T)
  have hz : (↑T : AddCircle T) = ↑(0 : ℝ) := by simp
  have hper : A T * B T - A 0 * B 0 = 0 := by
    simp only [A, B, timePhase_eq_fourier, hz, sub_self]
  change (∫ t in 0..T, A' t * B t + A t * B' t) = A T * B T - A 0 * B 0 at h
  rw [hper, intervalIntegral.integral_add (hL'.intervalIntegrable 0 T)
    (hR'.intervalIntegrable 0 T), add_eq_zero_iff_eq_neg] at h
  simpa only [A, A', B, B', timePhase_eq_fourier] using h

/-- Weak time differentiation on the closed spatial cylinder, tested against continuous
periodic functions with a continuous first time derivative. -/
def cylWeakTime (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    (U Ut : Lp ℂ 2 (cylMeasure D T)) : Prop :=
  ∀ (φ ψ : ℝ × AddCircle T → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ),
    (∀ x t : ℝ, HasDerivAt (fun s : ℝ => φ (x, (s : AddCircle T))) (ψ (x, t)) t) →
    ⟪cylTest D T φ hφ, Ut⟫_ℂ = -⟪cylTest D T ψ hψ, U⟫_ℂ

private theorem cylMode_hasSum_weakTime (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℤ → ℝ → ℂ} (hf : ∀ n, Continuous (f n))
    {U Ut : Lp ℂ 2 (cylMeasure D T)}
    (hU : HasSum (fun n => cylMode D T n (f n) (hf n)) U)
    (hUt : HasSum (fun n => cylMode D T n (fun x => f n x * timeFrequency T n)
      ((hf n).mul_const _)) Ut) : cylWeakTime D T U Ut := by
  intro φ ψ hφ hψ hd
  have hL := ((innerSL ℂ (cylTest D T φ hφ)).hasSum hUt)
  have hR := ((innerSL ℂ (cylTest D T ψ hψ)).hasSum hU).neg
  change HasSum (fun n => ⟪cylTest D T φ hφ, cylMode D T n (fun x => f n x * timeFrequency T n)
    ((hf n).mul_const _)⟫_ℂ) ⟪cylTest D T φ hφ, Ut⟫_ℂ at hL
  exact hL.unique (hR.congr_fun (fun n => cylMode_time_ibp D T (hf n) n hφ hψ hd))

private theorem cylMode_bound (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℝ → ℂ} (hf : Continuous f) (n : ℤ) {M : ℝ} (hM : ∀ x ∈ D.closed, ‖f x‖ ≤ M) :
    ‖cylMode D T n f hf‖ ≤ √D.length * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM D.a ⟨le_rfl, D.hab.le⟩)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (Real.sqrt_nonneg _) hM0)
  rw [cylMode_norm_sq, spaceL2_sq, mul_pow, Real.sq_sqrt D.length_pos.le]
  refine (intervalIntegral.integral_mono_on D.hab.le ((hf.norm.pow 2).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) fun x hx =>
      pow_le_pow_left₀ (norm_nonneg _) (hM x hx) 2).trans_eq ?_
  simp [Domain1D.length, smul_eq_mul]

private theorem cylMode_env_hasSum (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℤ → ℝ → ℂ} (hf : ∀ n, Continuous (f n)) (he : AdmitsEnvelope D f) :
    let F n := cylMode D T n (f n) (hf n)
    let U := ∑' n, F n
    HasSum F U ∧ ∀ᵐ p ∂(cylMeasure D T), ∀ t : ℝ, (t : AddCircle T) = p.2 →
      (U p).re = sumMode T f p.1 t := by
  obtain ⟨A, hA, hAb⟩ := he
  let F n := cylMode D T n (f n) (hf n)
  have hs : Summable (fun n => ‖F n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => cylMode_bound D T (hf n) n (hAb n)) (hA.mul_left _)
  refine ⟨hs.of_norm.hasSum, ?_⟩
  have heq : ∀ᵐ p ∂(cylMeasure D T), ∀ n : ℤ, F n p = f n p.1 * fourier n p.2 :=
    ae_all_iff.2 fun _ => MemLp.coeFn_toLp _
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.2 hs), heq]
    with p hp heq t ht
  have H := (Complex.reCLM.hasSum hp)
  refine (H.congr_fun ?_).tsum_eq.symm
  intro n
  change (f n p.1 * timePhase T n t).re = (F n p).re
  rw [heq n, timePhase_eq_fourier, ht]

private theorem cylModes_h2_weakTime {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {Q : ℤ → ℝ → ℂ} (hQ : ∀ n, Continuous (Q n))
    (sQ : AdmitsEnvelope D Q) (sQt : AdmitsEnvelope D (spectrumT T Q))
    (sQtt : Summable fun n => (spaceL2 D (spectrumT T (spectrumT T Q) n)) ^ 2) :
    ∃ U Ut Utt : Lp ℂ 2 (cylMeasure D T),
      (∀ᵐ p ∂(cylMeasure D T), ∀ t : ℝ, (t : AddCircle T) = p.2 →
        (U p).re = sumMode T Q p.1 t ∧ (Ut p).re = sumMode T (spectrumT T Q) p.1 t) ∧
      cylWeakTime D T U Ut ∧ cylWeakTime D T Ut Utt ∧
      ‖Utt‖ ^ 2 = ∑' n, (spaceL2 D (spectrumT T (spectrumT T Q) n)) ^ 2 := by
  have hQt (n : ℤ) : Continuous (spectrumT T Q n) := (hQ n).mul_const _
  have hQtt (n : ℤ) : Continuous (spectrumT T (spectrumT T Q) n) := (hQt n).mul_const _
  obtain ⟨hU, ha⟩ := cylMode_env_hasSum D T hQ sQ
  obtain ⟨hUt, hb⟩ := cylMode_env_hasSum D T hQt sQt
  obtain ⟨Utt, hUtt, hn⟩ := cylMode_hasSum D T hQtt sQtt
  refine ⟨∑' n, cylMode D T n (Q n) (hQ n),
    ∑' n, cylMode D T n (spectrumT T Q n) (hQt n), Utt, ?_, ?_, ?_, hn⟩
  · filter_upwards [ha, hb] with p ha hb t ht
    exact ⟨ha t ht, hb t ht⟩
  · exact cylMode_hasSum_weakTime D T hQ hU hUt
  · exact cylMode_hasSum_weakTime D T hQt hUt hUtt

private theorem robinMode_h2_gradient_weakTime {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {f V Q : ℤ → ℝ → ℂ}
    (hf : ∀ n, Continuous (f n))
    (hv : ∀ n x, HasDerivAt (V n) (Q n x) x)
    (hq : ∀ n x, HasDerivAt (Q n) ((spectralShift Λ T n * V n x - f n x) / ν) x)
    (hl : ∀ n, modeLeft L (V n D.a) (Q n D.a) = 0)
    (hr : ∀ n, modeRight R (V n D.b) (Q n D.b) = 0)
    (hs : h2TimeSpectrum D T f) :
    ∃ U Ut Utt : Lp ℂ 2 (cylMeasure D T),
      (∀ᵐ p ∂(cylMeasure D T), ∀ t : ℝ, (t : AddCircle T) = p.2 →
        (U p).re = sumMode T Q p.1 t ∧ (Ut p).re = sumMode T (spectrumT T Q) p.1 t) ∧
      cylWeakTime D T U Ut ∧ cylWeakTime D T Ut Utt ∧
      ‖Utt‖ ^ 2 ≤ (√(2 / (ν * Λ))) ^ 2 *
        (∑' n, ‖timeFrequency T n‖ ^ 4 * (spaceL2 D (f n)) ^ 2) := by
  have hz (n : ℤ) : 0 < (spectralShift Λ T n).re := by rwa [spectralShift_re]
  have hQ (n : ℤ) : Continuous (Q n) := continuous_iff_continuousAt.2 (fun x => (hq n x).continuousAt)
  have hm (n : ℤ) (x : ℝ) (hx : x ∈ D.closed) :
      ‖Q n x‖ ≤ robinH2_gradientConst D ν Λ * spaceL2 D (f n) := by
    have hb := (robin_spatial_mode_pointwise_bounds D L R hL hR hν (hz n) (hf n) (hv n) (hq n)
      (hl n) (hr n) hx).2
    exact (Real.le_sqrt_of_sq_le hb).trans (robinH2_bounds hν hΛ f n).2
  obtain ⟨sQ, sQt, _⟩ := robinH2_series_continuous (Fact.out : 0 < T) (Real.sqrt_nonneg _) hs hm
  obtain ⟨sQtt, hb⟩ := robinMode_h2_gradient_t2 hL hR hν hΛ hf hv hq hl hr hs
  obtain ⟨U, Ut, Utt, hrep, hweak, hweak2, hnorm⟩ := cylModes_h2_weakTime hQ sQ sQt sQtt
  exact ⟨U, Ut, Utt, hrep, hweak, hweak2, hnorm.le.trans hb⟩

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace ENNReal

noncomputable section

abbrev H2Ambient (D : Domain1D) (T : ℝ) [Fact (0 < T)] :=
  PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 (cylMeasure D T))

/-- The two weak time differentiation identities in the threefold L² product. -/
def weakH2TimeCylinderSubmodule (D : Domain1D) (T : ℝ) [Fact (0 < T)] :
    Submodule ℂ (H2Ambient D T) where
  carrier := {u | ∀ j : Fin 2, cylWeakTime D T (u j.castSucc) (u j.succ)}
  zero_mem' := by
    change ∀ j : Fin 2, cylWeakTime D T (0 : Lp ℂ 2 (cylMeasure D T)) 0
    intro j φ ψ hφ hψ hd
    simp
  add_mem' := by
    intro u v hu hv j φ ψ hφ hψ hd
    change ⟪cylTest D T φ hφ, u j.succ + v j.succ⟫_ℂ =
      -⟪cylTest D T ψ hψ, u j.castSucc + v j.castSucc⟫_ℂ
    rw [inner_add_right, inner_add_right, hu j φ ψ hφ hψ hd, hv j φ ψ hφ hψ hd, neg_add]
  smul_mem' := by
    intro c u hu j φ ψ hφ hψ hd
    change ⟪cylTest D T φ hφ, c • u j.succ⟫_ℂ = -⟪cylTest D T ψ hψ, c • u j.castSucc⟫_ℂ
    rw [inner_smul_right, inner_smul_right, hu j φ ψ hφ hψ hd, mul_neg]

/-- The weak periodic time differentiation graph is closed in the L² product. -/
theorem weakH2TimeCylinder_isClosed (D : Domain1D) (T : ℝ) [Fact (0 < T)] :
    IsClosed (weakH2TimeCylinderSubmodule D T : Set (H2Ambient D T)) := by
  change IsClosed {u : H2Ambient D T | ∀ j : Fin 2, cylWeakTime D T (u j.castSucc) (u j.succ)}
  simp only [cylWeakTime, Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun φ => isClosed_iInter fun ψ =>
    isClosed_iInter fun hφ => isClosed_iInter fun hψ => isClosed_iInter fun _ => ?_
  exact isClosed_eq
    ((innerSL ℂ (cylTest D T φ hφ)).continuous.comp (PiLp.continuous_apply 2 _ j.succ))
    (((innerSL ℂ (cylTest D T ψ hψ)).continuous.comp (PiLp.continuous_apply 2 _ j.castSucc)).neg)

/-- The complete weak-time graph with the unweighted Euclidean product norm. -/
abbrev WeakH2TimeCylinder (D : Domain1D) (T : ℝ) [Fact (0 < T)] :=
  ↥(weakH2TimeCylinderSubmodule D T)

instance instCompleteSpaceWeakH2TimeCylinder (D : Domain1D) (T : ℝ) [Fact (0 < T)] :
    CompleteSpace (WeakH2TimeCylinder D T) := (weakH2TimeCylinder_isClosed D T).completeSpace_coe

/-- The three components have equal weight, an equivalent norm to weights `(1,2,1)`. -/
theorem weakH2TimeCylinder_norm_sq {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : WeakH2TimeCylinder D T) : ‖u‖ ^ 2 = ∑ j : Fin 3, ‖u.val j‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = _
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, one_div, Real.rpow_two]
  have h : 0 ≤ ∑ j : Fin 3, ‖u.val j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact Real.rpow_inv_natCast_pow (n := 2) h (by decide)

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace

noncomputable section

private theorem cylMul_memLp (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℝ × AddCircle T → ℂ} (hf : Continuous f) (U : Lp ℂ 2 (cylMeasure D T)) :
    MemLp (fun p => f p * U p) 2 (cylMeasure D T) := by
  have hK : IsCompact (D.closed ×ˢ (univ : Set (AddCircle T))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, _, hM⟩ := (hK.bddAbove_image hf.norm.continuousOn).exists_ge 0
  refine (Lp.memLp U).of_le_mul (c := M) (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable U)) ?_
  have ha : ∀ᵐ x ∂(volume.restrict (Ioc D.a D.b)), x ∈ Ioc D.a D.b :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM _ ⟨p, ⟨Ioc_subset_Icc_self hp, mem_univ _⟩, rfl⟩) (norm_nonneg _)

private def cylMul (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℝ × AddCircle T → ℂ} (hf : Continuous f) (U : Lp ℂ 2 (cylMeasure D T)) :
    Lp ℂ 2 (cylMeasure D T) := (cylMul_memLp D T hf U).toLp _

private theorem cylTest_cylMul (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f φ : ℝ × AddCircle T → ℂ} (hf : Continuous f) (hφ : Continuous φ)
    (U : Lp ℂ 2 (cylMeasure D T)) :
    ⟪cylTest D T φ hφ, cylMul D T hf U⟫_ℂ = ⟪cylTest D T (f * φ) (hf.mul hφ), U⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have h₁ : (cylTest D T φ hφ : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => star (φ p) := MemLp.coeFn_toLp _
  have h₂ : (cylMul D T hf U : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => f p * U p := MemLp.coeFn_toLp _
  have h₃ : (cylTest D T (f * φ) (hf.mul hφ) : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => star ((f * φ) p) := MemLp.coeFn_toLp _
  filter_upwards [h₁, h₂, h₃] with p hp hq hr
  rw [hp, hq, hr, RCLike.inner_apply, RCLike.inner_apply]
  change (f p * U p) * star (star (φ p)) = U p * star (star (f p * φ p))
  rw [star_star, star_star, mul_right_comm (f p), mul_comm (f p * φ p)]

private theorem cylTest_add_left (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f g : ℝ × AddCircle T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    cylTest D T (f + g) (hf.add hg) = cylTest D T f hf + cylTest D T g hg := by
  apply Lp.ext
  have h₁ : (cylTest D T (f + g) (hf.add hg) : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => star ((f + g) p) := MemLp.coeFn_toLp _
  have h₂ : (cylTest D T f hf : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => star (f p) := MemLp.coeFn_toLp _
  have h₃ : (cylTest D T g hg : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => star (g p) := MemLp.coeFn_toLp _
  filter_upwards [h₁, h₂, h₃, Lp.coeFn_add (cylTest D T f hf) (cylTest D T g hg)]
    with p hp hq hr hs
  rw [hp, hs]
  change star (f p + g p) = (cylTest D T f hf) p + (cylTest D T g hg) p
  rw [hq, hr, star_add]

private theorem cylWeakTime_mul (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f ft : ℝ × AddCircle T → ℂ} (hf : Continuous f) (hft : Continuous ft)
    (hd : ∀ x t : ℝ, HasDerivAt (fun s : ℝ => f (x, (s : AddCircle T))) (ft (x, t)) t)
    {U Ut : Lp ℂ 2 (cylMeasure D T)} (hU : cylWeakTime D T U Ut) :
    cylWeakTime D T (cylMul D T hf U) (cylMul D T hft U + cylMul D T hf Ut) := by
  intro φ ψ hφ hψ h
  have hd' (x t : ℝ) : HasDerivAt (fun s : ℝ => (f * φ) (x, (s : AddCircle T)))
      ((ft * φ + f * ψ) (x, t)) t := by
    exact (hd x t).mul (h x t) |>.congr_deriv (by rfl)
  have hh := hU (f * φ) (ft * φ + f * ψ) (hf.mul hφ) ((hft.mul hφ).add (hf.mul hψ)) hd'
  rw [cylTest_add_left D T (hft.mul hφ) (hf.mul hψ), inner_add_left] at hh
  rw [inner_add_right, cylTest_cylMul, cylTest_cylMul, cylTest_cylMul, hh]
  ring

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval

noncomputable section

private def cylFunction (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f : ℝ × AddCircle T → ℂ} (hf : Continuous f) : Lp ℂ 2 (cylMeasure D T) :=
  (cyl_memLp D T hf).toLp f

private theorem cylTest_cylFunction (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f φ : ℝ × AddCircle T → ℂ} (hf : Continuous f) (hφ : Continuous φ) :
    ⟪cylTest D T φ hφ, cylFunction D T hf⟫_ℂ = ∫ p, f p * φ p ∂(cylMeasure D T) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have h₁ : (cylTest D T φ hφ : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => star (φ p) := MemLp.coeFn_toLp _
  have h₂ : (cylFunction D T hf : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T] f := MemLp.coeFn_toLp _
  filter_upwards [h₁, h₂] with p hp hq
  rw [hp, hq, RCLike.inner_apply]
  change f p * star (star (φ p)) = _
  rw [star_star]

private theorem cylWeakTime_of_hasDerivAt (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {f ft : ℝ × AddCircle T → ℂ} (hf : Continuous f) (hft : Continuous ft)
    (hd : ∀ x t : ℝ, HasDerivAt (fun s : ℝ => f (x, (s : AddCircle T))) (ft (x, t)) t) :
    cylWeakTime D T (cylFunction D T hf) (cylFunction D T hft) := by
  intro φ ψ hφ hψ h
  rw [cylTest_cylFunction, cylTest_cylFunction]
  have hA₀ : Continuous (fun p => ft p * φ p) := hft.mul hφ
  have hB₀ : Continuous (fun p => f p * ψ p) := hf.mul hψ
  rw [cylMeasure, integral_prod _ ((cyl_memLp D T hA₀).integrable (by norm_num)),
    integral_prod _ ((cyl_memLp D T hB₀).integrable (by norm_num)), ← integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0,
    zero_add, ← smul_neg]
  congr 1
  let E (t : ℝ) : ℝ × AddCircle T := (x, (t : AddCircle T))
  have hE : Continuous E := continuous_const.prodMk (AddCircle.continuous_mk' T)
  have hA : Continuous (fun t => ft (E t) * φ (E t)) := hA₀.comp hE
  have hB : Continuous (fun t => f (E t) * ψ (E t)) := hB₀.comp hE
  have hderiv (t : ℝ) : HasDerivAt (fun s => f (E s) * φ (E s))
      (ft (E t) * φ (E t) + f (E t) * ψ (E t)) t := (hd x t).mul (h x t)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((hA.add hB).intervalIntegrable 0 T)
  have hper : E T = E 0 := by simp [E]
  rw [hper, sub_self, intervalIntegral.integral_add (hA.intervalIntegrable 0 T)
    (hB.intervalIntegrable 0 T), add_eq_zero_iff_eq_neg] at hI
  exact hI

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function

noncomputable section

private def qlOppositeBoundary (B : BoundaryOp1D) : BoundaryOp1D :=
  { B with g := fun t => -B.g t }

private def qlOpposite (P : QuasilinearParabolic1DProblem) : QuasilinearParabolic1DProblem :=
  { P with
    drift := fun x t z => P.drift x t (-z)
    reaction := fun x t z => -P.reaction x t (-z)
    source := fun x t => -P.source x t
    bcLeft := qlOppositeBoundary P.bcLeft
    bcRight := qlOppositeBoundary P.bcRight }

private def qlOppositeSpace {D f} (J : SpaceJet2On D f) : SpaceJet2On D (fun x => -f x) where
  fx x := -J.fx x
  fxx x := -J.fxx x
  interior_deriv x hx := ⟨(J.interior_deriv x hx).1.neg, (J.interior_deriv x hx).2.neg⟩
  left_deriv := J.left_deriv.neg
  right_deriv := J.right_deriv.neg

private def qlOppositeJet {D T u} (J : WeakParabolicPeriodicOn D T u) :
    WeakParabolicPeriodicOn D T (fun x t => -u x t) where
  continuous := J.continuous.neg
  periodic x hx t := congrArg Neg.neg (J.periodic x hx t)
  space t := qlOppositeSpace (J.space t)
  ut x t := -J.ut x t
  time x hx t := (J.time x hx t).neg

private theorem qlOpposite_order {P : QuasilinearParabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    {U : WeakParabolicPeriodicOn P.dom T u} {V : WeakParabolicPeriodicOn P.dom T v}
    (h : QLPeriodicResidualLE (P := P) U V) :
    QLPeriodicResidualLE (P := qlOpposite P) (qlOppositeJet V) (qlOppositeJet U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t
    have H := h.interior_le x hx t
    unfold QuasilinearParabolic1DProblem.stdResidual at H ⊢
    simp only [qlOppositeJet, WeakParabolicPeriodicOn.ux, WeakParabolicPeriodicOn.uxx,
      qlOppositeSpace, qlOpposite, neg_neg]
    dsimp only [WeakParabolicPeriodicOn.ux, WeakParabolicPeriodicOn.uxx] at H
    linarith only [H]
  · intro t
    have H := h.left_le t
    unfold BoundaryOp1D.evalLeft at H ⊢
    simp only [qlOpposite, qlOppositeBoundary, qlOppositeJet, WeakParabolicPeriodicOn.ux,
      qlOppositeSpace]
    dsimp only [WeakParabolicPeriodicOn.ux] at H
    linarith only [H]
  · intro t
    have H := h.right_le t
    unfold BoundaryOp1D.evalRight at H ⊢
    simp only [qlOpposite, qlOppositeBoundary, qlOppositeJet, WeakParabolicPeriodicOn.ux,
      qlOppositeSpace]
    dsimp only [WeakParabolicPeriodicOn.ux] at H
    linarith only [H]

private theorem qlOpposite_effective {P : QuasilinearParabolic1DProblem} {T : ℝ} {u : ℝ → ℝ → ℝ}
    {U : WeakParabolicPeriodicOn P.dom T u} (he : QLEffectiveStrict P U.ux) :
    QLEffectiveStrict (qlOpposite P) (qlOppositeJet U).ux := by
  intro x hx t z₁ z₂ h
  have H := he x hx t (-z₂) (-z₁) (neg_lt_neg h)
  unfold effectiveDifference at H ⊢
  simp only [WeakParabolicPeriodicOn.ux, qlOppositeJet, qlOppositeSpace, qlOpposite]
  dsimp only [WeakParabolicPeriodicOn.ux] at H
  linarith only [H]

/-- The two one-sided comparisons only require effective monotonicity at the middle jet. -/
theorem quasilinear_periodic_enclosure_of_solution_effective
    {P : QuasilinearParabolic1DProblem} {T : ℝ} {lo u hi : ℝ → ℝ → ℝ}
    (hT : 0 < T) (L : WeakParabolicPeriodicOn P.dom T lo) (U : WeakParabolicPeriodicOn P.dom T u)
    (H : WeakParabolicPeriodicOn P.dom T hi)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hlo : QLPeriodicResidualLE (P := P) L U) (hhi : QLPeriodicResidualLE (P := P) U H)
    (he : QLEffectiveStrict P U.ux) :
    ∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ u x t ∧ u x t ≤ hi x t := by
  intro x hx t
  refine ⟨quasilinear_periodic_comparison hT L U hl hr hlo he x hx t, ?_⟩
  exact neg_le_neg_iff.mp (quasilinear_periodic_comparison (P := qlOpposite P) hT
    (qlOppositeJet H) (qlOppositeJet U) hl hr (qlOpposite_order hhi) (qlOpposite_effective he) x hx t)

end
end M8aRobinQL


namespace M8aRobinQL

open M7a1D Set Function
open scoped NNReal

noncomputable section

/-! ## Self-contained Hermite saturation for the quasilinear problem -/

def qlSatSplice (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ c then f x else g x

private theorem qlSatSplice_hasDerivAt {c x : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (he : f c = g c) (hd : f' c = g' c) : HasDerivAt (qlSatSplice c f g) (qlSatSplice c f' g' x) x := by
  rcases lt_trichotomy x c with h | heq | h
  · rw [qlSatSplice, ite_eq_left h.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact ite_eq_left (show y ≤ c from (mem_Iio.mp hy).le)
  · subst x
    have hl : HasDerivWithinAt (qlSatSplice c f g) (f' c) (Iic c) c :=
      (hf c).hasDerivWithinAt.congr_of_mem (fun y hy => ite_eq_left (show y ≤ c from hy)) (by simp)
    have hr : HasDerivWithinAt (qlSatSplice c f g) (g' c) (Ici c) c :=
      (hg c).hasDerivWithinAt.congr_of_mem (fun y hy => by
        rcases (show c ≤ y from hy).eq_or_lt with rfl | h
        · simpa only [qlSatSplice, ite_eq_left le_rfl] using he
        · exact ite_eq_right h.not_ge) (by simp)
    rw [← hd] at hr
    rw [qlSatSplice, ite_eq_left le_rfl]
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · rw [qlSatSplice, ite_eq_right h.not_ge]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact ite_eq_right (mem_Ioi.mp hy).not_ge

def qlSatPoly : ℕ → ℝ → ℝ
  | 0 => fun s => s - 7*s^5 + 14*s^6 - 10*s^7 + (5/2)*s^8
  | 1 => fun s => 1 - 35*s^4 + 84*s^5 - 70*s^6 + 20*s^7
  | 2 => fun s => -140*s^3 + 420*s^4 - 420*s^5 + 140*s^6
  | 3 => fun s => -420*s^2 + 1680*s^3 - 2100*s^4 + 840*s^5
  | 4 => fun s => -840*s + 5040*s^2 - 8400*s^3 + 4200*s^4
  | _ => fun s => -840 + 10080*s - 25200*s^2 + 16800*s^3

private theorem qlSatPoly_deriv {n : ℕ} (hn : n ≤ 4) (x : ℝ) :
    HasDerivAt (qlSatPoly n) (qlSatPoly (n + 1) x) x := by
  have hd : DifferentiableAt ℝ (qlSatPoly n) x := by
    interval_cases n <;> (simp only [qlSatPoly]; fun_prop)
  convert hd.hasDerivAt using 1
  interval_cases n <;>
    simp (disch := fun_prop) only [qlSatPoly, deriv_fun_add, deriv_fun_sub, deriv_const_mul,
      deriv_pow_field, deriv_id'', deriv_const] <;> norm_num <;> ring

def qlSatRampJet (n : ℕ) : ℝ → ℝ :=
  qlSatSplice 0 (match n with | 0 => id | 1 => fun _ => 1 | _ => fun _ => 0)
    (qlSatSplice 1 (qlSatPoly n) (fun _ => if n = 0 then 1 / 2 else 0))

private theorem qlSatRampJet_deriv {n : ℕ} (hn : n < 4) (x : ℝ) :
    HasDerivAt (qlSatRampJet n) (qlSatRampJet (n + 1) x) x := by
  have hleft := qlSatPoly_deriv (show n ≤ 4 by omega)
  have hg (x : ℝ) : HasDerivAt (qlSatSplice 1 (qlSatPoly n) (fun _ => if n = 0 then 1 / 2 else 0))
      (qlSatSplice 1 (qlSatPoly (n + 1)) (fun _ => if n + 1 = 0 then 1 / 2 else 0) x) x := by
    apply qlSatSplice_hasDerivAt hleft
    · intro y
      simpa only [Nat.succ_ne_zero, ite_false] using hasDerivAt_const y (if n = 0 then 1 / 2 else (0 : ℝ))
    · interval_cases n <;> norm_num [qlSatPoly]
    · interval_cases n <;> norm_num [qlSatPoly]
  refine qlSatSplice_hasDerivAt ?_ hg ?_ ?_
  · intro y
    interval_cases n <;> first | exact hasDerivAt_id y | exact hasDerivAt_const y _
  · interval_cases n <;> norm_num [qlSatSplice, qlSatPoly]
  · interval_cases n <;> norm_num [qlSatSplice, qlSatPoly]

private theorem qlSatRampJet_contDiff {n j : ℕ} (h : n + j ≤ 4) : ContDiff ℝ j (qlSatRampJet n) := by
  induction j generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    by_cases hn : n < 4
    · exact continuous_iff_continuousAt.mpr fun x => (qlSatRampJet_deriv hn x).continuousAt
    have hn' : n = 4 := by omega
    subst n
    apply continuous_iff_continuousAt.mpr
    intro x
    unfold qlSatRampJet
    have hp : Continuous (qlSatPoly 4) :=
      continuous_iff_continuousAt.mpr fun y => (qlSatPoly_deriv (by decide : 4 ≤ 4) y).continuousAt
    have hg : Continuous (qlSatSplice 1 (qlSatPoly 4) (fun _ => 0)) := by
      apply Continuous.piecewise (s := Iic (1 : ℝ)) _ hp continuous_const
      intro y hy
      rw [frontier_Iic, mem_singleton_iff] at hy
      subst y
      norm_num [qlSatPoly]
    have hh : Continuous (qlSatSplice 0 (fun _ => 0) (qlSatSplice 1 (qlSatPoly 4) (fun _ => 0))) := by
      apply Continuous.piecewise (s := Iic (0 : ℝ)) _ continuous_const hg
      intro y hy
      rw [frontier_Iic, mem_singleton_iff] at hy
      subst y
      norm_num [qlSatSplice, qlSatPoly]
    exact hh.continuousAt
  | succ j ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hh := fun x => qlSatRampJet_deriv (n := n) (by omega) x
    refine ⟨fun x => (hh x).differentiableAt, by simp, ?_⟩
    rw [show deriv (qlSatRampJet n) = qlSatRampJet (n + 1) from funext fun x => (hh x).deriv]
    exact ih (by omega)

private theorem qlSatRamp_deriv_bounds (x : ℝ) : 0 ≤ qlSatRampJet 1 x ∧ qlSatRampJet 1 x ≤ 1 := by
  by_cases hx : x ≤ 0
  · simp [qlSatRampJet, qlSatSplice, hx]
  by_cases hx' : x ≤ 1
  · have hm : AntitoneOn (qlSatPoly 1) (Icc (0 : ℝ) 1) := by
      have hdiff : Differentiable ℝ (qlSatPoly 1) := fun x => (qlSatPoly_deriv (by decide : 1 ≤ 4) x).differentiableAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hdiff.continuous.continuousOn hdiff.differentiableOn ?_
      · intro y hy
        rw [interior_Icc] at hy
        rw [(qlSatPoly_deriv (n := 1) (by decide) y).deriv]
        have h : qlSatPoly 2 y = -140 * (y ^ 3 * (1 - y) ^ 3) := by simp only [qlSatPoly]; ring
        rw [h]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (pow_nonneg hy.1.le _) (pow_nonneg (sub_nonneg.mpr hy.2.le) _))
    have h0 : qlSatPoly 1 0 = 1 := by norm_num [qlSatPoly]
    have h1 : qlSatPoly 1 1 = 0 := by norm_num [qlSatPoly]
    simp only [qlSatRampJet, qlSatSplice, ite_eq_right hx, ite_eq_left hx']
    exact ⟨h1 ▸ hm ⟨le_of_not_ge hx, hx'⟩ ⟨zero_le_one, le_rfl⟩ hx',
      h0 ▸ hm ⟨le_rfl, zero_le_one⟩ ⟨le_of_not_ge hx, hx'⟩ (le_of_not_ge hx)⟩
  · simp [qlSatRampJet, qlSatSplice, hx, hx']

private theorem qlSatRamp_mono : Monotone (qlSatRampJet 0) := by
  apply monotone_of_deriv_nonneg
  · exact fun x => (qlSatRampJet_deriv (n := 0) (by decide) x).differentiableAt
  · intro x
    rw [(qlSatRampJet_deriv (n := 0) (by decide) x).deriv]
    exact (qlSatRamp_deriv_bounds x).1

def qlUpperSaturation (M x : ℝ) : ℝ := M + qlSatRampJet 0 (x - M)

private theorem qlUpperSaturation_eq {M x : ℝ} (h : x ≤ M) : qlUpperSaturation M x = x := by
  simp [qlUpperSaturation, qlSatRampJet, qlSatSplice, sub_nonpos.mpr h]

private theorem qlUpperSaturation_bound (M x : ℝ) : qlUpperSaturation M x ≤ M + 1 / 2 := by
  unfold qlUpperSaturation
  by_cases h : x - M ≤ 1
  · have hm := qlSatRamp_mono h
    have h1 : qlSatRampJet 0 1 = 1 / 2 := by norm_num [qlSatRampJet, qlSatSplice, qlSatPoly]
    rw [h1] at hm
    exact add_le_add_right hm M
  · simp [qlSatRampJet, qlSatSplice, h, show ¬ x - M ≤ 0 from fun e => h (e.trans zero_le_one)]

/-- Symmetric Hermite saturation: the ramp has a degree-seven slope and matches
the identity and constant tails through order four. -/
def qlSaturation (M x : ℝ) : ℝ := -qlUpperSaturation M (-qlUpperSaturation M x)

theorem qlSaturation_eq {M x : ℝ} (hx : x ∈ Icc (-M) M) : qlSaturation M x = x := by
  unfold qlSaturation
  rw [qlUpperSaturation_eq hx.2, qlUpperSaturation_eq (neg_le.mp hx.1), neg_neg]

theorem qlSaturation_bound {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |qlSaturation M x| ≤ M + 1 / 2 := by
  apply abs_le.mpr
  constructor
  · exact neg_le_neg (qlUpperSaturation_bound M _)
  · by_cases hx : -qlUpperSaturation M x ≤ M
    · unfold qlSaturation
      rw [qlUpperSaturation_eq hx, neg_neg]
      exact qlUpperSaturation_bound M x
    · have hm : M ≤ qlUpperSaturation M (-qlUpperSaturation M x) := by
        change M ≤ M + qlSatRampJet 0 (-qlUpperSaturation M x - M)
        have hs := qlSatRamp_mono (show 0 ≤ -qlUpperSaturation M x - M by linarith)
        have h0 : qlSatRampJet 0 0 = 0 := by simp [qlSatRampJet, qlSatSplice]
        rw [h0] at hs
        linarith
      unfold qlSaturation
      linarith

private theorem qlUpperSaturation_hasDerivAt (M x : ℝ) :
    HasDerivAt (qlUpperSaturation M) (qlSatRampJet 1 (x - M)) x := by
  have hd := ((qlSatRampJet_deriv (n := 0) (by decide) (x - M)).comp x ((hasDerivAt_id x).sub_const M)).const_add M
  rw [mul_one] at hd
  exact hd

theorem qlSaturation_hasDerivAt (M x : ℝ) :
    ∃ d ∈ Icc (0 : ℝ) 1, HasDerivAt (qlSaturation M) d x := by
  let d1 := qlSatRampJet 1 (x - M)
  let d2 := qlSatRampJet 1 (-qlUpperSaturation M x - M)
  have h1 : 0 ≤ d1 ∧ d1 ≤ 1 := qlSatRamp_deriv_bounds _
  have h2 : 0 ≤ d2 ∧ d2 ≤ 1 := qlSatRamp_deriv_bounds _
  refine ⟨d2 * d1, ⟨mul_nonneg h2.1 h1.1, ?_⟩, ?_⟩
  · nlinarith [mul_nonneg h2.1 (sub_nonneg.mpr h1.2)]
  · have hd := ((qlUpperSaturation_hasDerivAt M (-qlUpperSaturation M x)).comp x
      (qlUpperSaturation_hasDerivAt M x).neg).neg
    rw [mul_neg, neg_neg] at hd
    exact hd

theorem qlSaturation_contDiff (M : ℝ) : ContDiff ℝ 4 (qlSaturation M) := by
  have hR : ContDiff ℝ 4 (qlSatRampJet 0) := by exact_mod_cast qlSatRampJet_contDiff (n := 0) (j := 4) (by decide)
  have h : ContDiff ℝ 4 (qlUpperSaturation M) := by
    show ContDiff ℝ 4 (fun x => M + qlSatRampJet 0 (x - M))
    exact contDiff_const.add (hR.comp (contDiff_id.sub contDiff_const))
  exact (h.comp h.neg).neg

private theorem qlRamp_bound23 {j : ℕ} (hj : j = 2 ∨ j = 3) (x : ℝ) :
    |qlSatRampJet j x| ≤ 3000 := by
  rcases hj with rfl | rfl <;>
    (change |if x ≤ 0 then 0 else if x ≤ 1 then qlSatPoly _ x else 0| ≤ 3000
     split
     · norm_num
     next hx =>
       split
       next hx' =>
         have hx₀ := le_of_not_ge hx
         have hh (n : ℕ) : 0 ≤ x ^ n ∧ x ^ n ≤ 1 := ⟨pow_nonneg hx₀ n, pow_le_one₀ hx₀ hx'⟩
         apply abs_le.mpr
         constructor <;> (first
           | change -(3000 : ℝ) ≤ -140*x^3+420*x^4-420*x^5+140*x^6
           | change -140*x^3+420*x^4-420*x^5+140*x^6 ≤ (3000 : ℝ)
           | change -(3000 : ℝ) ≤ -420*x^2+1680*x^3-2100*x^4+840*x^5
           | change -420*x^2+1680*x^3-2100*x^4+840*x^5 ≤ (3000 : ℝ)) <;>
           linarith only [(hh 2).1,(hh 2).2,(hh 3).1,(hh 3).2,(hh 4).1,(hh 4).2,
             (hh 5).1,(hh 5).2,(hh 6).1,(hh 6).2]
       · norm_num)

/-- For nonnegative radius, the two translated tails do not overlap. This identity
also holds when the central interval collapses to a point. -/
private theorem qlSaturation_split {M : ℝ} (hM : 0 ≤ M) :
    qlSaturation M = fun x => qlUpperSaturation M x - qlUpperSaturation M (-x) - x := by
  funext x
  by_cases hx : x ≤ M
  · simp [qlSaturation, qlUpperSaturation_eq hx]
  · have hnx : -x ≤ M := by linarith [lt_of_not_ge hx]
    have hp : M ≤ qlUpperSaturation M x := by
      change M ≤ M + qlSatRampJet 0 (x - M)
      have hm := qlSatRamp_mono (sub_nonneg.mpr (le_of_not_ge hx) : 0 ≤ x - M)
      have h0 : qlSatRampJet 0 0 = 0 := by simp [qlSatRampJet, qlSatSplice]
      linarith only [hm, h0]
    have hu : -qlUpperSaturation M x ≤ M := by linarith
    simp only [qlSaturation, qlUpperSaturation_eq hu, qlUpperSaturation_eq hnx, neg_neg]
    ring

private theorem qlSaturation_jet23 {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    iteratedDeriv 2 (qlSaturation M) x = qlSatRampJet 2 (x-M) - qlSatRampJet 2 (-x-M) ∧
    iteratedDeriv 3 (qlSaturation M) x = qlSatRampJet 3 (x-M) + qlSatRampJet 3 (-x-M) := by
  have hp (n : ℕ) (hn : n < 4) (y : ℝ) :
      HasDerivAt (fun z => qlSatRampJet n (z-M)) (qlSatRampJet (n+1) (y-M)) y := by
    have H := (qlSatRampJet_deriv hn (y-M)).comp y ((hasDerivAt_id y).sub_const M)
    change HasDerivAt (fun z => qlSatRampJet n (z-M)) (_ * 1) y at H
    rwa [mul_one] at H
  have hm (n : ℕ) (hn : n < 4) (y : ℝ) :
      HasDerivAt (fun z => qlSatRampJet n (-z-M)) (-qlSatRampJet (n+1) (-y-M)) y := by
    have H := (qlSatRampJet_deriv hn (-y-M)).comp y (((hasDerivAt_id y).neg).sub_const M)
    change HasDerivAt (fun z => qlSatRampJet n (-z-M)) (_ * -(1 : ℝ)) y at H
    rwa [mul_neg, mul_one] at H
  have h₁ : iteratedDeriv 1 (qlSaturation M) = fun y =>
      qlSatRampJet 1 (y-M) + qlSatRampJet 1 (-y-M) - 1 := by
    funext y
    rw [iteratedDeriv_one, qlSaturation_split hM]
    have H := (((qlUpperSaturation_hasDerivAt M y).sub
      ((qlUpperSaturation_hasDerivAt M (-y)).comp y (hasDerivAt_id y).neg)).sub
        (hasDerivAt_id y)).deriv
    change deriv (fun z => qlUpperSaturation M z - qlUpperSaturation M (-z) - z) y =
      _ - _ * -(1 : ℝ) - 1 at H
    simpa only [mul_neg, mul_one, sub_neg_eq_add] using H
  have h₂ : iteratedDeriv 2 (qlSaturation M) = fun y =>
      qlSatRampJet 2 (y-M) - qlSatRampJet 2 (-y-M) := by
    funext y
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, h₁]
    exact (((hp 1 (by decide) y).add (hm 1 (by decide) y)).sub_const 1).deriv
  refine ⟨congrFun h₂ x, ?_⟩
  rw [show (3 : ℕ) = 2+1 by rfl, iteratedDeriv_succ, h₂]
  have H := ((hp 2 (by decide) x).sub (hm 2 (by decide) x)).deriv
  change deriv (fun y => qlSatRampJet 2 (y-M) - qlSatRampJet 2 (-y-M)) x = _ - -_ at H
  simpa only [sub_neg_eq_add] using H

/-- Uniform second- and third-derivative budget for the Hermite saturation. -/
def qlSatDerivBound : ℝ := 6000

theorem qlSaturation_deriv2_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) :
    |iteratedDeriv 2 (qlSaturation M) z| ≤ qlSatDerivBound := by
  rw [(qlSaturation_jet23 hM z).1]
  exact (abs_sub _ _).trans (by
    unfold qlSatDerivBound
    linarith only [qlRamp_bound23 (Or.inl rfl) (z-M), qlRamp_bound23 (Or.inl rfl) (-z-M)])

theorem qlSaturation_deriv3_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) :
    |iteratedDeriv 3 (qlSaturation M) z| ≤ qlSatDerivBound := by
  rw [(qlSaturation_jet23 hM z).2]
  exact (abs_add_le ..).trans (by
    unfold qlSatDerivBound
    linarith only [qlRamp_bound23 (Or.inr rfl) (z-M), qlRamp_bound23 (Or.inr rfl) (-z-M)])

private theorem qlSatDerivBound_nonneg : 0 ≤ qlSatDerivBound := by norm_num [qlSatDerivBound]

/-- The linear correction preserves the positive slope beyond the sampling box. -/
def qlTruncatedReaction (r : ℝ → ℝ → ℝ → ℝ) (r0 M x t v : ℝ) : ℝ :=
  r x t (qlSaturation M v) + r0 * (v - qlSaturation M v)

private theorem qlTruncatedReaction_eq (r : ℝ → ℝ → ℝ → ℝ) (r0 : ℝ) {M x t v : ℝ}
    (hv : v ∈ Icc (-M) M) : qlTruncatedReaction r r0 M x t v = r x t v := by
  simp [qlTruncatedReaction, qlSaturation_eq hv]

private theorem qlTruncatedReaction_hasDerivAt {r : ℝ → ℝ → ℝ → ℝ} {r0 R M x t : ℝ} (hM : 0 ≤ M)
    (hs : ∀ z ∈ Icc (-(M + 1 / 2)) (M + 1 / 2),
      ∃ d ∈ Icc r0 R, HasDerivAt (r x t) d z) (v : ℝ) :
    ∃ d ∈ Icc r0 R, HasDerivAt (qlTruncatedReaction r r0 M x t) d v := by
  obtain ⟨a, ha, hda⟩ := qlSaturation_hasDerivAt M v
  obtain ⟨b, hb, hdb⟩ := hs _ (abs_le.mp (qlSaturation_bound hM v))
  refine ⟨b * a + r0 * (1 - a), ⟨?_, ?_⟩, (hdb.comp v hda).add (((hasDerivAt_id v).sub hda).const_mul r0)⟩
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2),
      mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (hb.1.trans hb.2))]

/-- Keep the linear reaction outside the saturation; only its nonlinear part is clipped. -/
def quasilinearSaturated (P : QuasilinearParabolic1DProblem) (r₀ M : ℝ) :
    QuasilinearParabolic1DProblem :=
  { P with
    reaction := qlTruncatedReaction P.reaction r₀ M
    drift := fun x t z => P.drift x t (qlSaturation M z) }

private theorem qlSaturated_residual_eq {P : QuasilinearParabolic1DProblem} {M r₀ x t z zt zx zxx : ℝ}
    (hz : z ∈ Icc (-M) M) :
    (quasilinearSaturated P r₀ M).stdResidual x t z zt zx zxx = P.stdResidual x t z zt zx zxx := by
  simp only [quasilinearSaturated, QuasilinearParabolic1DProblem.stdResidual,
    qlSaturation_eq hz, qlTruncatedReaction_eq _ _ hz]

private theorem qlSaturation_lipschitz (M : ℝ) : LipschitzWith 1 (qlSaturation M) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · exact (qlSaturation_contDiff M).differentiable (by decide)
  · intro x
    obtain ⟨d, hd, hx⟩ := qlSaturation_hasDerivAt M x
    rw [hx.deriv]
    exact_mod_cast (show ‖d‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg hd.1]
      exact hd.2)

private theorem qlSaturated_slope {r : ℝ → ℝ → ℝ → ℝ} {M r₀ Λ x t : ℝ} (hM : 0 ≤ M)
    (hs : ∀ z ∈ Icc (-(M + 1/2)) (M + 1/2),
      ∃ d ∈ Icc r₀ Λ, HasDerivAt (r x t) d z) {v w : ℝ} (h : w ≤ v) :
    r₀ * (v - w) ≤ qlTruncatedReaction r r₀ M x t v - qlTruncatedReaction r r₀ M x t w := by
  let F y := qlTruncatedReaction r r₀ M x t y - r₀ * y
  have hd y : ∃ d, 0 ≤ d ∧ HasDerivAt F d y := by
    obtain ⟨e, he, hy⟩ := qlTruncatedReaction_hasDerivAt hM hs y
    exact ⟨e - r₀, sub_nonneg.mpr he.1, hy.sub ((hasDerivAt_id y).const_mul r₀) |>.congr_deriv (by ring)⟩
  have mono : Monotone F := monotone_of_deriv_nonneg (fun y => ((hd y).choose_spec.2).differentiableAt)
    (fun y => ((hd y).choose_spec.2.deriv).symm ▸ (hd y).choose_spec.1)
  have H := mono h
  dsimp only [F] at H
  linarith only [H]

/-- Effective strict monotonicity of the saturated equation from the slope and drift budget. -/
theorem quasilinearSaturated_effective {P : QuasilinearParabolic1DProblem} {M r₀ Λ K : ℝ}
    {B : ℝ≥0} {q : ℝ → ℝ → ℝ} (hM : 0 ≤ M)
    (hs : ∀ x ∈ P.dom.interior, ∀ t z, z ∈ Icc (-(M + 1/2)) (M + 1/2) →
      ∃ d ∈ Icc r₀ Λ, HasDerivAt (P.reaction x t) d z)
    (hb : ∀ x ∈ P.dom.interior, ∀ t,
      LipschitzOnWith B (P.drift x t) (Icc (-(M + 1/2)) (M + 1/2)))
    (hq : ∀ x ∈ P.dom.interior, ∀ t, |q x t| ≤ K)
    (hgap : (B : ℝ) * K < r₀) : QLEffectiveStrict (quasilinearSaturated P r₀ M) q := by
  intro x hx t z₁ z₂ hz
  have hσ := (qlSaturation_lipschitz M).dist_le_mul z₁ z₂
  have hB := (hb x hx t).dist_le_mul _ (abs_le.mp (qlSaturation_bound hM z₁))
    _ (abs_le.mp (qlSaturation_bound hM z₂))
  simp only [NNReal.coe_one, one_mul] at hσ
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hz)] at hσ
  simp only [Real.dist_eq] at hB
  have hd := hB.trans (mul_le_mul_of_nonneg_left hσ B.coe_nonneg)
  have hk := mul_nonneg B.coe_nonneg (le_trans (abs_nonneg _) (hq x hx t))
  have hq' := mul_le_mul hd (hq x hx t) (abs_nonneg _) (mul_nonneg B.coe_nonneg (sub_pos.mpr hz).le)
  rw [← abs_mul] at hq'
  have hlow := neg_le_abs ((P.drift x t (qlSaturation M z₁) -
    P.drift x t (qlSaturation M z₂)) * q x t)
  have hg := mul_lt_mul_of_pos_right hgap (sub_pos.mpr hz)
  have hr := qlSaturated_slope hM (hs x hx t) hz.le
  change 0 < (qlTruncatedReaction P.reaction r₀ M x t z₁ - qlTruncatedReaction P.reaction r₀ M x t z₂) +
    (P.drift x t (qlSaturation M z₁) - P.drift x t (qlSaturation M z₂)) * q x t
  nlinarith only [hq', hlow, hr, hg, hk]

end
end M8aRobinQL


namespace M8aRobinQL

open M7a1D Set
open scoped NNReal

/-- The state saturation and its derivatives through order three are globally bounded
and Lipschitz; the corresponding order-four bound controls the final Lipschitz constant. -/
theorem hermiteSaturation_lowerJets_bounded_lipschitz {M : ℝ} (hM : 0 ≤ M) {j : ℕ} (hj : j ≤ 3) :
    ∃ B L : ℝ≥0, (∀ z, |iteratedDeriv j (hermiteSaturation M) z| ≤ (B : ℝ)) ∧
      LipschitzWith L (iteratedDeriv j (hermiteSaturation M)) := by
  have hw : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |iteratedDeriv j (hermiteSaturation M) z| ≤ B := by
    rcases eq_or_ne j 0 with rfl | hj₀
    · exact ⟨M + 1 / 2, by positivity, by simpa only [iteratedDeriv_zero] using hermiteSaturation_bound hM⟩
    · exact hermiteSaturation_iteratedDeriv_bound hM (Nat.pos_of_ne_zero hj₀) (hj.trans (by decide))
  obtain ⟨B, hB, hwb⟩ := hw
  obtain ⟨L, hL, hwl⟩ := hermiteSaturation_iteratedDeriv_bound hM (j := j + 1) (by omega) (by omega)
  refine ⟨⟨B, hB⟩, ⟨L, hL⟩, hwb, ?_⟩
  have hj' : (j : WithTop ℕ∞) < 4 := by exact_mod_cast (show j < 4 by omega)
  apply lipschitzWith_of_nnnorm_deriv_le ((hermiteSaturation_contDiff M).differentiable_iteratedDeriv j hj')
  intro x
  rw [← iteratedDeriv_succ]
  exact_mod_cast (show ‖iteratedDeriv (j + 1) (hermiteSaturation M) x‖ ≤ L by
    simpa only [Real.norm_eq_abs] using hwl x)

end M8aRobinQL


namespace M8aRobinQL

open M7a1D Set Function

/-- The order conditions are written against zero so they do not depend on a chosen solution. -/
structure QLPeriodicBarriers (P : QuasilinearParabolic1DProblem) (T M : ℝ)
    {lo hi : ℝ → ℝ → ℝ} (L : WeakParabolicPeriodicOn P.dom T lo)
    (H : WeakParabolicPeriodicOn P.dom T hi) : Prop where
  lower_range : ∀ x ∈ P.dom.closed, ∀ t, lo x t ∈ Icc (-M) M
  upper_range : ∀ x ∈ P.dom.closed, ∀ t, hi x t ∈ Icc (-M) M
  lower_interior : ∀ x ∈ P.dom.interior, ∀ t,
    P.stdResidual x t (lo x t) (L.ut x t) (L.ux x t) (L.uxx x t) ≤ 0
  upper_interior : ∀ x ∈ P.dom.interior, ∀ t,
    0 ≤ P.stdResidual x t (hi x t) (H.ut x t) (H.ux x t) (H.uxx x t)
  lower_left : ∀ t, P.bcLeft.evalLeft (lo P.dom.a t) (L.ux P.dom.a t) t ≤ 0
  upper_left : ∀ t, 0 ≤ P.bcLeft.evalLeft (hi P.dom.a t) (H.ux P.dom.a t) t
  lower_right : ∀ t, P.bcRight.evalRight (lo P.dom.b t) (L.ux P.dom.b t) t ≤ 0
  upper_right : ∀ t, 0 ≤ P.bcRight.evalRight (hi P.dom.b t) (H.ux P.dom.b t) t

theorem QLPeriodicBarriers.box_nonneg {P : QuasilinearParabolic1DProblem} {T M : ℝ}
    {lo hi : ℝ → ℝ → ℝ} {L : WeakParabolicPeriodicOn P.dom T lo}
    {H : WeakParabolicPeriodicOn P.dom T hi} (hb : QLPeriodicBarriers P T M L H) : 0 ≤ M := by
  obtain ⟨hl, hu⟩ := hb.lower_range P.dom.a ⟨le_rfl, P.dom.hab.le⟩ 0
  linarith

/-- A classical solution of the saturated equation is trapped, solves the original equation,
and is unique among weak periodic solutions in the barrier band. -/
theorem quasilinear_periodic_recover_saturated
    {P : QuasilinearParabolic1DProblem} {T M r₀ : ℝ} {lo u hi : ℝ → ℝ → ℝ}
    (hT : 0 < T) (L : WeakParabolicPeriodicOn P.dom T lo) (H : WeakParabolicPeriodicOn P.dom T hi)
    (hb : QLPeriodicBarriers P T M L H)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (U : ParabolicC21PeriodicOn P.dom T u)
    (hP : ∀ x ∈ P.dom.interior, ∀ t,
      (quasilinearSaturated P r₀ M).stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) = 0)
    (hL : ∀ t, P.bcLeft.evalLeft (u P.dom.a t) (U.ux P.dom.a t) t = 0)
    (hR : ∀ t, P.bcRight.evalRight (u P.dom.b t) (U.ux P.dom.b t) t = 0)
    (he : QLEffectiveStrict (quasilinearSaturated P r₀ M) U.ux) :
    IsQLClassicalPeriodicSolution P T u ∧
      (∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ u x t ∧ u x t ≤ hi x t) ∧
      ∀ v, IsQLWeakPeriodicSolution P T v →
        (∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ v x t ∧ v x t ≤ hi x t) →
        ∀ x ∈ P.dom.closed, ∀ t, v x t = u x t := by
  let S := quasilinearSaturated P r₀ M
  have hlo : QLPeriodicResidualLE (P := S) L U.toWeak := by
    refine ⟨?_, fun t => (hb.lower_left t).trans (hL t).ge, fun t => (hb.lower_right t).trans (hR t).ge⟩
    intro x hx t
    change S.stdResidual x t (lo x t) (L.ut x t) (L.ux x t) (L.uxx x t) ≤
      S.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t)
    rw [hP x hx t, qlSaturated_residual_eq (hb.lower_range x (Ioo_subset_Icc_self hx) t)]
    exact hb.lower_interior x hx t
  have hhi : QLPeriodicResidualLE (P := S) U.toWeak H := by
    refine ⟨?_, fun t => (hL t).le.trans (hb.upper_left t), fun t => (hR t).le.trans (hb.upper_right t)⟩
    intro x hx t
    change S.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) ≤
      S.stdResidual x t (hi x t) (H.ut x t) (H.ux x t) (H.uxx x t)
    rw [hP x hx t, qlSaturated_residual_eq (hb.upper_range x (Ioo_subset_Icc_self hx) t)]
    exact hb.upper_interior x hx t
  have hband := quasilinear_periodic_enclosure_of_solution_effective (P := S)
    hT L U.toWeak H hl hr hlo hhi he
  have hbox {w : ℝ → ℝ → ℝ} (hw : ∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ w x t ∧ w x t ≤ hi x t)
      (x : ℝ) (hx : x ∈ P.dom.interior) (t : ℝ) : w x t ∈ Icc (-M) M := by
    have hx' := Ioo_subset_Icc_self hx
    exact ⟨(hb.lower_range x hx' t).1.trans (hw x hx' t).1, (hw x hx' t).2.trans (hb.upper_range x hx' t).2⟩
  refine ⟨⟨U, ?_, hL, hR⟩, hband, ?_⟩
  · intro x hx t
    exact (qlSaturated_residual_eq (hbox hband x hx t)).symm.trans (hP x hx t)
  · intro v hv hvbox
    obtain ⟨V, hV, hVL, hVR⟩ := hv
    have hv' : IsQLWeakPeriodicSolution S T v :=
      ⟨V, fun x hx t => (qlSaturated_residual_eq (hbox hvbox x hx t)).trans (hV x hx t), hVL, hVR⟩
    exact quasilinear_periodic_uniqueness (P := S) hT hv' ⟨U.toWeak, hP, hL, hR, he⟩ hl hr

end M8aRobinQL


namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle

noncomputable section

def mkWeakH2TimeCylinder {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {U Ut Utt : Lp ℂ 2 (cylMeasure D T)}
    (hU : cylWeakTime D T U Ut) (hUt : cylWeakTime D T Ut Utt) : WeakH2TimeCylinder D T :=
  ⟨WithLp.toLp 2 ![U, Ut, Utt], fun j => by fin_cases j <;> assumption⟩

private theorem cylModes_h2_memGraph {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {Q : ℤ → ℝ → ℂ} (hQ : ∀ n, Continuous (Q n))
    (sQ : AdmitsEnvelope D Q) (sQt : AdmitsEnvelope D (spectrumT T Q))
    (sQtt : Summable fun n => (spaceL2 D (spectrumT T (spectrumT T Q) n)) ^ 2) :
    ∃ U : WeakH2TimeCylinder D T,
      (∀ᵐ p ∂(cylMeasure D T), ∀ t : ℝ, (t : AddCircle T) = p.2 →
        ((U.val 0) p).re = sumMode T Q p.1 t ∧
          ((U.val 1) p).re = sumMode T (spectrumT T Q) p.1 t) ∧
      ‖U.val 2‖ ^ 2 = ∑' n, (spaceL2 D (spectrumT T (spectrumT T Q) n)) ^ 2 := by
  obtain ⟨U, Ut, Utt, hrep, hweak, hweak2, hnorm⟩ := cylModes_h2_weakTime hQ sQ sQt sQtt
  exact ⟨mkWeakH2TimeCylinder hweak hweak2, hrep, hnorm⟩

private theorem robinMode_h2_gradient_graph {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {f V Q : ℤ → ℝ → ℂ}
    (hf : ∀ n, Continuous (f n))
    (hv : ∀ n x, HasDerivAt (V n) (Q n x) x)
    (hq : ∀ n x, HasDerivAt (Q n) ((spectralShift Λ T n * V n x - f n x) / ν) x)
    (hl : ∀ n, modeLeft L (V n D.a) (Q n D.a) = 0)
    (hr : ∀ n, modeRight R (V n D.b) (Q n D.b) = 0)
    (hs : h2TimeSpectrum D T f) :
    ∃ U : WeakH2TimeCylinder D T,
      (∀ᵐ p ∂(cylMeasure D T), ∀ t : ℝ, (t : AddCircle T) = p.2 →
        ((U.val 0) p).re = sumMode T Q p.1 t ∧
          ((U.val 1) p).re = sumMode T (spectrumT T Q) p.1 t) ∧
      ‖U.val 2‖ ^ 2 ≤ (√(2 / (ν * Λ))) ^ 2 *
        (∑' n, ‖timeFrequency T n‖ ^ 4 * (spaceL2 D (f n)) ^ 2) := by
  obtain ⟨U, Ut, Utt, hrep, hweak, hweak2, hnorm⟩ :=
    robinMode_h2_gradient_weakTime hL hR hν hΛ hf hv hq hl hr hs
  exact ⟨mkWeakH2TimeCylinder hweak hweak2, hrep, hnorm⟩

end
end M8aRobinQL


namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval ENNReal

noncomputable section

private theorem cylTest_cylMode_neg (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    (n : ℤ) {f : ℝ → ℂ} (hf : Continuous f) :
    cylTest D T (fun p => star (f p.1) * fourier (-n) p.2)
      ((hf.star.comp continuous_fst).mul ((fourier (-n)).continuous.comp continuous_snd)) =
      cylMode D T n f hf := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (cyl_memLp D T
    (((hf.star.comp continuous_fst).mul ((fourier (-n)).continuous.comp continuous_snd)).star)),
    MemLp.coeFn_toLp (cyl_memLp D T ((hf.comp continuous_fst).mul
      ((fourier n).continuous.comp continuous_snd)))] with p hp hq
  let φ (p : ℝ × AddCircle T) := star (f p.1) * fourier (-n) p.2
  have hφ : Continuous φ := (hf.star.comp continuous_fst).mul
    ((fourier (-n)).continuous.comp continuous_snd)
  change (cylTest D T φ hφ) p = (cylMode D T n f hf) p
  change (cylTest D T φ hφ) p = _ at hp
  change (cylMode D T n f hf) p = _ at hq
  rw [hp, hq]
  change star (star (f p.1) * fourier (-n) p.2) = f p.1 * fourier n p.2
  rw [fourier_neg]
  simp

private theorem cylTest_smul (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {φ : ℝ × AddCircle T → ℂ} (hφ : Continuous φ) (c : ℂ) :
    cylTest D T (fun p => c * φ p) (hφ.const_mul c) = star c • cylTest D T φ hφ := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (cyl_memLp D T (hφ.const_mul c).star),
    Lp.coeFn_smul (star c) (cylTest D T φ hφ),
    MemLp.coeFn_toLp (cyl_memLp D T hφ.star)] with p hp hq hr
  change (cylTest D T _ (hφ.const_mul c)) p = (star c • cylTest D T φ hφ) p
  change (cylTest D T _ (hφ.const_mul c)) p = _ at hp
  change (cylTest D T φ hφ) p = _ at hr
  rw [hp, hq, Pi.smul_apply, hr, smul_eq_mul, star_mul, mul_comm]

private theorem cylWeakTime_mode_pair (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    {u v : Lp ℂ 2 (cylMeasure D T)} (h : cylWeakTime D T u v) (n : ℤ)
    {f : ℝ → ℂ} (hf : Continuous f) :
    ⟪cylMode D T n f hf, v⟫_ℂ = timeFrequency T n * ⟪cylMode D T n f hf, u⟫_ℂ := by
  let φ (p : ℝ × AddCircle T) := star (f p.1) * fourier (-n) p.2
  have hφ : Continuous φ := (hf.star.comp continuous_fst).mul
    ((fourier (-n)).continuous.comp continuous_snd)
  have hd (x t : ℝ) : HasDerivAt (fun s : ℝ => φ (x, (s : AddCircle T)))
      ((-timeFrequency T n) * φ (x, t)) t := by
    convert (hasDerivAt_fourier_neg T n t).const_mul (star (f x)) using 1
    simp only [φ, timeFrequency, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    ring
  have H := h φ _ hφ (hφ.const_mul _) hd
  rw [cylTest_smul D T hφ, show cylTest D T φ hφ = cylMode D T n f hf from
    cylTest_cylMode_neg D T n hf, inner_smul_left, starRingEnd_apply, star_star,
    neg_mul, neg_neg] at H
  exact H

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval ENNReal

noncomputable section

private abbrev robinSpaceMeasure (D : Domain1D) : Measure ℝ := volume.restrict (Ioc D.a D.b)

private def cylSliceCoeff {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) (n : ℤ) (x : ℝ) : ℂ :=
  fourierCoeff (fun t => u (x, t)) n

private theorem cylSliceCoeff_aestronglyMeasurable {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) (n : ℤ) :
    AEStronglyMeasurable (cylSliceCoeff u n) (robinSpaceMeasure D) := by
  unfold cylSliceCoeff fourierCoeff
  exact AEStronglyMeasurable.integral_prod_right'
    (f := fun p : ℝ × AddCircle T => fourier (-n) p.2 * u p)
    ((((fourier (-n)).continuous.comp continuous_snd).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u))

private theorem cylSlice_memLp {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) : ∀ᵐ x ∂robinSpaceMeasure D,
      MemLp (fun t : AddCircle T => u (x, t)) 2 haarAddCircle := by
  have hw := ((Lp.memLp u).integrable_norm_pow (show 2 ≠ (0 : ℕ) by decide)).prod_right_ae
  filter_upwards [(Lp.aestronglyMeasurable u).prodMk_left, hw] with x hm hi
  exact (integrable_norm_rpow_iff hm (by norm_num) (by simp)).1
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hi)

private theorem cylSliceCoeff_parseval_ae {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) : ∀ᵐ x ∂robinSpaceMeasure D,
    HasSum (fun n => ‖cylSliceCoeff u n x‖ ^ 2) (∫ t, ‖u (x, t)‖ ^ 2 ∂haarAddCircle) := by
  filter_upwards [cylSlice_memLp u] with x hx
  have he : (∫ t, ‖(hx.toLp (fun t => u (x,t))) t‖ ^ 2 ∂haarAddCircle) =
      ∫ t, ‖u (x,t)‖ ^ 2 ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with t ht
    rw [ht]
  simpa only [cylSliceCoeff, fourierCoeff_congr_ae hx.coeFn_toLp, he] using
    (hasSum_sq_fourierCoeff (hx.toLp (fun t => u (x,t))))

private theorem cylSliceCoeff_sq_integrable {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) (n : ℤ) :
    Integrable (fun x => ‖cylSliceCoeff u n x‖ ^ 2) (robinSpaceMeasure D) := by
  have hw := ((Lp.memLp u).integrable_norm_pow (show 2 ≠ (0 : ℕ) by decide)).integral_prod_left
  refine hw.mono' ((cylSliceCoeff_aestronglyMeasurable u n).norm.pow 2) ?_
  filter_upwards [cylSliceCoeff_parseval_ae u] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← hx.tsum_eq]
  exact hx.summable.le_tsum n (fun _ _ => sq_nonneg _)

private theorem cylSliceCoeff_memLp {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) (n : ℤ) : MemLp (cylSliceCoeff u n) 2 (robinSpaceMeasure D) := by
  apply (integrable_norm_rpow_iff (cylSliceCoeff_aestronglyMeasurable u n) (by norm_num) (by simp)).1
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using cylSliceCoeff_sq_integrable u n

private theorem cylL2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def f f)
  rw [← integral_re (L2.integrable_inner f f)] at h
  simpa only [← norm_sq_eq_re_inner] using h

private def cylCoeff {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) (n : ℤ) : Lp ℂ 2 (robinSpaceMeasure D) :=
  (cylSliceCoeff_memLp u n).toLp (cylSliceCoeff u n)

private theorem cylCoeff_parseval {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) : HasSum (fun n => ‖cylCoeff u n‖ ^ 2) (‖u‖ ^ 2) := by
  have hf n : (∫ x, ‖cylSliceCoeff u n x‖ ^ 2 ∂robinSpaceMeasure D) = ‖cylCoeff u n‖ ^ 2 := by
    rw [cylL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (cylSliceCoeff_memLp u n)] with x hx
    change (cylCoeff u n) x = _ at hx
    rw [hx]
  have hU : Integrable (fun p => ‖u p‖ ^ 2) (cylMeasure D T) :=
    (Lp.memLp u).integrable_norm_pow (by decide)
  rw [cylL2_norm_sq, integral_prod _ hU, ← funext hf]
  refine hasSum_integral_of_dominated_convergence (fun n x => ‖cylSliceCoeff u n x‖ ^ 2)
    (fun n => (cylSliceCoeff_sq_integrable u n).1) (fun n => ae_of_all _ fun x => ?_)
    ((cylSliceCoeff_parseval_ae u).mono fun _ h => h.summable) ?_ (cylSliceCoeff_parseval_ae u)
  · exact le_of_eq (Real.norm_of_nonneg (sq_nonneg _))
  · exact hU.integral_prod_left.congr ((cylSliceCoeff_parseval_ae u).mono fun _ h => h.tsum_eq.symm)

private theorem cylCoeff_inner {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (cylMeasure D T)) (n : ℤ) {f : ℝ → ℂ} (hf : Continuous f) :
    ⟪(spaceL2_memLp (a := D.a) (b := D.b) hf).toLp f, cylCoeff u n⟫_ℂ =
      ⟪cylMode D T n f hf, u⟫_ℂ := by
  have h_int : Integrable (fun p : ℝ × AddCircle T =>
      star (f p.1) * (fourier (-n) p.2 * u p)) (cylMeasure D T) := by
    refine (L2.integrable_inner (cylMode D T n f hf) u).congr ?_
    have he : (cylMode D T n f hf : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
        fun p => f p.1 * fourier n p.2 := MemLp.coeFn_toLp _
    filter_upwards [he] with p hp
    rw [RCLike.inner_apply, hp, fourier_neg, starRingEnd_apply]
    change u p * star (f p.1 * fourier n p.2) =
      star (f p.1) * (star (fourier n p.2) * u p)
    rw [star_mul]
    ring
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, star (f x) * cylSliceCoeff u n x ∂robinSpaceMeasure D := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (spaceL2_memLp (a := D.a) (b := D.b) hf),
        MemLp.coeFn_toLp (cylSliceCoeff_memLp u n)] with x h₁ h₂
      change (cylCoeff u n) x = _ at h₂
      rw [RCLike.inner_apply, h₁, h₂]
      change cylSliceCoeff u n x * star (f x) = _
      exact mul_comm _ _
    _ = ∫ p : ℝ × AddCircle T, star (f p.1) * (fourier (-n) p.2 * u p) ∂cylMeasure D T := by
      rw [integral_prod _ h_int]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change star (f x) * (∫ t : AddCircle T, fourier (-n) t * u (x,t) ∂haarAddCircle) = _
        exact (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      have he : (cylMode D T n f hf : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
          fun p => f p.1 * fourier n p.2 := MemLp.coeFn_toLp _
      filter_upwards [he] with p hp
      rw [RCLike.inner_apply, hp, fourier_neg, starRingEnd_apply]
      change _ = u p * star (f p.1 * fourier n p.2)
      rw [star_mul]
      ring

private theorem cylCoeff_weakTime {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {u v : Lp ℂ 2 (cylMeasure D T)} (h : cylWeakTime D T u v) (n : ℤ) :
    cylCoeff v n = timeFrequency T n • cylCoeff u n := by
  let E := Lp ℂ 2 (robinSpaceMeasure D)
  let w : E := cylCoeff v n - timeFrequency T n • cylCoeff u n
  have hw (f : ℝ → ℂ) (hf : Continuous f) :
      ⟪(spaceL2_memLp (a := D.a) (b := D.b) hf).toLp f, w⟫_ℂ = 0 := by
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right, cylCoeff_inner v n hf, cylCoeff_inner u n hf,
      cylWeakTime_mode_pair D T h n hf, sub_self]
  have hd := BoundedContinuousFunction.toLp_denseRange (p := 2) ℂ
    (robinSpaceMeasure D) ℂ (by simp)
  have he : ∀ a : E, ⟪w, a⟫_ℂ = 0 := by
    intro a
    refine hd.induction_on (p := fun a : E => ⟪w, a⟫_ℂ = 0) a
      (isClosed_eq (innerSL ℂ w).continuous continuous_const) ?_
    intro f
    rw [← inner_conj_symm, show ⟪(BoundedContinuousFunction.toLp 2
      (robinSpaceMeasure D) ℂ) f, w⟫_ℂ = 0 from hw f f.continuous, map_zero]
  exact sub_eq_zero.mp (show w = 0 from inner_self_eq_zero.mp (he w))

private theorem cylGraph_coeff {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : WeakH2TimeCylinder D T) (n : ℤ) (j : Fin 3) :
    cylCoeff (u.val j) n = timeFrequency T n ^ j.val • cylCoeff (u.val 0) n := by
  have hw (i : Fin 2) : cylCoeff (u.val i.succ) n =
      timeFrequency T n • cylCoeff (u.val i.castSucc) n :=
    cylCoeff_weakTime (u.property i) n
  have h₁ : cylCoeff (u.val 1) n = timeFrequency T n • cylCoeff (u.val 0) n := hw 0
  have h₂ : cylCoeff (u.val 2) n = timeFrequency T n • cylCoeff (u.val 1) n := hw 1
  fin_cases j
  · simp
  · simpa using h₁
  · change cylCoeff (u.val (2 : Fin 3)) n = timeFrequency T n ^ 2 • cylCoeff (u.val 0) n
    simpa only [h₁, smul_smul, pow_two] using h₂

private theorem cylGraph_parseval {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : WeakH2TimeCylinder D T) :
    HasSum (fun n => (1 + ‖timeFrequency T n‖ ^ 2 + ‖timeFrequency T n‖ ^ 4) *
      ‖cylCoeff (u.val 0) n‖ ^ 2) (‖u‖ ^ 2) := by
  have h := ((cylCoeff_parseval (u.val 0)).add (cylCoeff_parseval (u.val 1))).add
    (cylCoeff_parseval (u.val 2))
  rw [weakH2TimeCylinder_norm_sq, Fin.sum_univ_three]
  refine h.congr_fun (fun n => ?_)
  rw [cylGraph_coeff u n 1, cylGraph_coeff u n 2, norm_smul, norm_smul,
    norm_pow, norm_pow]
  change _ = ‖cylCoeff (u.val 0) n‖ ^ 2 +
    (‖timeFrequency T n‖ ^ 1 * ‖cylCoeff (u.val 0) n‖) ^ 2 +
    (‖timeFrequency T n‖ ^ 2 * ‖cylCoeff (u.val 0) n‖) ^ 2
  ring

private theorem cylGraph_weighted_bound {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : WeakH2TimeCylinder D T) :
    let A n := (h2TimeWeight T n * ‖cylCoeff (u.val 0) n‖) ^ 2
    Summable A ∧ (∑' n, A n) ≤ 2 * ‖u‖ ^ 2 := by
  let A n := (h2TimeWeight T n * ‖cylCoeff (u.val 0) n‖) ^ 2
  let B n := (1 + ‖timeFrequency T n‖ ^ 2 + ‖timeFrequency T n‖ ^ 4) *
    ‖cylCoeff (u.val 0) n‖ ^ 2
  have hB : HasSum B (‖u‖ ^ 2) := cylGraph_parseval u
  have hle n : A n ≤ 2 * B n := by
    dsimp only [A, B, h2TimeWeight]
    have hp := sq_nonneg (‖cylCoeff (u.val 0) n‖)
    have hq := sq_nonneg (‖timeFrequency T n‖ ^ 2 * ‖cylCoeff (u.val 0) n‖)
    nlinarith only [hp, hq]
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg (h2TimeWeight T n *
    ‖cylCoeff (u.val 0) n‖)) hle (hB.summable.mul_left 2)
  refine ⟨hs, ?_⟩
  rw [← hB.tsum_eq, ← tsum_mul_left]
  exact hs.tsum_le_tsum hle (hB.summable.mul_left 2)

private theorem robinSpaceL2_ext (D : Domain1D) {u v : Lp ℂ 2 (robinSpaceMeasure D)}
    (h : ∀ (f : ℝ → ℂ) (hf : Continuous f),
      ⟪(spaceL2_memLp (a := D.a) (b := D.b) hf).toLp f, u⟫_ℂ =
      ⟪(spaceL2_memLp (a := D.a) (b := D.b) hf).toLp f, v⟫_ℂ) : u = v := by
  let E := Lp ℂ 2 (robinSpaceMeasure D)
  let w : E := u - v
  have hd := BoundedContinuousFunction.toLp_denseRange (p := 2) ℂ
    (robinSpaceMeasure D) ℂ (by simp)
  have he : ⟪w, w⟫_ℂ = 0 := by
    refine hd.induction_on (p := fun a : E => ⟪w, a⟫_ℂ = 0) w
      (isClosed_eq (innerSL ℂ w).continuous continuous_const) ?_
    intro f
    rw [← inner_conj_symm]
    change (starRingEnd ℂ) ⟪(spaceL2_memLp (a := D.a) (b := D.b) f.continuous).toLp f,
      u - v⟫_ℂ = 0
    rw [inner_sub_right, h f f.continuous, sub_self, map_zero]
  exact sub_eq_zero.mp (show w = 0 from inner_self_eq_zero.mp he)

private theorem cylCoeff_mode {D : Domain1D} {T : ℝ} [Fact (0 < T)] {f : ℝ → ℂ}
    (hf : Continuous f) (j n : ℤ) : cylCoeff (cylMode D T j f hf) n =
    if n = j then (spaceL2_memLp (a := D.a) (b := D.b) hf).toLp f else 0 := by
  classical
  apply robinSpaceL2_ext D
  intro g hg
  rw [cylCoeff_inner _ n hg, cylMode_inner D T hg hf]
  by_cases h : n = j
  · subst j
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, orthonormal_fourier.1 n, L2.inner_def,
      intervalIntegral.integral_of_le D.hab.le]
    norm_num only [one_pow, mul_one, Complex.ofReal_one, RCLike.ofReal_one]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (spaceL2_memLp (a := D.a) (b := D.b) hg),
      MemLp.coeFn_toLp (spaceL2_memLp (a := D.a) (b := D.b) hf)] with x hx hy
    rw [hx, hy]
  · rw [ite_eq_right h, orthonormal_fourier.2 h, mul_zero, inner_zero_right]

private def cylCoeffLinear {D : Domain1D} {T : ℝ} [Fact (0 < T)] (n : ℤ) :
    Lp ℂ 2 (cylMeasure D T) →ₗ[ℂ] Lp ℂ 2 (robinSpaceMeasure D) where
  toFun u := cylCoeff u n
  map_add' u v := by
    apply robinSpaceL2_ext D
    intro f hf
    rw [cylCoeff_inner _ n hf, inner_add_right, inner_add_right, cylCoeff_inner _ n hf,
      cylCoeff_inner _ n hf]
  map_smul' c u := by
    apply robinSpaceL2_ext D
    intro f hf
    rw [cylCoeff_inner _ n hf, RingHom.id_apply, inner_smul_right, inner_smul_right,
      cylCoeff_inner _ n hf]

private def cylModeGraph (D : Domain1D) (T : ℝ) [Fact (0 < T)]
    (n : ℤ) (f : ℝ → ℂ) (hf : Continuous f) : WeakH2TimeCylinder D T :=
  mkWeakH2TimeCylinder
    (fun _ _ hφ hψ hd => cylMode_time_ibp D T hf n hφ hψ hd)
    (fun _ _ hφ hψ hd => cylMode_time_ibp D T (hf.mul_const (timeFrequency T n)) n hφ hψ hd)

private theorem cylCoeff_modeGraph_sum {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (s : Finset ℤ) {f : ℤ → ℝ → ℂ} (hf : ∀ n, Continuous (f n)) (n : ℤ) :
    cylCoeff ((∑ j ∈ s, cylModeGraph D T j (f j) (hf j)).val 0) n =
    if n ∈ s then (spaceL2_memLp (a := D.a) (b := D.b) (hf n)).toLp (f n) else 0 := by
  classical
  let E := Lp ℂ 2 (cylMeasure D T)
  let eval : WeakH2TimeCylinder D T →ₗ[ℂ] E :=
    { toFun := fun u => u.val 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A := (cylCoeffLinear (D := D) (T := T) n).comp eval
  change A (∑ j ∈ s, cylModeGraph D T j (f j) (hf j)) = _
  rw [map_sum]
  have h (j : ℤ) : A (cylModeGraph D T j (f j) (hf j)) =
      if j = n then (spaceL2_memLp (a := D.a) (b := D.b) (hf n)).toLp (f n) else 0 := by
    change cylCoeff (cylMode D T j (f j) (hf j)) n = _
    by_cases h : j = n
    · subst j
      rw [cylCoeff_mode (hf n), ite_eq_left rfl]
    · rw [cylCoeff_mode (hf j), ite_eq_right (Ne.symm h), ite_eq_right h]
  simp_rw [h]
  rw [Finset.sum_ite_eq']

private theorem cylModeGraph_sum_dense {D : Domain1D} {T : ℝ} [Fact (0 < T)] :
    Dense {g : WeakH2TimeCylinder D T | ∃ (s : Finset ℤ) (f : ℤ → ℝ → ℂ)
      (hf : ∀ n, Continuous (f n)), g = ∑ n ∈ s, cylModeGraph D T n (f n) (hf n)} := by
  classical
  intro u
  apply Metric.mem_closure_iff.2
  intro ε hε
  let w (n : ℤ) := 1 + ‖timeFrequency T n‖ ^ 2 + ‖timeFrequency T n‖ ^ 4
  let A (n : ℤ) := w n * ‖cylCoeff (u.val 0) n‖ ^ 2
  obtain ⟨s, hs'⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero A)).2 _
    (show 0 < ε ^ 2 / 2 by positivity)).exists
  let S := 1 + ∑ n ∈ s, w n
  have hS : 0 < S := by
    have H := Finset.sum_nonneg (f := w) (s := s) (fun n _ => by dsimp [w]; positivity)
    dsimp [S]
    linarith
  let e := min 1 (ε ^ 2 / (2 * S))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have hd := BoundedContinuousFunction.toLp_denseRange (p := 2) ℂ
    (robinSpaceMeasure D) ℂ (by simp)
  have hh n := hd.exists_dist_lt (cylCoeff (u.val 0) n) he
  choose f hf using hh
  let g : WeakH2TimeCylinder D T := ∑ n ∈ s,
    cylModeGraph D T n (f n) (f n).continuous
  refine ⟨g, ⟨s, fun n => f n, fun n => (f n).continuous, rfl⟩, ?_⟩
  let B (n : ℤ) := w n * ‖cylCoeff ((u - g).val 0) n‖ ^ 2
  have hB : HasSum B (‖u - g‖ ^ 2) := cylGraph_parseval (u - g)
  have hcoeff n : cylCoeff ((u - g).val 0) n =
      cylCoeff (u.val 0) n - if n ∈ s then
        BoundedContinuousFunction.toLp 2 (robinSpaceMeasure D) ℂ (f n) else 0 := by
    change cylCoeffLinear n (u.val 0 - g.val 0) = _
    rw [map_sub]
    change cylCoeff (u.val 0) n - cylCoeff (g.val 0) n = _
    rw [cylCoeff_modeGraph_sum]
    by_cases hn : n ∈ s
    · simp only [ite_eq_left hn]
      rfl
    · simp only [ite_eq_right hn]
  have hcomp : (∑' n : {n : ℤ // n ∉ s}, B n) = ∑' n : {n : ℤ // n ∉ s}, A n := by
    apply tsum_congr
    intro n
    dsimp only [B, A]
    rw [hcoeff, ite_eq_right n.property, sub_zero]
  have hsum : ∑ n ∈ s, B n ≤ ε ^ 2 / 2 := by
    have hbound n (hn : n ∈ s) : B n ≤ w n * e := by
      have H := hf n
      rw [dist_eq_norm] at H
      have H₀ : ‖cylCoeff (u.val 0) n -
          BoundedContinuousFunction.toLp 2 (robinSpaceMeasure D) ℂ (f n)‖ ≤ 1 :=
        H.le.trans (min_le_left _ _)
      unfold B
      rw [hcoeff, ite_eq_left hn]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [w]; positivity)
      have hm := mul_le_mul_of_nonneg_left H₀ (norm_nonneg
        (cylCoeff (u.val 0) n - BoundedContinuousFunction.toLp 2 (robinSpaceMeasure D) ℂ (f n)))
      rw [← pow_two, mul_one] at hm
      exact hm.trans H.le
    calc
      _ ≤ ∑ n ∈ s, w n * e := Finset.sum_le_sum hbound
      _ = (∑ n ∈ s, w n) * e := (Finset.sum_mul ..).symm
      _ ≤ S * e := mul_le_mul_of_nonneg_right (by dsimp [S]; linarith) he.le
      _ ≤ S * (ε ^ 2 / (2 * S)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hS.le
      _ = _ := by field_simp
  have H := hB.summable.sum_add_tsum_subtype_compl s
  rw [hB.tsum_eq, hcomp] at H
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ (n := 2) hε.le (by linarith only [H, hsum, hs'])

end
end M8aRobinQL


namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval ENNReal NNReal Topology

noncomputable section

abbrev CylLp (D : Domain1D) (T : ℝ) [Fact (0 < T)] := Lp ℂ 2 (cylMeasure D T)

private def cylReCLM : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

private def cylReLp {D : Domain1D} {T : ℝ} [Fact (0 < T)] :
    CylLp D T →L[ℝ] CylLp D T := cylReCLM.compLpL 2 _

private theorem cylReLp_ae {D : Domain1D} {T : ℝ} [Fact (0 < T)] (u : CylLp D T) :
    (cylReLp u : CylLp D T) =ᵐ[cylMeasure D T] fun p => ((u p).re : ℂ) :=
  cylReCLM.coeFn_compLp u

private theorem cylReLp_norm {D : Domain1D} {T : ℝ} [Fact (0 < T)] (u : CylLp D T) :
    ‖cylReLp u‖ ≤ ‖u‖ := by
  have h : ‖cylReCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    change ‖((z.re : ℝ) : ℂ)‖ ≤ 1 * ‖z‖
    simpa only [one_mul, Complex.norm_real, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  refine (cylReCLM.norm_compLp_le u).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg u)

private theorem cylReLp_test {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : CylLp D T) {φ : ℝ × AddCircle T → ℂ} (hφ : Continuous φ) :
    ⟪cylTest D T φ hφ, cylReLp u⟫_ℂ =
      (⟪cylTest D T φ hφ, u⟫_ℂ +
        star ⟪cylTest D T (fun p => star (φ p)) hφ.star, u⟫_ℂ) / 2 := by
  let μ := cylMeasure D T
  let a := cylTest D T φ hφ
  let b := cylTest D T (fun p => star (φ p)) hφ.star
  have hnorm (ψ : CylLp D T) : Integrable (fun p => u p * star (ψ p)) μ :=
    L2.integrable_inner ψ u
  change (∫ p, cylReLp u p * star (a p) ∂μ) =
    ((∫ p, u p * star (a p) ∂μ) + (starRingEnd ℂ) (∫ p, u p * star (b p) ∂μ)) / 2
  have hb : Integrable (fun p => (starRingEnd ℂ) (u p * star (b p))) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hnorm b)
  rw [← integral_conj, ← integral_add (hnorm a) hb, ← integral_div]
  apply integral_congr_ae
  have ha : (a : ℝ × AddCircle T → ℂ) =ᵐ[μ] fun p => star (φ p) := MemLp.coeFn_toLp _
  have hb' : (b : ℝ × AddCircle T → ℂ) =ᵐ[μ] fun p => star (star (φ p)) := MemLp.coeFn_toLp _
  filter_upwards [cylReLp_ae u, ha, hb'] with p hp h₁ h₂
  change cylReLp u p * star (a p) = (u p * star (a p) + star (u p * star (b p))) / 2
  rw [h₁, h₂, hp, star_star, star_mul, star_star]
  have he : u p + star (u p) = 2 * ((u p).re : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  linear_combination -(φ p) / 2 * he

private theorem cylWeakTime_re {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {u v : CylLp D T} (h : cylWeakTime D T u v) : cylWeakTime D T (cylReLp u) (cylReLp v) := by
  intro φ ψ hφ hψ hd
  have hs (x t : ℝ) : HasDerivAt (fun s : ℝ => star (φ (x, (s : AddCircle T))))
      (star (ψ (x, (t : AddCircle T)))) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd x t)
  rw [cylReLp_test v hφ, cylReLp_test u hψ, h φ ψ hφ hψ hd,
    h (fun p => star (φ p)) (fun p => star (ψ p)) hφ.star hψ.star hs, star_neg, ← neg_add, neg_div]

private def cylReGraph {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : WeakH2TimeCylinder D T) : WeakH2TimeCylinder D T :=
  ⟨WithLp.toLp 2 (fun j => cylReLp (u.val j)), fun j => cylWeakTime_re (u.property j)⟩

private theorem cylReGraph_norm {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : WeakH2TimeCylinder D T) : ‖cylReGraph u‖ ≤ ‖u‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg u)
  rw [weakH2TimeCylinder_norm_sq, weakH2TimeCylinder_norm_sq]
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (cylReLp_norm (u.val j)) 2

private theorem robinSpace_norm_toLp (D : Domain1D) {f : ℝ → ℂ} (hf : Continuous f) :
    ‖(spaceL2_memLp (a := D.a) (b := D.b) hf).toLp f‖ = spaceL2 D f := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (spaceL2_nonneg _ _), cylL2_norm_sq,
    spaceL2_sq, intervalIntegral.integral_of_le D.hab.le]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (spaceL2_memLp (a := D.a) (b := D.b) hf)] with x hx
  rw [hx]

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval ENNReal NNReal Topology

noncomputable section

private def CylCoeffRep {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (u : WeakH2TimeCylinder D T) (f : ℤ → ℝ → ℂ) :=
  ∀ n, ∃ hf : Continuous (f n), cylCoeff (u.val 0) n =
    (spaceL2_memLp (a := D.a) (b := D.b) hf).toLp (f n)

private theorem cylCoeffRep_norm {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {u : WeakH2TimeCylinder D T} {f : ℤ → ℝ → ℂ} (h : CylCoeffRep u f) (n : ℤ) :
    ‖cylCoeff (u.val 0) n‖ = spaceL2 D (f n) := by
  obtain ⟨hf, hh⟩ := h n
  rw [hh, robinSpace_norm_toLp D hf]

private theorem cylCoeffRep_spectrum {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {u : WeakH2TimeCylinder D T} {f : ℤ → ℝ → ℂ} (h : CylCoeffRep u f) :
    h2TimeSpectrum D T f ∧ h2TimeSpectrumNorm D T f ≤ √2 * ‖u‖ := by
  obtain ⟨hs, hb⟩ := cylGraph_weighted_bound u
  simp_rw [cylCoeffRep_norm h] at hs hb
  refine ⟨hs, ?_⟩
  unfold h2TimeSpectrumNorm
  calc
    _ ≤ √(2 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hb
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg u)]

private theorem cylCoeffRep_dense {D : Domain1D} {T : ℝ} [Fact (0 < T)] :
    Dense {u : WeakH2TimeCylinder D T | ∃ f, CylCoeffRep u f} := by
  classical
  apply (cylModeGraph_sum_dense (D := D) (T := T)).mono
  rintro _ ⟨s, f, hf, rfl⟩
  refine ⟨fun n => if n ∈ s then f n else 0, fun n => ?_⟩
  rw [cylCoeff_modeGraph_sum]
  dsimp only
  split_ifs
  · exact ⟨hf n, rfl⟩
  · exact ⟨continuous_const, (MemLp.toLp_zero _).symm⟩

private structure RobinModePair (D : Domain1D) (L R : BoundaryOp1D)
    (ν Λ T : ℝ) (f : ℤ → ℝ → ℂ) where
  v : ℤ → ℝ → ℂ
  q : ℤ → ℝ → ℂ
  space : ∀ n x, HasDerivAt (v n) (q n x) x
  space2 : ∀ n x, HasDerivAt (q n) ((spectralShift Λ T n * v n x - f n x) / ν) x
  left : ∀ n, modeLeft L (v n D.a) (q n D.a) = 0
  right : ∀ n, modeRight R (v n D.b) (q n D.b) = 0

private theorem robinModePair_nonempty {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    {f : ℤ → ℝ → ℂ} (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) (hf : ∀ n, Continuous (f n)) :
    Nonempty (RobinModePair D L R ν Λ T f) := by
  have hsolve (n : ℤ) : ∃ v q : ℝ → ℂ,
      (∀ x, HasDerivAt v (q x) x) ∧
      (∀ x, HasDerivAt q ((spectralShift Λ T n * v x - f n x) / ν) x) ∧
      modeLeft L (v D.a) (q D.a) = 0 ∧ modeRight R (v D.b) (q D.b) = 0 := by
    have hz : 0 < ((spectralShift Λ T n) / (ν : ℂ)).re := by
      simpa only [Complex.div_ofReal_re, spectralShift_re] using div_pos hΛ hν
    obtain ⟨v,q,hv,hq,hl,hr⟩ := robin_spatial_mode_exists D L R hL hR hz
      ((hf n).neg.div_const (ν : ℂ)) 0 0
    exact ⟨v, q, hv, fun x => by convert hq x using 1; simp only [Pi.neg_apply]; ring, hl, hr⟩
  choose v q hv hq hl hr using hsolve
  exact ⟨⟨v, q, hv, hq, hl, hr⟩⟩

private theorem RobinModePair.bound {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    {f : ℤ → ℝ → ℂ} (P : RobinModePair D L R ν Λ T f)
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) (hf : ∀ n, Continuous (f n)) (n : ℤ) (x : ℝ) (hx : x ∈ D.closed) :
    ‖P.v n x‖ ≤ robinH2_valueConst D ν Λ * spaceL2 D (f n) ∧
    ‖P.q n x‖ ≤ robinH2_gradientConst D ν Λ * spaceL2 D (f n) := by
  have hz : 0 < (spectralShift Λ T n).re := by rwa [spectralShift_re]
  obtain ⟨a,b⟩ := robin_spatial_mode_pointwise_bounds D L R hL hR hν hz (hf n)
    (P.space n) (P.space2 n) (P.left n) (P.right n) hx
  exact ⟨(Real.le_sqrt_of_sq_le a).trans (robinH2_bounds hν hΛ f n).1,
    (Real.le_sqrt_of_sq_le b).trans (robinH2_bounds hν hΛ f n).2⟩

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval ENNReal NNReal Topology

noncomputable section

private theorem robinMode_iterate_bound {D : Domain1D} {T K : ℝ} {a f : ℤ → ℝ → ℂ}
    (h : ∀ n, spaceL2 D (a n) ≤ K * spaceL2 D (f n))
    (n : ℤ) (j : ℕ) :
    spaceL2 D (fun x => a n x * timeFrequency T n ^ j) ^ 2 ≤
      K ^ 2 * (‖timeFrequency T n‖ ^ (2 * j) * spaceL2 D (f n) ^ 2) := by
  have hp := pow_le_pow_left₀ (spaceL2_nonneg _ _) (h n) 2
  simp_rw [mul_comm (a n _), spaceL2_const_mul, norm_pow, mul_pow, ← pow_mul]
  calc
    _ ≤ ‖timeFrequency T n‖ ^ (j * 2) * (K * spaceL2 D (f n)) ^ 2 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [Nat.mul_comm j 2, mul_pow]; ring

private theorem cylModalGraph_exists_bound {D : Domain1D} {T K : ℝ} [Fact (0 < T)]
    {u : WeakH2TimeCylinder D T} {a f : ℤ → ℝ → ℂ} (hK : 0 ≤ K) (hf : CylCoeffRep u f)
    (ha : ∀ n, Continuous (a n)) (h : ∀ n, spaceL2 D (a n) ≤ K * spaceL2 D (f n))
    (he : AdmitsEnvelope D a) (het : AdmitsEnvelope D (spectrumT T a)) :
    ∃ U : WeakH2TimeCylinder D T,
      (∀ j : Fin 3, cylCoeff (U.val j) = fun n =>
        (spaceL2_memLp (a := D.a) (b := D.b)
          ((ha n).mul_const (timeFrequency T n ^ j.val))).toLp
          (fun x => a n x * timeFrequency T n ^ j.val)) ∧
      (∀ᵐ p ∂(cylMeasure D T), ∀ t : ℝ, (t : AddCircle T) = p.2 →
        (U.val 0 p).re = sumMode T a p.1 t ∧
        (U.val 1 p).re = sumMode T (spectrumT T a) p.1 t) ∧
      ‖U‖ ≤ K * ‖u‖ := by
  let P (j : Fin 3) (n : ℤ) := fun x => a n x * timeFrequency T n ^ j.val
  let H (j : Fin 3) (n : ℤ) : Continuous (P j n) := (ha n).mul_const _
  let W (j : Fin 3) (n : ℤ) := ‖timeFrequency T n‖ ^ (2 * j.val) * spaceL2 D (f n) ^ 2
  have hs (j : Fin 3) : HasSum (W j) (‖u.val j‖ ^ 2) := by
    refine (cylCoeff_parseval (u.val j)).congr_fun fun n => ?_
    rw [cylGraph_coeff u n j, norm_smul, norm_pow, cylCoeffRep_norm hf n]
    dsimp only [W]
    rw [mul_pow, ← pow_mul, Nat.mul_comm j.val 2]
  have hb (j : Fin 3) (n : ℤ) : spaceL2 D (P j n) ^ 2 ≤ K ^ 2 * W j n :=
    robinMode_iterate_bound h n j.val
  have hm (j : Fin 3) := cylMode_hasSum D T (H j)
    (Summable.of_nonneg_of_le (fun n => sq_nonneg _) (hb j) ((hs j).summable.mul_left (K ^ 2)))
  choose v hv hn using hm
  have hP (i : Fin 2) (n : ℤ) : P i.succ n = spectrumT T (P i.castSucc) n := by
    funext x
    change a n x * timeFrequency T n ^ (i.val + 1) =
      a n x * timeFrequency T n ^ i.val * timeFrequency T n
    rw [pow_succ, mul_assoc]
  let U : WeakH2TimeCylinder D T := ⟨WithLp.toLp 2 v, fun i => by
    refine cylMode_hasSum_weakTime D T (H i.castSucc) (hv i.castSucc) ?_
    apply (hv i.succ).congr_fun
    intro n
    have heq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hfg : f = g) :
        cylMode D T n f hf = cylMode D T n g hg := by subst g; rfl
    exact heq _ _ (hP i n).symm⟩
  have hcoeff (j : Fin 3) : cylCoeff (U.val j) = fun n =>
      (spaceL2_memLp (a := D.a) (b := D.b) (H j n)).toLp (P j n) := by
    funext n
    let b := (spaceL2_memLp (a := D.a) (b := D.b) (H j n)).toLp (P j n)
    have hb' : HasSum (fun k : ℤ => if k = n then b else 0) b := hasSum_ite_eq n b
    refine ((cylCoeffLinear (D := D) (T := T) n).mkContinuous 1 (fun w => ?_)).hasSum
      (hv j) |>.unique (hb'.congr_fun ?_)
    · change ‖cylCoeff w n‖ ≤ 1 * ‖w‖
      rw [one_mul]
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg w)
      exact (cylCoeff_parseval w).summable.le_tsum n (fun k _ => sq_nonneg _) |>.trans_eq
        (cylCoeff_parseval w).tsum_eq
    · intro k
      change cylCoeff (cylMode D T k (P j k) (H j k)) n = _
      rw [cylCoeff_mode]
      by_cases hk : k = n
      · subst k
        rfl
      · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]
  have h0 : P 0 = a := by funext n x; simp [P]
  have h1 : P 1 = spectrumT T a := by funext n x; simp [P, spectrumT]
  obtain ⟨h0a, h0b⟩ := cylMode_env_hasSum D T (H 0) (h0 ▸ he)
  obtain ⟨h1a, h1b⟩ := cylMode_env_hasSum D T (H 1) (h1 ▸ het)
  rw [h0a.unique (hv 0)] at h0b
  rw [h1a.unique (hv 1)] at h1b
  refine ⟨U, hcoeff, ?_, ?_⟩
  · filter_upwards [h0b, h1b] with p ha' hb' t ht
    exact ⟨h0 ▸ ha' t ht, h1 ▸ hb' t ht⟩
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hK (norm_nonneg u))
    rw [mul_pow, weakH2TimeCylinder_norm_sq U, weakH2TimeCylinder_norm_sq u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    change ‖v j‖ ^ 2 ≤ _
    rw [hn j, ← (hs j).tsum_eq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (hb j)
      (Summable.of_nonneg_of_le (fun n => sq_nonneg _) (hb j) ((hs j).summable.mul_left _))
      ((hs j).summable.mul_left _)

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval ENNReal NNReal Topology

noncomputable section

abbrev RobinClosedCyl (D : Domain1D) (T : ℝ) := D.closed × AddCircle T

instance instCompactSpaceRobinClosed (D : Domain1D) : CompactSpace D.closed :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private def robinModeMap {D : Domain1D} {T : ℝ} (n : ℤ) {f : ℝ → ℂ} (hf : Continuous f) :
    C(RobinClosedCyl D T, ℝ) :=
  ⟨fun p => (f p.1 * fourier n p.2).re, Complex.continuous_re.comp
    ((hf.comp (continuous_subtype_val.comp continuous_fst)).mul ((fourier n).continuous.comp continuous_snd))⟩

private def robinSeriesMap {D : Domain1D} {T : ℝ} (f : ℤ → ℝ → ℂ) (hf : ∀ n, Continuous (f n)) :
    C(RobinClosedCyl D T, ℝ) := ∑' n, robinModeMap (D := D) (T := T) n (hf n)

private theorem robinSeriesMap_apply {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {f : ℤ → ℝ → ℂ} (hf : ∀ n, Continuous (f n)) (he : AdmitsEnvelope D f)
    (x : D.closed) (t : ℝ) :
    robinSeriesMap (T := T) f hf (x, (t : AddCircle T)) = sumMode T f x t := by
  obtain ⟨A, hA, hbound⟩ := he
  have hn n : 0 ≤ A n := (norm_nonneg _).trans (hbound n D.a ⟨le_rfl, D.hab.le⟩)
  have hs : Summable (fun n => ‖robinModeMap (D := D) (T := T) n (hf n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n =>
      (ContinuousMap.norm_le _ (hn n)).2 (fun p => by
        obtain ⟨t, ht⟩ := Quotient.exists_rep p.2
        change (t : AddCircle T) = p.2 at ht
        change ‖(f n p.1 * fourier n p.2).re‖ ≤ _
        rw [← ht]
        rw [← timePhase_eq_fourier]
        exact (norm_realMode T n (f n) p.1 t).trans (hbound n p.1 p.1.property))) hA
  let eval := ContinuousMap.evalCLM (R := ℝ) (M := ℝ) (x, (t : AddCircle T))
  have heval := eval.hasSum hs.of_norm.hasSum
  refine heval.unique ((sumMode_summable ⟨A, hA, hbound⟩ x.property t).hasSum.congr_fun ?_)
  intro n
  change (f n x * fourier n (t : AddCircle T)).re = (f n x * timePhase T n t).re
  rw [timePhase_eq_fourier]

def robinEmbedFactor (T : ℝ) : ℝ := √(∑' n, (h2TimeEmbedWeight T n) ^ 2)

def robinEmbedConst (T K : ℝ) : ℝ := √2 * K * robinEmbedFactor T

private theorem robinSeriesMap_bounds {D : Domain1D} {T K : ℝ} [Fact (0 < T)]
    {u : WeakH2TimeCylinder D T} {a f : ℤ → ℝ → ℂ} (hK : 0 ≤ K) (hf : CylCoeffRep u f)
    (ha : ∀ n, Continuous (a n)) (hab : ∀ n x, x ∈ D.closed → ‖a n x‖ ≤ K * spaceL2 D (f n)) :
    let A := robinSeriesMap (D := D) (T := T) a ha
    let B := robinSeriesMap (D := D) (T := T) (spectrumT T a) (fun n => (ha n).mul_const _)
    AdmitsEnvelope D a ∧ AdmitsEnvelope D (spectrumT T a) ∧
      ‖A‖ ≤ robinEmbedConst T K * ‖u‖ ∧ ‖B‖ ≤ robinEmbedConst T K * ‖u‖ := by
  obtain ⟨hs, hnorm⟩ := cylCoeffRep_spectrum hf
  obtain ⟨he, ht, hpoint⟩ := robinH2_series_continuous (Fact.out : 0 < T) hK hs hab
  have hB : K * h2TimeSpectrumNorm D T f * robinEmbedFactor T ≤ robinEmbedConst T K * ‖u‖ := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hK)
      (Real.sqrt_nonneg (∑' n, (h2TimeEmbedWeight T n) ^ 2))
    dsimp only [robinEmbedConst, robinEmbedFactor]
    convert H using 1; ring
  have hB0 : 0 ≤ robinEmbedConst T K * ‖u‖ := by unfold robinEmbedConst robinEmbedFactor; positivity
  refine ⟨he, ht, (ContinuousMap.norm_le _ hB0).2 ?_, (ContinuousMap.norm_le _ hB0).2 ?_⟩
  · intro ⟨x, p⟩
    obtain ⟨t, rfl⟩ := Quotient.exists_rep p
    rw [robinSeriesMap_apply ha he]
    exact (hpoint x x.property t).1.trans hB
  · intro ⟨x, p⟩
    obtain ⟨t, rfl⟩ := Quotient.exists_rep p
    rw [robinSeriesMap_apply (f := spectrumT T a) (fun n => (ha n).mul_const _) ht]
    exact (hpoint x x.property t).2.trans hB

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval ENNReal NNReal Topology

noncomputable section

private def robinGraphRep {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (U : WeakH2TimeCylinder D T) (A B : C(RobinClosedCyl D T, ℝ)) : Prop :=
  ∀ᵐ p ∂(cylMeasure D T), ∀ hx : p.1 ∈ D.closed,
    U.val 0 p = (A (⟨p.1, hx⟩, p.2) : ℂ) ∧ U.val 1 p = (B (⟨p.1, hx⟩, p.2) : ℂ)

private theorem robinModalSynthesis {D : Domain1D} {T K J : ℝ} [Fact (0 < T)]
    {u : WeakH2TimeCylinder D T} {a f : ℤ → ℝ → ℂ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hf : CylCoeffRep u f) (ha : ∀ n, Continuous (a n))
    (hab : ∀ n x, x ∈ D.closed → ‖a n x‖ ≤ K * spaceL2 D (f n))
    (hL2 : ∀ n, spaceL2 D (a n) ≤ J * spaceL2 D (f n)) :
    let A := robinSeriesMap (T := T) (D := D) a ha
    let B := robinSeriesMap (T := T) (D := D) (spectrumT T a) (fun n => (ha n).mul_const _)
    ∃ U : WeakH2TimeCylinder D T,
      robinGraphRep U A B ∧ ‖U‖ ≤ J * ‖u‖ ∧
      ‖A‖ ≤ robinEmbedConst T K * ‖u‖ ∧ ‖B‖ ≤ robinEmbedConst T K * ‖u‖ ∧
      AdmitsEnvelope D a ∧ AdmitsEnvelope D (spectrumT T a) := by
  obtain ⟨he, ht, h₁, h₂⟩ := robinSeriesMap_bounds hK hf ha hab
  obtain ⟨U, _, hr, hU⟩ := cylModalGraph_exists_bound hJ hf ha hL2 he ht
  refine ⟨cylReGraph U, ?_, (cylReGraph_norm U).trans hU, h₁, h₂, he, ht⟩
  unfold robinGraphRep
  filter_upwards [hr, cylReLp_ae (U.val 0), cylReLp_ae (U.val 1)] with p hp h0 h1 hx
  obtain ⟨t, ht'⟩ := Quotient.exists_rep p.2
  change (t : AddCircle T) = p.2 at ht'
  obtain ⟨hv, hvt⟩ := hp t ht'
  change cylReLp (U.val 0) p = _ ∧ cylReLp (U.val 1) p = _
  rw [h0, h1, hv, hvt, ← ht', robinSeriesMap_apply ha he,
    robinSeriesMap_apply (f := spectrumT T a) (fun n => (ha n).mul_const _) ht]
  exact ⟨rfl, rfl⟩

private theorem robinDenseInverse_exists {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u : WeakH2TimeCylinder D T} {f : ℤ → ℝ → ℂ}
    (hf : CylCoeffRep u f) :
    ∃ (P : RobinModePair D L R ν Λ T f) (U Q : WeakH2TimeCylinder D T)
      (w wt q qt : C(RobinClosedCyl D T, ℝ)),
      robinGraphRep U w wt ∧ robinGraphRep Q q qt ∧
      ‖U‖ ≤ Λ⁻¹ * ‖u‖ ∧ ‖Q‖ ≤ √(2 / (ν * Λ)) * ‖u‖ ∧
      ‖w‖ ≤ robinEmbedConst T (robinH2_valueConst D ν Λ) * ‖u‖ ∧
      ‖wt‖ ≤ robinEmbedConst T (robinH2_valueConst D ν Λ) * ‖u‖ ∧
      ‖q‖ ≤ robinEmbedConst T (robinH2_gradientConst D ν Λ) * ‖u‖ ∧
      ‖qt‖ ≤ robinEmbedConst T (robinH2_gradientConst D ν Λ) * ‖u‖ ∧
      (∀ x : D.closed, ∀ t : ℝ, w (x, t) = sumMode T P.v x t ∧ q (x, t) = sumMode T P.q x t) ∧
      (∀ (x : ℝ) (hx : x ∈ D.closed) (t : ℝ),
        HasDerivWithinAt (fun y => sumMode T P.v y t) (q (⟨x, hx⟩, t)) D.closed x ∧
        HasDerivAt (fun s : ℝ => w (⟨x, hx⟩, (s : AddCircle T))) (wt (⟨x, hx⟩, t)) t ∧
        HasDerivAt (fun s : ℝ => q (⟨x, hx⟩, (s : AddCircle T))) (qt (⟨x, hx⟩, t)) t) ∧
      (∀ t : ℝ, L.alpha * w (⟨D.a, le_rfl, D.hab.le⟩, t) -
          L.beta * q (⟨D.a, le_rfl, D.hab.le⟩, t) = 0) ∧
      (∀ t : ℝ, R.alpha * w (⟨D.b, D.hab.le, le_rfl⟩, t) +
          R.beta * q (⟨D.b, D.hab.le, le_rfl⟩, t) = 0) := by
  have hfc n : Continuous (f n) := (hf n).choose
  obtain ⟨P⟩ := robinModePair_nonempty (D := D) (T := T) hL hR hν hΛ hfc
  have hv n : Continuous (P.v n) := continuous_iff_continuousAt.2 (fun x => (P.space n x).continuousAt)
  have hq n : Continuous (P.q n) := continuous_iff_continuousAt.2 (fun x => (P.space2 n x).continuousAt)
  have hb := P.bound hL hR hν hΛ hfc
  have hL2 := robinMode_h2_l2 hL hR hν hΛ hfc P.space P.space2 P.left P.right
  obtain ⟨U, hU, hUn, hw, hwt, ew, ewt⟩ := robinModalSynthesis (Real.sqrt_nonneg _)
    (inv_nonneg.mpr hΛ.le) hf hv (fun n x hx => (hb n x hx).1) (fun n => (hL2 n).1)
  obtain ⟨Q, hQ, hQn, hq₀, hqt, eq, eqt⟩ := robinModalSynthesis (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hf hq (fun n x hx => (hb n x hx).2) (fun n => (hL2 n).2)
  have hzero : AdmitsEnvelope D (fun _ _ => 0) := ⟨0, summable_zero, by simp⟩
  obtain ⟨_, eL, eR⟩ := robinSeries_satisfies (Λ := Λ) (f := fun n x => spectralShift Λ T n * P.v n x)
    (W := fun _ _ => 0) hν.ne' (fun n x => by simp [spectralShift]) P.left P.right ew eq hzero ewt
  have rw₀ := robinSeriesMap_apply (T := T) hv ew
  have rq₀ := robinSeriesMap_apply (T := T) hq eq
  have rwt := robinSeriesMap_apply (T := T) (f := spectrumT T P.v) (fun n => (hv n).mul_const _) ewt
  have rqt := robinSeriesMap_apply (T := T) (f := spectrumT T P.q) (fun n => (hq n).mul_const _) eqt
  refine ⟨P, U, Q, _, _, _, _, hU, hQ, hUn, hQn, hw, hwt, hq₀, hqt,
    fun x t => ⟨rw₀ x t, rq₀ x t⟩, ?_, ?_, ?_⟩
  · intro x hx t
    rw [rq₀, rwt, rqt]
    exact ⟨sumMode_space P.space hq ew eq hx t,
      (funext (rw₀ ⟨x, hx⟩)).symm ▸ sumMode_time ew ewt hx t,
      (funext (rq₀ ⟨x, hx⟩)).symm ▸ sumMode_time eq eqt hx t⟩
  · intro t
    rw [rw₀, rq₀]
    simpa only [zero_mul, Complex.zero_re, tsum_zero] using eL t
  · intro t
    rw [rw₀, rq₀]
    simpa only [zero_mul, Complex.zero_re, tsum_zero] using eR t

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace Interval ENNReal NNReal Topology

noncomputable section

private theorem cylCoeffRep_sub {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {u v : WeakH2TimeCylinder D T} {f g : ℤ → ℝ → ℂ}
    (hf : CylCoeffRep u f) (hg : CylCoeffRep v g) : CylCoeffRep (u - v) (f - g) := by
  intro n
  obtain ⟨cf, ef⟩ := hf n
  obtain ⟨cg, eg⟩ := hg n
  refine ⟨cf.sub cg, ?_⟩
  change cylCoeffLinear n (u.val 0 - v.val 0) = _
  rw [map_sub, show cylCoeffLinear n (u.val 0) = _ from ef, show cylCoeffLinear n (v.val 0) = _ from eg]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((spaceL2_memLp (a := D.a) (b := D.b) cf).toLp (f n))
      ((spaceL2_memLp (a := D.a) (b := D.b) cg).toLp (g n)),
    (spaceL2_memLp (a := D.a) (b := D.b) cf).coeFn_toLp,
    (spaceL2_memLp (a := D.a) (b := D.b) cg).coeFn_toLp,
    (spaceL2_memLp (a := D.a) (b := D.b) (cf.sub cg)).coeFn_toLp] with x h₁ h₂ h₃ h₄
  change _ = (spaceL2_memLp (a := D.a) (b := D.b) (cf.sub cg)).toLp (f n - g n) x
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃]
  rfl

private theorem cylGraph_ext_zero {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {u v : WeakH2TimeCylinder D T} (h : u.val 0 = v.val 0) : u = v := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext j
  change u.val j = v.val j
  have he : cylCoeff (u.val j) = cylCoeff (v.val j) := by
    funext n
    rw [cylGraph_coeff u n j, cylGraph_coeff v n j, h]
  have hs := (cylCoeff_parseval (u.val j - v.val j)).tsum_eq
  have hz (n : ℤ) : cylCoeff (u.val j - v.val j) n = 0 := by
    change cylCoeffLinear n (u.val j - v.val j) = 0
    rw [map_sub, sub_eq_zero]
    exact congrFun he n
  simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), tsum_zero] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u.val j - v.val j)]))

private def RobinModePair.sub {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    {f g : ℤ → ℝ → ℂ} (P : RobinModePair D L R ν Λ T f) (Q : RobinModePair D L R ν Λ T g) :
    RobinModePair D L R ν Λ T (f - g) where
  v := P.v - Q.v
  q := P.q - Q.q
  space n x := (P.space n x).sub (Q.space n x)
  space2 n x := by
    convert (P.space2 n x).sub (Q.space2 n x) using 1
    simp only [Pi.sub_apply]
    ring
  left n := by
    have H := congrArg₂ (· - ·) (P.left n) (Q.left n)
    simpa only [modeLeft, Pi.sub_apply, sub_zero, mul_sub, sub_sub_sub_comm] using H
  right n := by
    have H := congrArg₂ (· - ·) (P.right n) (Q.right n)
    simpa only [modeRight, Pi.sub_apply, sub_zero, mul_sub, add_sub_add_comm] using H

private theorem robinGraphRep_sub {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {U V : WeakH2TimeCylinder D T} {A B C E : C(RobinClosedCyl D T, ℝ)}
    (hU : robinGraphRep U A B) (hV : robinGraphRep V C E) :
    robinGraphRep (U - V) (A - C) (B - E) := by
  unfold robinGraphRep at *
  filter_upwards [hU, hV, Lp.coeFn_sub (U.val 0) (V.val 0), Lp.coeFn_sub (U.val 1) (V.val 1)] with p hu hv h₀ h₁ hx
  obtain ⟨ha, hb⟩ := hu hx
  obtain ⟨hc, he⟩ := hv hx
  change (U.val 0 - V.val 0) p = _ ∧ (U.val 1 - V.val 1) p = _
  simp only [h₀, h₁, Pi.sub_apply, ha, hb, hc, he, ContinuousMap.sub_apply, Complex.ofReal_sub, and_self]

private theorem robinGraphRep_injective {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {U V : WeakH2TimeCylinder D T} {A B C : C(RobinClosedCyl D T, ℝ)}
    (hU : robinGraphRep U A B) (hV : robinGraphRep V A C) : U = V := by
  apply cylGraph_ext_zero
  apply Lp.ext
  unfold robinGraphRep at hU hV
  have ha : ∀ᵐ x ∂(volume.restrict (Ioc D.a D.b)), x ∈ Ioc D.a D.b :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hU, hV, Measure.quasiMeasurePreserving_fst.ae ha] with p h₁ h₂ hp
  exact ((h₁ (Ioc_subset_Icc_self hp)).1).trans ((h₂ (Ioc_subset_Icc_self hp)).1).symm

private theorem robinDenseInverse_assemble {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u : WeakH2TimeCylinder D T} {f : ℤ → ℝ → ℂ}
    (hf : CylCoeffRep u f) (P : RobinModePair D L R ν Λ T f) :
    ∃ (U Q : WeakH2TimeCylinder D T)
      (w wt q qt : C(RobinClosedCyl D T, ℝ)),
      robinGraphRep U w wt ∧ robinGraphRep Q q qt ∧
      ‖U‖ ≤ Λ⁻¹ * ‖u‖ ∧ ‖Q‖ ≤ √(2 / (ν * Λ)) * ‖u‖ ∧
      ‖w‖ ≤ robinEmbedConst T (robinH2_valueConst D ν Λ) * ‖u‖ ∧
      ‖wt‖ ≤ robinEmbedConst T (robinH2_valueConst D ν Λ) * ‖u‖ ∧
      ‖q‖ ≤ robinEmbedConst T (robinH2_gradientConst D ν Λ) * ‖u‖ ∧
      ‖qt‖ ≤ robinEmbedConst T (robinH2_gradientConst D ν Λ) * ‖u‖ ∧
      (∀ x : D.closed, ∀ t : ℝ, w (x, t) = sumMode T P.v x t ∧ q (x, t) = sumMode T P.q x t) ∧
      (∀ (x : ℝ) (hx : x ∈ D.closed) (t : ℝ),
        HasDerivWithinAt (fun y => sumMode T P.v y t) (q (⟨x, hx⟩, t)) D.closed x ∧
        HasDerivAt (fun s : ℝ => w (⟨x, hx⟩, (s : AddCircle T))) (wt (⟨x, hx⟩, t)) t ∧
        HasDerivAt (fun s : ℝ => q (⟨x, hx⟩, (s : AddCircle T))) (qt (⟨x, hx⟩, t)) t) ∧
      (∀ t : ℝ, L.alpha * w (⟨D.a, le_rfl, D.hab.le⟩, t) -
          L.beta * q (⟨D.a, le_rfl, D.hab.le⟩, t) = 0) ∧
      (∀ t : ℝ, R.alpha * w (⟨D.b, D.hab.le, le_rfl⟩, t) +
          R.beta * q (⟨D.b, D.hab.le, le_rfl⟩, t) = 0) := by
  have hfc n : Continuous (f n) := (hf n).choose
  have hv n : Continuous (P.v n) := continuous_iff_continuousAt.2 (fun x => (P.space n x).continuousAt)
  have hq n : Continuous (P.q n) := continuous_iff_continuousAt.2 (fun x => (P.space2 n x).continuousAt)
  have hb := P.bound hL hR hν hΛ hfc
  have hL2 := robinMode_h2_l2 hL hR hν hΛ hfc P.space P.space2 P.left P.right
  obtain ⟨U, hU, hUn, hw, hwt, ew, ewt⟩ := robinModalSynthesis (Real.sqrt_nonneg _)
    (inv_nonneg.mpr hΛ.le) hf hv (fun n x hx => (hb n x hx).1) (fun n => (hL2 n).1)
  obtain ⟨Q, hQ, hQn, hq₀, hqt, eq, eqt⟩ := robinModalSynthesis (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hf hq (fun n x hx => (hb n x hx).2) (fun n => (hL2 n).2)
  have hzero : AdmitsEnvelope D (fun _ _ => 0) := ⟨0, summable_zero, by simp⟩
  obtain ⟨_, eL, eR⟩ := robinSeries_satisfies (Λ := Λ) (f := fun n x => spectralShift Λ T n * P.v n x)
    (W := fun _ _ => 0) hν.ne' (fun n x => by simp [spectralShift]) P.left P.right ew eq hzero ewt
  have rw₀ := robinSeriesMap_apply (T := T) hv ew
  have rq₀ := robinSeriesMap_apply (T := T) hq eq
  have rwt := robinSeriesMap_apply (T := T) (f := spectrumT T P.v) (fun n => (hv n).mul_const _) ewt
  have rqt := robinSeriesMap_apply (T := T) (f := spectrumT T P.q) (fun n => (hq n).mul_const _) eqt
  refine ⟨U, Q, _, _, _, _, hU, hQ, hUn, hQn, hw, hwt, hq₀, hqt,
    fun x t => ⟨rw₀ x t, rq₀ x t⟩, ?_, ?_, ?_⟩
  · intro x hx t
    rw [rq₀, rwt, rqt]
    exact ⟨sumMode_space P.space hq ew eq hx t,
      (funext (rw₀ ⟨x, hx⟩)).symm ▸ sumMode_time ew ewt hx t,
      (funext (rq₀ ⟨x, hx⟩)).symm ▸ sumMode_time eq eqt hx t⟩
  · intro t
    rw [rw₀, rq₀]
    simpa only [zero_mul, Complex.zero_re, tsum_zero] using eL t
  · intro t
    rw [rw₀, rq₀]
    simpa only [zero_mul, Complex.zero_re, tsum_zero] using eR t

private theorem robinModePair_envelopes {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u : WeakH2TimeCylinder D T} {f : ℤ → ℝ → ℂ}
    (hf : CylCoeffRep u f) (P : RobinModePair D L R ν Λ T f) :
    AdmitsEnvelope D P.v ∧ AdmitsEnvelope D P.q := by
  have hs := (cylCoeffRep_spectrum hf).1
  have hb := P.bound hL hR hν hΛ (fun n => (hf n).choose)
  exact ⟨(robinH2_series_continuous (Fact.out : 0 < T) (Real.sqrt_nonneg _) hs
    (fun n x hx => (hb n x hx).1)).1,
    (robinH2_series_continuous (Fact.out : 0 < T) (Real.sqrt_nonneg _) hs
    (fun n x hx => (hb n x hx).2)).1⟩

private theorem sumMode_sub {D : Domain1D} {T : ℝ} {a b : ℤ → ℝ → ℂ}
    (ha : AdmitsEnvelope D a) (hb : AdmitsEnvelope D b) {x : ℝ} (hx : x ∈ D.closed) (t : ℝ) :
    sumMode T (a - b) x t = sumMode T a x t - sumMode T b x t := by
  apply HasSum.tsum_eq
  apply ((sumMode_summable ha hx t).hasSum.sub (sumMode_summable hb hx t).hasSum).congr_fun
  intro n
  simp only [realMode, Pi.sub_apply, sub_mul, Complex.sub_re]

private structure RobinInverseData (D : Domain1D) (T : ℝ) [Fact (0 < T)] where
  U : WeakH2TimeCylinder D T
  Q : WeakH2TimeCylinder D T
  w : C(RobinClosedCyl D T, ℝ)
  wt : C(RobinClosedCyl D T, ℝ)
  q : C(RobinClosedCyl D T, ℝ)
  qt : C(RobinClosedCyl D T, ℝ)

def robinPull {D : Domain1D} {T : ℝ} (w : C(RobinClosedCyl D T, ℝ))
    (x t : ℝ) : ℝ := w (⟨robinClamp D x, robinClamp_mem D x⟩, (t : AddCircle T))

private theorem robinPull_eq {D : Domain1D} {T : ℝ} (w : C(RobinClosedCyl D T, ℝ))
    {x : ℝ} (hx : x ∈ D.closed) (t : ℝ) :
    robinPull w x t = w (⟨x, hx⟩, (t : AddCircle T)) := by
  unfold robinPull
  congr 2
  exact Subtype.ext (robinClamp_eq hx)

private structure RobinInverseRegular {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (L R : BoundaryOp1D) (S : RobinInverseData D T) : Prop where
  valRep : robinGraphRep S.U S.w S.wt
  gradRep : robinGraphRep S.Q S.q S.qt
  space : ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => robinPull S.w y t)
    (robinPull S.q x t) D.closed x
  time : ∀ x : D.closed, ∀ t : ℝ,
    HasDerivAt (fun s : ℝ => S.w (x, (s : AddCircle T))) (S.wt (x, (t : AddCircle T))) t
  gradTime : ∀ x : D.closed, ∀ t : ℝ,
    HasDerivAt (fun s : ℝ => S.q (x, (s : AddCircle T))) (S.qt (x, (t : AddCircle T))) t
  left : ∀ t : ℝ, L.alpha * robinPull S.w D.a t - L.beta * robinPull S.q D.a t = 0
  right : ∀ t : ℝ, R.alpha * robinPull S.w D.b t + R.beta * robinPull S.q D.b t = 0

private def RobinInverseBound {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (ν Λ r : ℝ) (S : RobinInverseData D T) : Prop :=
  ‖S.U‖ ≤ Λ⁻¹ * r ∧ ‖S.Q‖ ≤ √(2 / (ν * Λ)) * r ∧
  ‖S.w‖ ≤ robinEmbedConst T (robinH2_valueConst D ν Λ) * r ∧
  ‖S.wt‖ ≤ robinEmbedConst T (robinH2_valueConst D ν Λ) * r ∧
  ‖S.q‖ ≤ robinEmbedConst T (robinH2_gradientConst D ν Λ) * r ∧
  ‖S.qt‖ ≤ robinEmbedConst T (robinH2_gradientConst D ν Λ) * r

private def RobinInverseSeries {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] {f : ℤ → ℝ → ℂ} (S : RobinInverseData D T)
    (P : RobinModePair D L R ν Λ T f) : Prop :=
  ∀ (x : D.closed) (t : ℝ), S.w (x, t) = sumMode T P.v x t ∧ S.q (x, t) = sumMode T P.q x t

private theorem robinInverseSeries_exists {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u : WeakH2TimeCylinder D T} {f : ℤ → ℝ → ℂ}
    (hf : CylCoeffRep u f) (P : RobinModePair D L R ν Λ T f) :
    ∃ S : RobinInverseData D T, RobinInverseRegular L R S ∧ RobinInverseBound ν Λ ‖u‖ S ∧
      RobinInverseSeries S P := by
  obtain ⟨U, Q, w, wt, q, qt, hU, hQ, hUn, hQn, hw, hwt, hq, hqt, hs, hd, hl, hr⟩ :=
    robinDenseInverse_assemble hL hR hν hΛ hf P
  refine ⟨⟨U, Q, w, wt, q, qt⟩, ⟨hU, hQ, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hUn, hQn, hw, hwt, hq, hqt⟩, hs⟩
  · intro x hx t
    change HasDerivWithinAt (fun y => robinPull w y t) (robinPull q x t) D.closed x
    rw [robinPull_eq q hx]
    exact ((hd x hx t).1).congr (fun y hy => (robinPull_eq w hy t).trans ((hs ⟨y, hy⟩ t).1))
      ((robinPull_eq w hx t).trans ((hs ⟨x, hx⟩ t).1))
  · exact fun x t => (hd x x.property t).2.1
  · exact fun x t => (hd x x.property t).2.2
  · intro t
    change L.alpha * robinPull w D.a t - L.beta * robinPull q D.a t = _
    rw [robinPull_eq w ⟨le_rfl, D.hab.le⟩, robinPull_eq q ⟨le_rfl, D.hab.le⟩]
    exact hl t
  · intro t
    change R.alpha * robinPull w D.b t + R.beta * robinPull q D.b t = _
    rw [robinPull_eq w ⟨D.hab.le, le_rfl⟩, robinPull_eq q ⟨D.hab.le, le_rfl⟩]
    exact hr t

private def RobinInverseData.sub {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (S V : RobinInverseData D T) : RobinInverseData D T :=
  ⟨S.U - V.U, S.Q - V.Q, S.w - V.w, S.wt - V.wt, S.q - V.q, S.qt - V.qt⟩

private theorem robinInverseSeries_sub_bound {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u v : WeakH2TimeCylinder D T} {f g : ℤ → ℝ → ℂ}
    (hf : CylCoeffRep u f) (hg : CylCoeffRep v g)
    {P : RobinModePair D L R ν Λ T f} {Q : RobinModePair D L R ν Λ T g}
    {S V : RobinInverseData D T} (hS : RobinInverseRegular L R S) (hV : RobinInverseRegular L R V)
    (hSP : RobinInverseSeries S P) (hVQ : RobinInverseSeries V Q) :
    RobinInverseBound ν Λ ‖u - v‖ (S.sub V) := by
  obtain ⟨Z, hZ, hb, hZP⟩ := robinInverseSeries_exists hL hR hν hΛ (cylCoeffRep_sub hf hg) (P.sub Q)
  obtain ⟨eP, ePq⟩ := robinModePair_envelopes hL hR hν hΛ hf P
  obtain ⟨eQ, eQq⟩ := robinModePair_envelopes hL hR hν hΛ hg Q
  have ew : Z.w = S.w - V.w := by
    ext ⟨x, p⟩
    obtain ⟨t, rfl⟩ := Quotient.exists_rep p
    rw [(hZP x t).1, ContinuousMap.sub_apply, (hSP x t).1, (hVQ x t).1]
    exact sumMode_sub eP eQ x.property t
  have eq : Z.q = S.q - V.q := by
    ext ⟨x, p⟩
    obtain ⟨t, rfl⟩ := Quotient.exists_rep p
    rw [(hZP x t).2, ContinuousMap.sub_apply, (hSP x t).2, (hVQ x t).2]
    exact sumMode_sub ePq eQq x.property t
  have ewt : Z.wt = S.wt - V.wt := by
    ext ⟨x, p⟩
    obtain ⟨t, rfl⟩ := Quotient.exists_rep p
    have H := hZ.time x t
    rw [ew] at H
    exact H.unique ((hS.time x t).sub (hV.time x t))
  have eqt : Z.qt = S.qt - V.qt := by
    ext ⟨x, p⟩
    obtain ⟨t, rfl⟩ := Quotient.exists_rep p
    have H := hZ.gradTime x t
    rw [eq] at H
    exact H.unique ((hS.gradTime x t).sub (hV.gradTime x t))
  have eU : Z.U = S.U - V.U := robinGraphRep_injective (ew ▸ hZ.valRep)
    (robinGraphRep_sub hS.valRep hV.valRep)
  have eQ : Z.Q = S.Q - V.Q := robinGraphRep_injective (eq ▸ hZ.gradRep)
    (robinGraphRep_sub hS.gradRep hV.gradRep)
  simpa only [RobinInverseBound, RobinInverseData.sub, ew, eq, ewt, eqt, eU, eQ] using hb

private abbrev RobinDenseSource (D : Domain1D) (T : ℝ) [Fact (0 < T)] :=
  {u : WeakH2TimeCylinder D T // ∃ f, CylCoeffRep u f}

private def robinDenseMode {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u : RobinDenseSource D T) : RobinModePair D L R ν Λ T u.property.choose :=
  Classical.choice (robinModePair_nonempty hL hR hν hΛ (fun n => (u.property.choose_spec n).choose))

private def robinDenseData {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u : RobinDenseSource D T) : RobinInverseData D T :=
  (robinInverseSeries_exists hL hR hν hΛ u.property.choose_spec (robinDenseMode hL hR hν hΛ u)).choose

private theorem robinDenseData_spec {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u : RobinDenseSource D T) :
    let S := robinDenseData hL hR hν hΛ u
    RobinInverseRegular L R S ∧ RobinInverseBound ν Λ ‖u.val‖ S ∧
      RobinInverseSeries S (robinDenseMode hL hR hν hΛ u) :=
  (robinInverseSeries_exists hL hR hν hΛ u.property.choose_spec (robinDenseMode hL hR hν hΛ u)).choose_spec

private theorem robinDenseData_sub {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u v : RobinDenseSource D T) : RobinInverseBound ν Λ ‖u.val - v.val‖
      ((robinDenseData hL hR hν hΛ u).sub (robinDenseData hL hR hν hΛ v)) :=
  robinInverseSeries_sub_bound hL hR hν hΛ u.property.choose_spec v.property.choose_spec
    (robinDenseData_spec hL hR hν hΛ u).1 (robinDenseData_spec hL hR hν hΛ v).1
    (robinDenseData_spec hL hR hν hΛ u).2.2 (robinDenseData_spec hL hR hν hΛ v).2.2

private theorem robinDense_lip {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {E : Type*} [SeminormedAddCommGroup E] {c : ℝ} (hc : 0 ≤ c) (f : RobinDenseSource D T → E)
    (h : ∀ u v, ‖f u - f v‖ ≤ c * ‖u.val - v.val‖) : LipschitzWith ⟨c, hc⟩ f := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact h u v

private def robinExtend {D : Domain1D} {T : ℝ} [Fact (0 < T)] {E : Type*} [MetricSpace E]
    (f : RobinDenseSource D T → E) : WeakH2TimeCylinder D T → E :=
  cylCoeffRep_dense.extend f

private theorem robinExtend_lip {D : Domain1D} {T : ℝ} [Fact (0 < T)] {E : Type*}
    [MetricSpace E] [CompleteSpace E] {f : RobinDenseSource D T → E} {c : ℝ≥0}
    (h : LipschitzWith c f) : LipschitzWith c (robinExtend f) :=
  cylCoeffRep_dense.lipschitzWith_extend h

private theorem robinExtend_eq {D : Domain1D} {T : ℝ} [Fact (0 < T)] {E : Type*}
    [MetricSpace E] {f : RobinDenseSource D T → E} (h : Continuous f) (u : RobinDenseSource D T) :
    robinExtend f u.val = f u := cylCoeffRep_dense.extend_eq h u

private def robinS₀ {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u : WeakH2TimeCylinder D T) : RobinInverseData D T :=
  let S := robinDenseData hL hR hν hΛ (D := D) (T := T)
  ⟨robinExtend (fun v => (S v).U) u, robinExtend (fun v => (S v).Q) u,
    robinExtend (fun v => (S v).w) u, robinExtend (fun v => (S v).wt) u,
    robinExtend (fun v => (S v).q) u, robinExtend (fun v => (S v).qt) u⟩

theorem robinEmbedConst_nonneg (T : ℝ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ robinEmbedConst T K := by
  unfold robinEmbedConst robinEmbedFactor
  positivity

private theorem robinS₀_lip_dense {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ) :
    let S := robinDenseData hL hR hν hΛ (D := D) (T := T)
    (LipschitzWith ⟨Λ⁻¹, inv_nonneg.mpr hΛ.le⟩ (fun u => (S u).U)) ∧
    (LipschitzWith ⟨√(2 / (ν * Λ)), Real.sqrt_nonneg _⟩ (fun u => (S u).Q)) ∧
    (LipschitzWith ⟨robinEmbedConst T (robinH2_valueConst D ν Λ),
      robinEmbedConst_nonneg T (Real.sqrt_nonneg _)⟩ (fun u => (S u).w)) ∧
    (LipschitzWith ⟨robinEmbedConst T (robinH2_valueConst D ν Λ),
      robinEmbedConst_nonneg T (Real.sqrt_nonneg _)⟩ (fun u => (S u).wt)) ∧
    (LipschitzWith ⟨robinEmbedConst T (robinH2_gradientConst D ν Λ),
      robinEmbedConst_nonneg T (Real.sqrt_nonneg _)⟩ (fun u => (S u).q)) ∧
    (LipschitzWith ⟨robinEmbedConst T (robinH2_gradientConst D ν Λ),
      robinEmbedConst_nonneg T (Real.sqrt_nonneg _)⟩ (fun u => (S u).qt)) := by
  dsimp only
  have H := robinDenseData_sub (D := D) (T := T) hL hR hν hΛ
  exact ⟨robinDense_lip _ _ (fun u v => (H u v).1),
    robinDense_lip _ _ (fun u v => (H u v).2.1),
    robinDense_lip _ _ (fun u v => (H u v).2.2.1),
    robinDense_lip _ _ (fun u v => (H u v).2.2.2.1),
    robinDense_lip _ _ (fun u v => (H u v).2.2.2.2.1),
    robinDense_lip _ _ (fun u v => (H u v).2.2.2.2.2)⟩

private theorem robinS₀_eq_dense {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u : RobinDenseSource D T) : robinS₀ hL hR hν hΛ u.val = robinDenseData hL hR hν hΛ u := by
  obtain ⟨hU, hQ, hw, hwt, hq, hqt⟩ := robinS₀_lip_dense (D := D) (T := T) hL hR hν hΛ
  cases h : robinDenseData hL hR hν hΛ u
  simp only [robinS₀, robinExtend_eq hU.continuous u, robinExtend_eq hQ.continuous u,
    robinExtend_eq hw.continuous u, robinExtend_eq hwt.continuous u,
    robinExtend_eq hq.continuous u, robinExtend_eq hqt.continuous u, h]

private theorem robinS₀_sub_bound {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u v : WeakH2TimeCylinder D T) : RobinInverseBound ν Λ ‖u - v‖
      ((robinS₀ hL hR hν hΛ u).sub (robinS₀ hL hR hν hΛ v)) := by
  obtain ⟨hU, hQ, hw, hwt, hq, hqt⟩ := robinS₀_lip_dense (D := D) (T := T) hL hR hν hΛ
  simp only [RobinInverseBound, RobinInverseData.sub, robinS₀, ← dist_eq_norm]
  exact ⟨(robinExtend_lip hU).dist_le_mul u v, (robinExtend_lip hQ).dist_le_mul u v,
    (robinExtend_lip hw).dist_le_mul u v, (robinExtend_lip hwt).dist_le_mul u v,
    (robinExtend_lip hq).dist_le_mul u v, (robinExtend_lip hqt).dist_le_mul u v⟩

private def robinPullCircle {D : Domain1D} {T : ℝ} (p : ℝ × AddCircle T) : RobinClosedCyl D T :=
  (⟨robinClamp D p.1, robinClamp_mem D p.1⟩, p.2)

private theorem robinPullCircle_continuous (D : Domain1D) (T : ℝ) :
    Continuous (robinPullCircle (D := D) (T := T)) :=
  (((continuous_const.max ((continuous_fst (Y := AddCircle T)).min continuous_const))).subtype_mk
    (fun p => robinClamp_mem D p.1)).prodMk continuous_snd

private theorem robinPull_continuous {D : Domain1D} {T : ℝ} (w : C(RobinClosedCyl D T, ℝ)) :
    Continuous (uncurry (robinPull w)) :=
  w.continuous.comp ((robinPullCircle_continuous D T).comp
    (continuous_fst.prodMk ((AddCircle.continuous_mk' T).comp continuous_snd)))

def robinPullLp {D : Domain1D} {T : ℝ} [Fact (0 < T)] (w : C(RobinClosedCyl D T, ℝ)) :
    CylLp D T :=
  cylFunction D T (Complex.continuous_ofReal.comp (w.continuous.comp (robinPullCircle_continuous D T)))

private theorem robinPullLp_ae {D : Domain1D} {T : ℝ} [Fact (0 < T)] (w : C(RobinClosedCyl D T, ℝ)) :
    (robinPullLp w : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T] fun p => (w (robinPullCircle p) : ℂ) :=
  (cyl_memLp D T (Complex.continuous_ofReal.comp
    (w.continuous.comp (robinPullCircle_continuous D T)))).coeFn_toLp

private theorem robinPullLp_continuous {D : Domain1D} {T : ℝ} [Fact (0 < T)] :
    Continuous (robinPullLp (D := D) (T := T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc D.a D.b)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Ioc]⟩
  refine (LipschitzWith.of_dist_le_mul (K := measureUnivNNReal (cylMeasure D T) ^ ((2 : ℝ≥0∞).toReal⁻¹))
    (f := robinPullLp) (fun u v => ?_)).continuous
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  apply Lp.norm_le_of_ae_bound (norm_nonneg _)
  filter_upwards [robinPullLp_ae u, robinPullLp_ae v, Lp.coeFn_sub (robinPullLp u) (robinPullLp v)] with p hu hv hp
  rw [hp, Pi.sub_apply, hu, hv, ← Complex.ofReal_sub, Complex.norm_real]
  exact ContinuousMap.norm_coe_le_norm (u - v) (robinPullCircle p)

private theorem robinGraphRep_iff {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (U : WeakH2TimeCylinder D T) (A B : C(RobinClosedCyl D T, ℝ)) :
    robinGraphRep U A B ↔ U.val 0 = robinPullLp A ∧ U.val 1 = robinPullLp B := by
  have ha : ∀ᵐ x ∂(volume.restrict (Ioc D.a D.b)), x ∈ Ioc D.a D.b :=
    ae_restrict_mem measurableSet_Ioc
  have hC (p : ℝ × AddCircle T) (hx : p.1 ∈ D.closed) :
      robinPullCircle p = (⟨p.1, hx⟩, p.2) :=
    congrArg (fun x : D.closed => (x, p.2)) (Subtype.ext (robinClamp_eq hx))
  unfold robinGraphRep
  constructor
  · intro h
    constructor <;> apply Lp.ext
    · filter_upwards [h, robinPullLp_ae A, Measure.quasiMeasurePreserving_fst.ae ha] with p hp hA hx
      exact (hp (Ioc_subset_Icc_self hx)).1.trans ((congrArg (fun z => (A z : ℂ))
        (hC p (Ioc_subset_Icc_self hx))).symm.trans hA.symm)
    · filter_upwards [h, robinPullLp_ae B, Measure.quasiMeasurePreserving_fst.ae ha] with p hp hB hx
      exact (hp (Ioc_subset_Icc_self hx)).2.trans ((congrArg (fun z => (B z : ℂ))
        (hC p (Ioc_subset_Icc_self hx))).symm.trans hB.symm)
  · rintro ⟨h₀, h₁⟩
    filter_upwards [robinPullLp_ae A, robinPullLp_ae B] with p hA hB hx
    rw [h₀, h₁, hA, hB, hC p hx]
    exact ⟨rfl, rfl⟩

private theorem robin_uniform {D : Domain1D} {T : ℝ} [Fact (0 < T)] {a : ℕ → C(RobinClosedCyl D T, ℝ)}
    {b : C(RobinClosedCyl D T, ℝ)} (h : Tendsto a atTop (𝓝 b)) {X : Type*}
    (e : X → RobinClosedCyl D T) : TendstoUniformly (fun n x => a n (e x)) (fun x => b (e x)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds (u := a) (a := b)).1 h ε hε] with n hn x
  rw [dist_comm, dist_eq_norm]
  exact (ContinuousMap.norm_coe_le_norm (a n - b) (e x)).trans_lt (by rwa [dist_eq_norm] at hn)

private theorem robinS₀_regular {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u : WeakH2TimeCylinder D T) : RobinInverseRegular L R (robinS₀ hL hR hν hΛ u) := by
  have hu : u ∈ closure {u : WeakH2TimeCylinder D T | ∃ f, CylCoeffRep u f} :=
    cylCoeffRep_dense (D := D) (T := T) u
  obtain ⟨v, hd, hv⟩ := mem_closure_iff_seq_limit.mp hu
  let S := robinS₀ (D := D) (T := T) hL hR hν hΛ
  have hs n : RobinInverseRegular L R (S (v n)) := by
    let z : RobinDenseSource D T := ⟨v n, hd n⟩
    change RobinInverseRegular L R (robinS₀ hL hR hν hΛ z.val)
    rw [robinS₀_eq_dense]
    exact (robinDenseData_spec hL hR hν hΛ z).1
  obtain ⟨hU, hQ, hw, hwt, hq, hqt⟩ := robinS₀_lip_dense (D := D) (T := T) hL hR hν hΛ
  have hlimU : Tendsto (fun n => (S (v n)).U) atTop (𝓝 (S u).U) :=
    (robinExtend_lip hU).continuous.continuousAt.tendsto.comp hv
  have hlimQ : Tendsto (fun n => (S (v n)).Q) atTop (𝓝 (S u).Q) :=
    (robinExtend_lip hQ).continuous.continuousAt.tendsto.comp hv
  have hlimw : Tendsto (fun n => (S (v n)).w) atTop (𝓝 (S u).w) :=
    (robinExtend_lip hw).continuous.continuousAt.tendsto.comp hv
  have hlimwt : Tendsto (fun n => (S (v n)).wt) atTop (𝓝 (S u).wt) :=
    (robinExtend_lip hwt).continuous.continuousAt.tendsto.comp hv
  have hlimq : Tendsto (fun n => (S (v n)).q) atTop (𝓝 (S u).q) :=
    (robinExtend_lip hq).continuous.continuousAt.tendsto.comp hv
  have hlimqt : Tendsto (fun n => (S (v n)).qt) atTop (𝓝 (S u).qt) :=
    (robinExtend_lip hqt).continuous.continuousAt.tendsto.comp hv
  have he (j : Fin 3) : Continuous (fun z : WeakH2TimeCylinder D T => z.val j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
  have hg (V : ℕ → WeakH2TimeCylinder D T) (A B : ℕ → C(RobinClosedCyl D T, ℝ))
      (V₀ : WeakH2TimeCylinder D T) (A₀ B₀ : C(RobinClosedCyl D T, ℝ))
      (eV : Tendsto V atTop (𝓝 V₀)) (eA : Tendsto A atTop (𝓝 A₀)) (eB : Tendsto B atTop (𝓝 B₀))
      (hr : ∀ n, robinGraphRep (V n) (A n) (B n)) : robinGraphRep V₀ A₀ B₀ := by
    rw [robinGraphRep_iff]
    have hr' n := (robinGraphRep_iff ..).mp (hr n)
    exact ⟨tendsto_nhds_unique ((he 0).continuousAt.tendsto.comp eV)
      ((robinPullLp_continuous.continuousAt.tendsto.comp eA).congr (fun n => (hr' n).1.symm)),
      tendsto_nhds_unique ((he 1).continuousAt.tendsto.comp eV)
      ((robinPullLp_continuous.continuousAt.tendsto.comp eB).congr (fun n => (hr' n).2.symm))⟩
  have ew x t := (robin_uniform hlimw (fun y : ℝ => robinPullCircle (y, (t : AddCircle T)))).tendsto_at x
  have eq x t := (robin_uniform hlimq (fun y : ℝ => robinPullCircle (y, (t : AddCircle T)))).tendsto_at x
  refine ⟨hg _ _ _ _ _ _ hlimU hlimw hlimwt (fun n => (hs n).valRep),
    hg _ _ _ _ _ _ hlimQ hlimq hlimqt (fun n => (hs n).gradRep), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t
    exact hasDerivWithinAt_limit_of_uniform_deriv
      (fun n => (continuousOn_space_slice (robinPull_continuous (S (v n)).w).continuousOn t))
      (fun n => (continuousOn_space_slice (robinPull_continuous (S (v n)).q).continuousOn t))
      (fun n y hy => (hs n).space y hy t) (fun y _ => ew y t)
      ((robin_uniform hlimq (fun y : ℝ => robinPullCircle (y, (t : AddCircle T)))).tendstoUniformlyOn) x hx
  · intro x t
    exact hasDerivAt_limit_of_uniform_deriv (fun n => (hs n).time x)
      (robin_uniform hlimw (fun y : ℝ => (x, (y : AddCircle T)))).tendsto_at
      (robin_uniform hlimwt (fun y : ℝ => (x, (y : AddCircle T)))) t
  · intro x t
    exact hasDerivAt_limit_of_uniform_deriv (fun n => (hs n).gradTime x)
      (robin_uniform hlimq (fun y : ℝ => (x, (y : AddCircle T)))).tendsto_at
      (robin_uniform hlimqt (fun y : ℝ => (x, (y : AddCircle T)))) t
  · intro t
    exact tendsto_nhds_unique (((ew D.a t).const_mul L.alpha).sub ((eq D.a t).const_mul L.beta))
      (tendsto_const_nhds.congr (fun n => ((hs n).left t).symm))
  · intro t
    exact tendsto_nhds_unique (((ew D.b t).const_mul R.alpha).add ((eq D.b t).const_mul R.beta))
      (tendsto_const_nhds.congr (fun n => ((hs n).right t).symm))

private theorem robinS₀_bound {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ} [Fact (0 < T)]
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ)
    (u : WeakH2TimeCylinder D T) : RobinInverseBound ν Λ ‖u‖ (robinS₀ hL hR hν hΛ u) := by
  have hz : CylCoeffRep (0 : WeakH2TimeCylinder D T) (0 : ℤ → ℝ → ℂ) := by
    intro n
    refine ⟨continuous_const, ?_⟩
    change cylCoeffLinear n 0 = (spaceL2_memLp (a := D.a) (b := D.b)
      (continuous_const : Continuous (0 : ℝ → ℂ))).toLp 0
    rw [map_zero, MemLp.toLp_zero]
  let z : RobinDenseSource D T := ⟨0, 0, hz⟩
  have hb : RobinInverseBound ν Λ 0 (robinS₀ hL hR hν hΛ z.val) := by
    rw [robinS₀_eq_dense]
    simpa only [show ‖z.val‖ = 0 by exact norm_zero] using (robinDenseData_spec hL hR hν hΛ z).2.1
  let Z := robinS₀ hL hR hν hΛ z.val
  have ez {E : Type} [NormedAddCommGroup E] {a : E} {C : ℝ} (h : ‖a‖ ≤ C * 0) : a = 0 :=
    norm_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using h) (norm_nonneg _))
  have eU : Z.U = 0 := ez hb.1
  have eQ : Z.Q = 0 := ez hb.2.1
  have ew : Z.w = 0 := ez hb.2.2.1
  have ewt : Z.wt = 0 := ez hb.2.2.2.1
  have eq : Z.q = 0 := ez hb.2.2.2.2.1
  have eqt : Z.qt = 0 := ez hb.2.2.2.2.2
  have H := robinS₀_sub_bound hL hR hν hΛ u z.val
  change RobinInverseBound ν Λ ‖u - 0‖ ((robinS₀ hL hR hν hΛ u).sub Z) at H
  simpa only [RobinInverseBound, RobinInverseData.sub, eU, eQ, ew, ewt, eq, eqt, sub_zero] using H

private theorem cylCoeffRep_of_continuous {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {u : WeakH2TimeCylinder D T} {F : ℝ × AddCircle T → ℂ} (hF : Continuous F)
    (hu : u.val 0 = cylFunction D T hF) :
    CylCoeffRep u (temporalCoefficient T (fun x t => F (x, (t : AddCircle T)))) := by
  have hC : Continuous (uncurry fun x (t : ℝ) => F (x, (t : AddCircle T))) :=
    hF.comp (continuous_fst.prodMk ((AddCircle.continuous_mk' T).comp continuous_snd))
  have he : (u.val 0 : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T] F := by
    rw [hu]
    exact (cyl_memLp D T hF).coeFn_toLp
  intro n
  refine ⟨temporalCoefficient_continuous hC n, ?_⟩
  apply Lp.ext
  have hae := Measure.ae_ae_of_ae_prod he
  filter_upwards [hae, (cylSliceCoeff_memLp (u.val 0) n).coeFn_toLp,
    (spaceL2_memLp (a := D.a) (b := D.b) (temporalCoefficient_continuous hC n)).coeFn_toLp] with x hx h1 h2
  change cylCoeff (u.val 0) n x = _
  rw [show cylCoeff (u.val 0) n x = _ from h1, h2, cylSliceCoeff, fourierCoeff_congr_ae hx,
    temporalCoefficient_eq (Fact.out : 0 < T), fourierCoeff_eq_intervalIntegral _ _ 0,
    fourierCoeffOn_eq_integral, zero_add, sub_zero]

private theorem robinModePair_classical {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u : WeakH2TimeCylinder D T} {h : ℝ → ℝ → ℝ}
    (hc : Continuous (uncurry h)) (hp : ∀ x, Periodic (h x) T)
    (hf : CylCoeffRep u (temporalCoefficient T (fun x t => (h x t : ℂ))))
    (P : RobinModePair D L R ν Λ T (temporalCoefficient T (fun x t => (h x t : ℂ)))) :
    ∃ J : ParabolicC21PeriodicOn D T (sumMode T P.v), J.ux = sumMode T P.q ∧
      (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * sumMode T P.v x t = h x t) ∧
      (∀ t, L.alpha * sumMode T P.v D.a t - L.beta * J.ux D.a t = 0) ∧
      (∀ t, R.alpha * sumMode T P.v D.b t + R.beta * J.ux D.b t = 0) := by
  have hV n := continuous_iff_continuousAt.2 (fun x => (P.space n x).continuousAt)
  have hQ n := continuous_iff_continuousAt.2 (fun x => (P.space2 n x).continuousAt)
  have hs := (cylCoeffRep_spectrum hf).1
  have hb := P.bound hL hR hν hΛ (fun n => (hf n).choose)
  obtain ⟨sV, sVt, _⟩ := robinH2_series_continuous (Fact.out : 0 < T) (Real.sqrt_nonneg _) hs
    (fun n x hx => (hb n x hx).1)
  obtain ⟨sQ, _, _⟩ := robinH2_series_continuous (Fact.out : 0 < T) (Real.sqrt_nonneg _) hs
    (fun n x hx => (hb n x hx).2)
  have hzero : AdmitsEnvelope D (fun _ _ => 0) := ⟨0, summable_zero, by simp⟩
  obtain ⟨_, eL, eR⟩ := robinSeries_satisfies (Λ := Λ) (f := fun n x => spectralShift Λ T n * P.v n x)
    (W := fun _ _ => 0) hν.ne' (fun n x => by simp [spectralShift]) P.left P.right sV sQ hzero sVt
  let W x t := (sumMode T (spectrumT T P.v) x t + Λ * sumMode T P.v x t - h x t) / ν
  let J : ParabolicC21PeriodicOn D T (sumMode T P.v) := {
    periodic := fun x _ t => by
      unfold sumMode
      congr 1
      funext n
      rw [realMode, realMode, timePhase_periodic T n t]
    continuous := sumMode_continuous hV sV
    ux := sumMode T P.q
    uxx := W
    ut := sumMode T (spectrumT T P.v)
    continuous_ux := sumMode_continuous hQ sQ
    continuous_uxx := (((sumMode_continuous (fun n => (hV n).mul_const _) sVt).add
      ((sumMode_continuous hV sV).const_mul _)).sub hc.continuousOn).div_const _
    continuous_ut := sumMode_continuous (fun n => (hV n).mul_const _) sVt
    space1 := fun _ hx t => sumMode_space P.space hQ sV sQ hx t
    space2 := h2SpatialRecovery hν (Fact.out : 0 < T) hc hp hs hV P.space2 sV sVt sQ
    time := fun _ hx t => sumMode_time sV sVt hx t }
  exact ⟨J, rfl, fun x _ t => by dsimp [J, W]; field_simp; ring,
    by simpa only [J, zero_mul, Complex.zero_re, tsum_zero] using eL,
    by simpa only [J, zero_mul, Complex.zero_re, tsum_zero] using eR⟩

private theorem robinS₀_eq_series {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u : WeakH2TimeCylinder D T} {f : ℤ → ℝ → ℂ}
    (hf : CylCoeffRep u f) (P : RobinModePair D L R ν Λ T f) :
    RobinInverseSeries (robinS₀ hL hR hν hΛ u) P := by
  let v : RobinDenseSource D T := ⟨u, f, hf⟩
  have he : robinS₀ hL hR hν hΛ u = robinDenseData hL hR hν hΛ v :=
    robinS₀_eq_dense hL hR hν hΛ v
  obtain ⟨S, hS, _, hP⟩ := robinInverseSeries_exists hL hR hν hΛ hf P
  obtain ⟨hV, _, hVP⟩ := robinDenseData_spec hL hR hν hΛ v
  have hb := robinInverseSeries_sub_bound hL hR hν hΛ v.property.choose_spec hf hV hS hVP hP
  have e {E : Type} [NormedAddCommGroup E] {a b : E} {C : ℝ} (h : ‖a - b‖ ≤ C * ‖u - u‖) : a = b :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [sub_self, norm_zero, mul_zero] using h) (norm_nonneg _)))
  have e₁ : (robinDenseData hL hR hν hΛ v).w = S.w := e hb.2.2.1
  have e₂ : (robinDenseData hL hR hν hΛ v).q = S.q := e hb.2.2.2.2.1
  intro x t
  rw [he, e₁, e₂]
  exact hP x t

private theorem robinS₀_continuous_agreement {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u : WeakH2TimeCylinder D T} {F : ℝ × AddCircle T → ℝ}
    (hc : Continuous F) (hu : u.val 0 = cylFunction D T (Complex.continuous_ofReal.comp hc)) :
    let h (x t : ℝ) := F (x, (t : AddCircle T))
    let S := robinS₀ hL hR hν hΛ u
    ∃ V Q : ℤ → ℝ → ℂ, ∃ J : ParabolicC21PeriodicOn D T (sumMode T V), J.ux = sumMode T Q ∧
      (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * sumMode T V x t = h x t) ∧
      (∀ t, L.alpha * sumMode T V D.a t - L.beta * J.ux D.a t = 0) ∧
      (∀ t, R.alpha * sumMode T V D.b t + R.beta * J.ux D.b t = 0) ∧
      (∀ x : D.closed, ∀ t : ℝ, S.w (x, t) = sumMode T V x t ∧ S.q (x, t) = J.ux x t ∧
        S.wt (x, t) = J.ut x t ∧ S.qt (x, t) = sumMode T (spectrumT T Q) x t) := by
  dsimp only
  let h (x t : ℝ) := F (x, (t : AddCircle T))
  have hp x : Periodic (h x) T := fun t => congrArg (fun p => F (x, p)) (AddCircle.coe_add_period T t)
  have hh : Continuous (uncurry h) :=
    hc.comp (continuous_fst.prodMk ((AddCircle.continuous_mk' T).comp continuous_snd))
  have hf : CylCoeffRep u (temporalCoefficient T (fun x t => (h x t : ℂ))) :=
    cylCoeffRep_of_continuous (Complex.continuous_ofReal.comp hc) hu
  obtain ⟨V, Q, J, hJ, hPDE, hl, hr, hJqt, _, _, _, _⟩ :=
    linear_periodic_robin_h2_on_continuous D L R hL hR hν hΛ (Fact.out : 0 < T) hh hp
      (cylCoeffRep_spectrum hf).1
  obtain ⟨P⟩ := robinModePair_nonempty (D := D) (L := L) (R := R) (ν := ν) (Λ := Λ) (T := T)
    hL hR hν hΛ (fun n => (hf n).choose)
  obtain ⟨I, hI, ePDE, el, er⟩ := robinModePair_classical hL hR hν hΛ hh hp hf P
  have hc0 : ∀ x ∈ D.interior, 0 < (fun _ : ℝ => Λ) x := fun _ _ => hΛ
  have hz := robinVariable_abs_le (L := L) (R := R) (B := 0) (h := fun _ _ => 0) (fun _ => 0)
    (fun _ => Λ) hν hc0 (Fact.out : 0 < T) hL hR (robinSubJet I J)
    (fun t => by dsimp [robinSubJet]; linarith [el t, hl t])
    (fun t => by dsimp [robinSubJet]; linarith [er t, hr t])
    (fun x hx t => by
      have hx' : x ∈ D.closed := Ioo_subset_Icc_self hx
      dsimp [robinSubJet]
      linarith [ePDE x hx' t, hPDE x hx' t]) (by simp) (by simp)
  have e (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : sumMode T P.v x t = sumMode T V x t :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hz x hx t) (abs_nonneg _)))
  have ex (x : ℝ) (hx : x ∈ D.closed) (t : ℝ) : I.ux x t = J.ux x t := by
    have H : HasDerivWithinAt (fun y => sumMode T V y t) (I.ux x t) D.closed x :=
      (I.space1 x hx t).congr (fun y hy => (e y hy t).symm) (e x hx t).symm
    exact (H.derivWithin (uniqueDiffOn_Icc D.hab x hx)).symm.trans
      ((J.space1 x hx t).derivWithin (uniqueDiffOn_Icc D.hab x hx))
  have hS := robinS₀_eq_series hL hR hν hΛ hf P
  let S := robinS₀ hL hR hν hΛ u
  have hw (x : D.closed) (t : ℝ) : S.w (x, t) = sumMode T V x t :=
    (hS x t).1.trans (e x x.property t)
  have hq (x : D.closed) (t : ℝ) : S.q (x, t) = J.ux x t :=
    (hS x t).2.trans (by rw [← hI]; exact ex x x.property t)
  have hSreg := robinS₀_regular hL hR hν hΛ u
  refine ⟨V, Q, J, hJ, hPDE, hl, hr, fun x t => ⟨hw x t, hq x t, ?_, ?_⟩⟩
  · have H := hSreg.time x t
    rw [funext (hw x)] at H
    exact H.unique (J.time x x.property t)
  · have H := hSreg.gradTime x t
    rw [funext (hq x)] at H
    exact H.unique (hJqt x x.property t)

private def robinPeriodicLift {T : ℝ} {h : ℝ → ℝ → ℝ} (hp : ∀ x, Periodic (h x) T)
    (p : ℝ × AddCircle T) : ℝ := (hp p.1).lift p.2

private theorem robinPeriodicLift_continuous {T : ℝ} {h : ℝ → ℝ → ℝ}
    (hc : Continuous (uncurry h)) (hp : ∀ x, Periodic (h x) T) : Continuous (robinPeriodicLift hp) := by
  have H : IsOpenQuotientMap (fun t : ℝ => (t : AddCircle T)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  apply (IsOpenQuotientMap.id.prodMap H).continuous_comp_iff.mp
  change Continuous (fun p : ℝ × ℝ => (hp p.1).lift (p.2 : AddCircle T))
  have he : (fun p : ℝ × ℝ => (hp p.1).lift (p.2 : AddCircle T)) = uncurry h := by
    funext p
    rcases p with ⟨x, t⟩
    exact Periodic.lift_coe (hp x) t
  rwa [he]

private theorem robinS₀_periodic_agreement {D : Domain1D} {L R : BoundaryOp1D} {ν Λ T : ℝ}
    [Fact (0 < T)] (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet)
    (hν : 0 < ν) (hΛ : 0 < Λ) {u : WeakH2TimeCylinder D T} {h : ℝ → ℝ → ℝ}
    (hc : Continuous (uncurry h)) (hp : ∀ x, Periodic (h x) T)
    (hu : u.val 0 = cylFunction D T (Complex.continuous_ofReal.comp (robinPeriodicLift_continuous hc hp))) :
    let S := robinS₀ hL hR hν hΛ u
    ∃ V Q : ℤ → ℝ → ℂ, ∃ J : ParabolicC21PeriodicOn D T (sumMode T V), J.ux = sumMode T Q ∧
      (∀ x ∈ D.closed, ∀ t, J.ut x t - ν * J.uxx x t + Λ * sumMode T V x t = h x t) ∧
      (∀ t, L.alpha * sumMode T V D.a t - L.beta * J.ux D.a t = 0) ∧
      (∀ t, R.alpha * sumMode T V D.b t + R.beta * J.ux D.b t = 0) ∧
      (∀ x : D.closed, ∀ t : ℝ, S.w (x, t) = sumMode T V x t ∧ S.q (x, t) = J.ux x t ∧
        S.wt (x, t) = J.ut x t ∧ S.qt (x, t) = sumMode T (spectrumT T Q) x t) := by
  simpa only [robinPeriodicLift, Periodic.lift_coe] using
    robinS₀_continuous_agreement hL hR hν hΛ (robinPeriodicLift_continuous hc hp) hu

end
end M8aRobinQL

-- Axioms of all public declarations (including generated declarations).

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped InnerProductSpace ENNReal

noncomputable section

abbrev QLCMap (D : Domain1D) (T : ℝ) := C(RobinClosedCyl D T, ℝ)

def qlTimeDeriv {D : Domain1D} {T : ℝ} (u ut : QLCMap D T) : Prop :=
  ∀ (x : D.closed) (t : ℝ), HasDerivAt (fun s : ℝ => u (x, (s : AddCircle T))) (ut (x, t)) t

private def qlMul {D : Domain1D} {T : ℝ} [Fact (0 < T)] (f : QLCMap D T) (U : CylLp D T) :
    CylLp D T :=
  cylMul D T (Complex.continuous_ofReal.comp (f.continuous.comp (robinPullCircle_continuous D T))) U

private theorem qlMul_ae {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (f : QLCMap D T) (U : CylLp D T) :
    (qlMul f U : ℝ × AddCircle T → ℂ) =ᵐ[cylMeasure D T]
      fun p => (f (robinPullCircle p) : ℂ) * U p :=
  (cylMul_memLp D T (Complex.continuous_ofReal.comp
    (f.continuous.comp (robinPullCircle_continuous D T))) U).coeFn_toLp

private theorem qlPull_add {D : Domain1D} {T : ℝ} [Fact (0 < T)] (f g : QLCMap D T) :
    robinPullLp (f + g) = robinPullLp f + robinPullLp g := by
  apply Lp.ext
  filter_upwards [robinPullLp_ae (f + g), robinPullLp_ae f, robinPullLp_ae g,
    Lp.coeFn_add (robinPullLp f) (robinPullLp g)] with p h₀ hf hg hp
  rw [h₀, hp, Pi.add_apply, hf, hg, ContinuousMap.add_apply, Complex.ofReal_add]

private theorem qlPull_smul {D : Domain1D} {T c : ℝ} [Fact (0 < T)] (f : QLCMap D T) :
    robinPullLp (c • f) = (c : ℂ) • robinPullLp f := by
  apply Lp.ext
  filter_upwards [robinPullLp_ae (c • f), robinPullLp_ae f,
    Lp.coeFn_smul (c : ℂ) (robinPullLp f)] with p h₀ hf hp
  rw [h₀, hp, Pi.smul_apply, hf, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

private theorem qlPull_sub {D : Domain1D} {T : ℝ} [Fact (0 < T)] (f g : QLCMap D T) :
    robinPullLp (f - g) = robinPullLp f - robinPullLp g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, qlPull_add, qlPull_smul, Complex.ofReal_neg,
    Complex.ofReal_one, neg_smul, one_smul, sub_eq_add_neg]

private theorem qlMul_pull {D : Domain1D} {T : ℝ} [Fact (0 < T)] (f g : QLCMap D T) :
    qlMul f (robinPullLp g) = robinPullLp (f * g) := by
  apply Lp.ext
  filter_upwards [qlMul_ae f (robinPullLp g), robinPullLp_ae g, robinPullLp_ae (f * g)]
    with p hf hg hp
  rw [hf, hg, hp, ContinuousMap.mul_apply, Complex.ofReal_mul]

private theorem qlWeakTime_classical {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {f ft : QLCMap D T} (hf : qlTimeDeriv f ft) :
    cylWeakTime D T (robinPullLp f) (robinPullLp ft) := by
  apply cylWeakTime_of_hasDerivAt
  intro x t
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (hf (⟨robinClamp D x, robinClamp_mem D x⟩ : D.closed) t)

private theorem qlWeakTime_mul {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {f ft : QLCMap D T} (hf : qlTimeDeriv f ft) {U Ut : CylLp D T}
    (hU : cylWeakTime D T U Ut) :
    cylWeakTime D T (qlMul f U) (qlMul ft U + qlMul f Ut) := by
  apply cylWeakTime_mul _ _ _ _ _ hU
  intro x t
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (hf (⟨robinClamp D x, robinClamp_mem D x⟩ : D.closed) t)

private theorem qlWeakTime_add {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    {U Ut V Vt : CylLp D T} (hU : cylWeakTime D T U Ut) (hV : cylWeakTime D T V Vt) :
    cylWeakTime D T (U + V) (Ut + Vt) := by
  intro φ ψ hφ hψ hd
  rw [inner_add_right, inner_add_right, hU φ ψ hφ hψ hd, hV φ ψ hφ hψ hd, neg_add]

/-- A weak time graph with continuous real representatives of its first two components. -/
structure QLTimeJet (D : Domain1D) (T : ℝ) [Fact (0 < T)] where
  w : QLCMap D T
  wt : QLCMap D T
  wtt : CylLp D T
  time : qlTimeDeriv w wt
  weak : cylWeakTime D T (robinPullLp wt) wtt

def QLTimeJet.graph {D : Domain1D} {T : ℝ} [Fact (0 < T)] (J : QLTimeJet D T) :
    WeakH2TimeCylinder D T := mkWeakH2TimeCylinder (qlWeakTime_classical J.time) J.weak

private def QLTimeJet.add {D : Domain1D} {T : ℝ} [Fact (0 < T)] (J H : QLTimeJet D T) :
    QLTimeJet D T where
  w := J.w + H.w
  wt := J.wt + H.wt
  wtt := J.wtt + H.wtt
  time x t := (J.time x t).add (H.time x t)
  weak := by rw [qlPull_add]; exact qlWeakTime_add J.weak H.weak

private def QLTimeJet.mul {D : Domain1D} {T : ℝ} [Fact (0 < T)] (J H : QLTimeJet D T) :
    QLTimeJet D T where
  w := J.w * H.w
  wt := J.wt * H.w + J.w * H.wt
  wtt := qlMul H.w J.wtt + robinPullLp (J.wt * H.wt) +
    (robinPullLp (J.wt * H.wt) + qlMul J.w H.wtt)
  time x t := by
    change HasDerivAt (fun s : ℝ => J.w (x, (s : AddCircle T)) * H.w (x, (s : AddCircle T)))
      (J.wt (x, (t : AddCircle T)) * H.w (x, (t : AddCircle T)) +
        J.w (x, (t : AddCircle T)) * H.wt (x, (t : AddCircle T))) t
    exact (J.time x t).mul (H.time x t)
  weak := by
    have h₁ := qlWeakTime_mul H.time J.weak
    rw [qlMul_pull H.w J.wt, qlMul_pull H.wt J.wt, mul_comm H.w J.wt,
      mul_comm H.wt J.wt, add_comm _ (qlMul H.w J.wtt)] at h₁
    have h₂ := qlWeakTime_mul J.time H.weak
    rw [qlMul_pull J.w H.wt, qlMul_pull J.wt H.wt] at h₂
    rw [qlPull_add]
    exact qlWeakTime_add h₁ h₂

abbrev QLCoeff (D : Domain1D) (T : ℝ) := C(RobinClosedCyl D T × ℝ, ℝ)

private def qlAtState {D : Domain1D} {T : ℝ} (a : QLCoeff D T) (w : QLCMap D T) :
    QLCMap D T := a.comp (ContinuousMap.id _ |>.prodMk w)

private def qlPathDerivative {D : Domain1D} {T : ℝ} (a at' az : QLCoeff D T) : Prop :=
  ∀ (x : D.closed) (t : ℝ) {v : ℝ → ℝ} {vt : ℝ}, HasDerivAt v vt t →
    HasDerivAt (fun s : ℝ => a ((x, (s : AddCircle T)), v s))
      (at' ((x, (t : AddCircle T)), v t) + az ((x, (t : AddCircle T)), v t) * vt) t

private theorem qlAtState_deriv {D : Domain1D} {T : ℝ} {a at' az : QLCoeff D T}
    (ha : qlPathDerivative a at' az) {w wt : QLCMap D T} (hw : qlTimeDeriv w wt) :
    qlTimeDeriv (qlAtState a w) (qlAtState at' w + qlAtState az w * wt) := by
  intro x t
  exact ha x t (hw x t)

/-- The second time component uses the weak second derivative of the state. -/
private def QLTimeJet.chain {D : Domain1D} {T : ℝ} [Fact (0 < T)] (J : QLTimeJet D T)
    {a at' az att atz azz : QLCoeff D T} (ha : qlPathDerivative a at' az)
    (hat : qlPathDerivative at' att atz) (haz : qlPathDerivative az atz azz) : QLTimeJet D T where
  w := qlAtState a J.w
  wt := qlAtState at' J.w + qlAtState az J.w * J.wt
  wtt := robinPullLp (qlAtState att J.w + qlAtState atz J.w * J.wt) +
    (robinPullLp ((qlAtState atz J.w + qlAtState azz J.w * J.wt) * J.wt) +
      qlMul (qlAtState az J.w) J.wtt)
  time := qlAtState_deriv ha J.time
  weak := by
    have ht := qlWeakTime_classical (qlAtState_deriv hat J.time)
    have hz := qlWeakTime_mul (qlAtState_deriv haz J.time) J.weak
    rw [qlMul_pull (qlAtState az J.w) J.wt,
      qlMul_pull (qlAtState atz J.w + qlAtState azz J.w * J.wt) J.wt] at hz
    rw [qlPull_add]
    exact qlWeakTime_add ht hz

private def qlFromGraph {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (U : WeakH2TimeCylinder D T) (f ft : QLCMap D T) (h : robinGraphRep U f ft)
    (hd : qlTimeDeriv f ft) : QLTimeJet D T where
  w := f
  wt := ft
  wtt := U.val 2
  time := hd
  weak := by
    rw [← ((robinGraphRep_iff U f ft).mp h).2]
    exact U.property 1

private theorem qlFromGraph_eq {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (U : WeakH2TimeCylinder D T) (f ft : QLCMap D T) (h : robinGraphRep U f ft)
    (hd : qlTimeDeriv f ft) : (qlFromGraph U f ft h hd).graph = U := by
  apply Subtype.ext
  apply PiLp.ext
  intro j
  obtain ⟨h₀, h₁⟩ := (robinGraphRep_iff U f ft).mp h
  fin_cases j
  · exact h₀.symm
  · exact h₁.symm
  · rfl

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function Filter AddCircle
open scoped NNReal Topology

noncomputable section

abbrev qlBox (M : ℝ) : Set ℝ := Icc (-(M + 1)) (M + 1)

private theorem qlSigma_mem {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : qlSaturation M z ∈ qlBox M :=
  abs_le.mp ((qlSaturation_bound hM z).trans (by linarith))

private def qlSigma (M : ℝ) (j : ℕ) : ℝ → ℝ := iteratedDeriv j (qlSaturation M)

private theorem qlSigma_cont (M : ℝ) {j : ℕ} (hj : j ≤ 4) : Continuous (qlSigma M j) :=
  (qlSaturation_contDiff M).continuous_iteratedDeriv _ (by exact_mod_cast hj)

private theorem qlSigma_deriv (M : ℝ) {j : ℕ} (hj : j < 4) (z : ℝ) :
    HasDerivAt (qlSigma M j) (qlSigma M (j + 1) z) z := by
  unfold qlSigma
  rw [iteratedDeriv_succ]
  exact ((qlSaturation_contDiff M).differentiable_iteratedDeriv j (by exact_mod_cast hj) z).hasDerivAt

def qlFirstInBox {D : Domain1D} {T : ℝ} (M : ℝ) (a at' az : QLCoeff D T) : Prop :=
  ∀ (x : D.closed) (t z : ℝ), z ∈ qlBox M →
    HasFDerivWithinAt (fun p : ℝ × ℝ => a ((x, (p.1 : AddCircle T)), p.2))
      (at' ((x, (t : AddCircle T)), z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        az ((x, (t : AddCircle T)), z) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (univ ×ˢ qlBox M) (t, z)

private theorem qlFirstInBox_curve {D : Domain1D} {T : ℝ} {M t vt : ℝ}
    {a at' az : QLCoeff D T} (ha : qlFirstInBox M a at' az) (x : D.closed)
    {v : ℝ → ℝ} (hv : HasDerivAt v vt t) (hm : v t ∈ qlBox M)
    (hvM : ∀ᶠ s in 𝓝 t, v s ∈ qlBox M) :
    HasDerivAt (fun s : ℝ => a ((x, (s : AddCircle T)), v s))
      (at' ((x, (t : AddCircle T)), v t) + az ((x, (t : AddCircle T)), v t) * vt) t := by
  have hv' : ∀ᶠ s in 𝓝 t, (s, v s) ∈ (univ : Set ℝ) ×ˢ qlBox M :=
    hvM.mono (fun s hs => Set.mem_prod.mpr ⟨mem_univ s, hs⟩)
  have h := (ha x t (v t) hm).comp_hasDerivAt t ((hasDerivAt_id t).prodMk hv) hv'
  exact h.congr_deriv (by change _ * 1 + _ * vt = _; rw [mul_one])

private def qlClipCoeff {D : Domain1D} {T : ℝ} (M : ℝ) (a : QLCoeff D T) : QLCoeff D T :=
  a.comp ⟨fun p => (p.1, qlSaturation M p.2),
    continuous_fst.prodMk ((qlSaturation_contDiff M).continuous.comp continuous_snd)⟩

private def qlClipJet {D : Domain1D} {T : ℝ} (M : ℝ) {j : ℕ} (hj : j ≤ 4) : QLCoeff D T :=
  ⟨fun p => qlSigma M j p.2, (qlSigma_cont M hj).comp continuous_snd⟩

private theorem qlClipCoeff_path {D : Domain1D} {T M : ℝ} (hM : 0 ≤ M)
    {a at' az : QLCoeff D T} (ha : qlFirstInBox M a at' az) :
    qlPathDerivative (qlClipCoeff M a) (qlClipCoeff M at')
      (qlClipCoeff M az * qlClipJet M (j := 1) (by decide)) := by
  intro x t v vt hv
  have H := qlFirstInBox_curve ha x ((qlSigma_deriv M (j := 0) (by decide) (v t)).scomp t hv)
    (qlSigma_mem hM (v t)) (Eventually.of_forall fun s => qlSigma_mem hM (v s))
  refine H.congr_deriv ?_
  simp only [qlClipCoeff, qlClipJet, smul_eq_mul, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.mul_apply, Function.comp_apply, show qlSigma M 0 =
      qlSaturation M by simp only [qlSigma, iteratedDeriv_zero]]
  ring

private theorem qlClipState_path {D : Domain1D} {T M : ℝ} (hM : 0 ≤ M)
    {az atz azz : QLCoeff D T} (haz : qlFirstInBox M az atz azz) :
    qlPathDerivative (qlClipCoeff M az * qlClipJet M (j := 1) (by decide))
      (qlClipCoeff M atz * qlClipJet M (j := 1) (by decide))
      (qlClipCoeff M azz * (qlClipJet M (j := 1) (by decide)) ^ 2 +
        qlClipCoeff M az * qlClipJet M (j := 2) (by decide)) := by
  intro x t v vt hv
  have h₁ := qlClipCoeff_path hM haz x t hv
  have h₂ := (qlSigma_deriv M (j := 1) (by decide) (v t)).scomp t hv
  refine (h₁.mul h₂).congr_deriv ?_
  simp only [qlClipCoeff, qlClipJet, ContinuousMap.coe_mk, ContinuousMap.mul_apply,
    ContinuousMap.add_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply, smul_eq_mul,
    Function.comp_apply]
  ring

/-- The saturated composition as an actual weak time graph, with its L² second component. -/
private def QLTimeJet.saturate {D : Domain1D} {T M : ℝ} [Fact (0 < T)]
    (J : QLTimeJet D T) (hM : 0 ≤ M) {a at' az att atz azz : QLCoeff D T}
    (ha : qlFirstInBox M a at' az) (hat : qlFirstInBox M at' att atz)
    (haz : qlFirstInBox M az atz azz) : QLTimeJet D T :=
  J.chain (qlClipCoeff_path hM ha) (qlClipCoeff_path hM hat) (qlClipState_path hM haz)

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function Filter AddCircle
open scoped NNReal

noncomputable section

def qlSized {D : Domain1D} {T : ℝ} (s : Set ℝ) (a : QLCoeff D T) (E : ℝ) : Prop :=
  ∀ p z, z ∈ s → |a (p, z)| ≤ E

def qlStateLip {D : Domain1D} {T : ℝ} (s : Set ℝ) (a : QLCoeff D T) (E : ℝ) : Prop :=
  ∀ p z y, z ∈ s → y ∈ s → |a (p, z) - a (p, y)| ≤ E * |z - y|

structure QLScalarBound {D : Domain1D} {T : ℝ} (s : Set ℝ) (a : QLCoeff D T) (E L : ℝ) : Prop where
  size : qlSized s a E
  lip : qlStateLip s a L

private theorem qlStateLip_of_first {D : Domain1D} {T M E : ℝ} {a at' az : QLCoeff D T}
    (ha : qlFirstInBox M a at' az) (hz : qlSized (qlBox M) az E) :
    qlStateLip (qlBox M) a E := by
  intro p z y hz' hy'
  obtain ⟨x, τ⟩ := p
  have hsurj : Surjective (fun t : ℝ => (t : AddCircle T)) := QuotientAddGroup.mk_surjective
  obtain ⟨t, rfl⟩ := hsurj τ
  have hseg (u v : ℝ) (hu : u ∈ qlBox M) (hv : v ∈ qlBox M) (huv : u ≤ v) :
      |a ((x, (t : AddCircle T)), v) - a ((x, (t : AddCircle T)), u)| ≤ E * (v-u) := by
    have hsub : Icc u v ⊆ qlBox M := Icc_subset_Icc hu.1 hv.2
    have hd (w : ℝ) (hw : w ∈ Icc u v) :
        HasDerivWithinAt (fun z => a ((x, (t : AddCircle T)), z))
          (az ((x, (t : AddCircle T)), w)) (Icc u v) w := by
      have hm : MapsTo (fun z : ℝ => (t, z)) (Icc u v) (univ ×ˢ qlBox M) :=
        fun z hz => ⟨mem_univ t, hsub hz⟩
      have H := (ha x t w (hsub hw)).comp_hasDerivWithinAt w
        (((hasDerivAt_const w t).prodMk (hasDerivAt_id w)).hasDerivWithinAt) hm
      refine H.congr_deriv ?_
      change at' ((x, (t : AddCircle T)), w) * (0 : ℝ) + az ((x, (t : AddCircle T)), w) * 1 = _
      ring
    have hb (w : ℝ) (hw : w ∈ Ico u v) : ‖az ((x, (t : AddCircle T)), w)‖ ≤ E := by
      rw [Real.norm_eq_abs]
      exact hz (x, (t : AddCircle T)) w (hsub (Ico_subset_Icc_self hw))
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment' hd hb v ⟨huv, le_rfl⟩
  rcases le_total y z with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hseg y z hy' hz' h
  · rw [abs_sub_comm (a ((x, (t : AddCircle T)), z)), abs_sub_comm z,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hseg z y hz' hy' h

private theorem QLScalarBound.clip {D : Domain1D} {T M E L : ℝ} {a : QLCoeff D T}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (h : QLScalarBound (qlBox M) a E L) :
    QLScalarBound univ (qlClipCoeff M a) E L := by
  refine ⟨fun p z _ => h.size p _ (qlSigma_mem hM z), ?_⟩
  intro p z y _ _
  have hd : |qlSaturation M z - qlSaturation M y| ≤ |z - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (qlSaturation_lipschitz M).dist_le_mul z y
  exact (h.lip p _ _ (qlSigma_mem hM z) (qlSigma_mem hM y)).trans
    (mul_le_mul_of_nonneg_left hd hL)

private theorem QLScalarBound.add {D : Domain1D} {T E L F K : ℝ} {s : Set ℝ} {a b : QLCoeff D T}
    (h : QLScalarBound s a E L) (g : QLScalarBound s b F K) :
    QLScalarBound s (a + b) (E + F) (L + K) := by
  refine ⟨fun p z hz => (abs_add_le ..).trans (add_le_add (h.size p z hz) (g.size p z hz)), ?_⟩
  intro p z y hz hy
  simp only [ContinuousMap.add_apply]
  rw [show a (p,z) + b (p,z) - (a (p,y) + b (p,y)) =
    (a (p,z) - a (p,y)) + (b (p,z) - b (p,y)) by ring, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h.lip p z y hz hy) (g.lip p z y hz hy))

private theorem QLScalarBound.mul {D : Domain1D} {T E L F K : ℝ} {s : Set ℝ} {a b : QLCoeff D T}
    (h : QLScalarBound s a E L) (g : QLScalarBound s b F K) (hE : 0 ≤ E) (_hF : 0 ≤ F) :
    QLScalarBound s (a * b) (E * F) (L * F + E * K) := by
  refine ⟨?_, ?_⟩
  · intro p z hz
    rw [ContinuousMap.mul_apply, abs_mul]
    exact mul_le_mul (h.size p z hz) (g.size p z hz) (abs_nonneg _) hE
  · intro p z y hz hy
    simp only [ContinuousMap.mul_apply]
    rw [show a (p,z) * b (p,z) - a (p,y) * b (p,y) =
      (a (p,z) - a (p,y)) * b (p,z) + a (p,y) * (b (p,z) - b (p,y)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ L * |z-y| * F + E * (K * |z-y|) :=
        add_le_add (mul_le_mul (h.lip p z y hz hy) (g.size p z hz) (abs_nonneg _)
          ((abs_nonneg _).trans (h.lip p z y hz hy)))
          (mul_le_mul (h.size p y hy) (g.lip p z y hz hy) (abs_nonneg _) hE)
      _ = _ := by ring

private theorem QLScalarBound.mono {D : Domain1D} {T E L F K : ℝ} {s : Set ℝ} {a : QLCoeff D T}
    (h : QLScalarBound s a E L) (hE : E ≤ F) (hL : L ≤ K) : QLScalarBound s a F K :=
  ⟨fun p z hz => (h.size p z hz).trans hE,
    fun p z y hz hy => (h.lip p z y hz hy).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))⟩

private theorem qlClipJet_bound {D : Domain1D} {T M C : ℝ} {j : ℕ} (hj : j < 4)
    (h₀ : ℝ) (hb : ∀ z, |qlSigma M j z| ≤ h₀) (hC : ∀ z, |qlSigma M (j + 1) z| ≤ C) :
    QLScalarBound univ (qlClipJet (D := D) (T := T) M (j := j) hj.le) h₀ C := by
  refine ⟨fun _ z _ => hb z, ?_⟩
  intro _ z y _ _
  have H (a b : ℝ) (hab : a ≤ b) : |qlSigma M j b - qlSigma M j a| ≤ C * (b-a) := by
    simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun w _ => (qlSigma_deriv M hj w).hasDerivWithinAt)
      (fun w _ => by simpa only [Real.norm_eq_abs] using hC w) b ⟨hab, le_rfl⟩
  change |qlSigma M j z - qlSigma M j y| ≤ _
  rcases le_total y z with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact H y z h
  · rw [abs_sub_comm (qlSigma M j z), abs_sub_comm z, abs_of_nonneg (sub_nonneg.mpr h)]
    exact H z y h

private theorem qlSigma_one_bound (M z : ℝ) : |qlSigma M 1 z| ≤ 1 := by
  obtain ⟨d, hd, h⟩ := qlSaturation_hasDerivAt M z
  have H := qlSigma_deriv M (j := 0) (by decide) z
  have he : qlSigma M 1 z = d := by
    exact (by simpa only [qlSigma, iteratedDeriv_zero] using H :
      HasDerivAt (qlSaturation M) (qlSigma M 1 z) z).unique h
  rw [he, abs_of_nonneg hd.1]
  exact hd.2

/-- The state derivatives of the saturated coefficient through second order,
including the second-derivative state Lipschitz bound. -/
private theorem qlSaturation_bounds {D : Domain1D} {T M E C₂ C₃ : ℝ}
    {a at' az att atz azz : QLCoeff D T} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hs₂ : ∀ z, |qlSigma M 2 z| ≤ C₂)
    (hs₃ : ∀ z, |qlSigma M 3 z| ≤ C₃)
    (ha : qlFirstInBox M a at' az) (hat : qlFirstInBox M at' att atz)
    (haz : qlFirstInBox M az atz azz)
    (b₀ : qlSized (qlBox M) a E) (bt : qlSized (qlBox M) at' E) (bz : qlSized (qlBox M) az E)
    (btt : QLScalarBound (qlBox M) att E E) (btz : QLScalarBound (qlBox M) atz E E)
    (bzz : QLScalarBound (qlBox M) azz E E) :
    let F := E * (1 + 3 * C₂ + C₃)
    let s₁ := qlClipJet (D := D) (T := T) M (j := 1) (by decide)
    let s₂ := qlClipJet (D := D) (T := T) M (j := 2) (by decide)
    QLScalarBound univ (qlClipCoeff M a) F F ∧
    QLScalarBound univ (qlClipCoeff M at') F F ∧
    QLScalarBound univ (qlClipCoeff M az * s₁) F F ∧
    QLScalarBound univ (qlClipCoeff M att) F F ∧
    QLScalarBound univ (qlClipCoeff M atz * s₁) F F ∧
    QLScalarBound univ (qlClipCoeff M azz * s₁ ^ 2 + qlClipCoeff M az * s₂) F F := by
  dsimp only
  have B₀ := (QLScalarBound.mk b₀ (qlStateLip_of_first ha bz)).clip hM hE
  have Bt := (QLScalarBound.mk bt (qlStateLip_of_first hat btz.size)).clip hM hE
  have Bz := (QLScalarBound.mk bz (qlStateLip_of_first haz bzz.size)).clip hM hE
  have Btt := btt.clip hM hE
  have Btz := btz.clip hM hE
  have Bzz := bzz.clip hM hE
  have H₁ := qlClipJet_bound (D := D) (T := T) (j := 1) (by decide) 1 (qlSigma_one_bound M) hs₂
  have H₂ := qlClipJet_bound (D := D) (T := T) (j := 2) (by decide) C₂ hs₂ hs₃
  have Hz := Bz.mul H₁ hE zero_le_one
  have Htz := Btz.mul H₁ hE zero_le_one
  have Hzz := ((Bzz.mul (H₁.mul H₁ zero_le_one zero_le_one) hE (by norm_num)).add (Bz.mul H₂ hE h₂))
  rw [← pow_two] at Hzz
  have p := mul_nonneg hE h₂
  have q := mul_nonneg hE h₃
  exact ⟨B₀.mono (by nlinarith) (by nlinarith), Bt.mono (by nlinarith) (by nlinarith),
    Hz.mono (by nlinarith) (by nlinarith), Btt.mono (by nlinarith) (by nlinarith),
    Htz.mono (by nlinarith) (by nlinarith), Hzz.mono (by nlinarith) (by ring_nf; linarith)⟩

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set AddCircle

noncomputable section

private def qlLiftValue {D : Domain1D} {L R : BoundaryOp1D} {T : ℝ} [Fact (0 < T)]
    {S : RobinInverseData D T} (hS : RobinInverseRegular L R S) (ℓ : QLTimeJet D T) : QLTimeJet D T :=
  ℓ.add (qlFromGraph S.U S.w S.wt hS.valRep hS.time)

private def qlLiftGradient {D : Domain1D} {L R : BoundaryOp1D} {T : ℝ} [Fact (0 < T)]
    {S : RobinInverseData D T} (hS : RobinInverseRegular L R S) (ℓx : QLTimeJet D T) : QLTimeJet D T :=
  ℓx.add (qlFromGraph S.Q S.q S.qt hS.gradRep hS.gradTime)

/-- Lower-order terms for the source update: the first two graph components have continuous
representatives, but the second derivatives of the value and gradient are taken from the weak graphs. -/
private def qlReactionGraph {D : Domain1D} {L R : BoundaryOp1D} {T M : ℝ} [Fact (0 < T)]
    {S : RobinInverseData D T} (hS : RobinInverseRegular L R S) (ℓ : QLTimeJet D T)
    (hM : 0 ≤ M) {a at' az att atz azz : QLCoeff D T}
    (ha : qlFirstInBox M a at' az) (hat : qlFirstInBox M at' att atz)
    (haz : qlFirstInBox M az atz azz) : QLTimeJet D T :=
  (qlLiftValue hS ℓ).saturate hM ha hat haz

private def qlDriftGraph {D : Domain1D} {L R : BoundaryOp1D} {T M : ℝ} [Fact (0 < T)]
    {S : RobinInverseData D T} (hS : RobinInverseRegular L R S) (ℓ ℓx : QLTimeJet D T)
    (hM : 0 ≤ M) {b bt bz btt btz bzz : QLCoeff D T}
    (hb : qlFirstInBox M b bt bz) (hbt : qlFirstInBox M bt btt btz)
    (hbz : qlFirstInBox M bz btz bzz) : QLTimeJet D T :=
  ((qlLiftValue hS ℓ).saturate hM hb hbt hbz).mul (qlLiftGradient hS ℓx)

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function MeasureTheory Filter AddCircle
open scoped ENNReal NNReal

noncomputable section

private theorem qlLp_of_ae_bound {D : Domain1D} {T A : ℝ} [Fact (0 < T)]
    {U : CylLp D T} (hA : 0 ≤ A) (h : ∀ᵐ p ∂(cylMeasure D T), ‖U p‖ ≤ A) :
    ‖U‖ ≤ √D.length * A := by
  have : IsFiniteMeasure (volume.restrict (Ioc D.a D.b)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Ioc]⟩
  have hm : (cylMeasure D T).real univ = D.length := by
    rw [Measure.real_def, ← univ_prod_univ, cylMeasure, Measure.prod_prod]
    rw [show (haarAddCircle (T := T)) univ = 1 from measure_univ, mul_one,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr D.hab.le)]
    rfl
  have H := Lp.norm_le_of_ae_bound hA h
  change ‖U‖ ≤ ((cylMeasure D T).real univ) ^ ((2 : ℝ≥0∞).toReal⁻¹) * A at H
  rwa [hm, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at H

theorem qlPull_norm {D : Domain1D} {T : ℝ} [Fact (0 < T)] (f : QLCMap D T) :
    ‖robinPullLp f‖ ≤ √D.length * ‖f‖ := by
  apply qlLp_of_ae_bound (norm_nonneg _)
  filter_upwards [robinPullLp_ae f] with p hp
  rw [hp, Complex.norm_real]
  exact ContinuousMap.norm_coe_le_norm f (robinPullCircle p)

private theorem qlMul_norm {D : Domain1D} {T : ℝ} [Fact (0 < T)] (f : QLCMap D T)
    (U : CylLp D T) : ‖qlMul f U‖ ≤ ‖f‖ * ‖U‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [qlMul_ae f U] with p hp
  rw [hp, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f (robinPullCircle p)) (norm_nonneg _)

private theorem qlMul_sub {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (f g : QLCMap D T) (U V : CylLp D T) :
    qlMul f U - qlMul g V = qlMul (f - g) U + qlMul g (U - V) := by
  apply Lp.ext
  filter_upwards [qlMul_ae f U, qlMul_ae g V, qlMul_ae (f - g) U, qlMul_ae g (U - V),
    Lp.coeFn_sub (qlMul f U) (qlMul g V), Lp.coeFn_add (qlMul (f - g) U) (qlMul g (U - V)),
    Lp.coeFn_sub U V] with p hf hg hfg hUV h₁ h₂ h₃
  rw [h₁, h₂, Pi.sub_apply, Pi.add_apply, hf, hg, hfg, hUV, h₃, Pi.sub_apply,
    ContinuousMap.sub_apply, Complex.ofReal_sub]
  ring

private theorem qlMul_sub_norm {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (f g : QLCMap D T) (U V : CylLp D T) :
    ‖qlMul f U - qlMul g V‖ ≤ ‖f - g‖ * ‖U‖ + ‖g‖ * ‖U - V‖ := by
  rw [qlMul_sub]
  exact (norm_add_le ..).trans (add_le_add (qlMul_norm ..) (qlMul_norm ..))

private theorem qlGraph_norm_comp {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (U : WeakH2TimeCylinder D T) (j : Fin 3) : ‖U.val j‖ ≤ ‖U‖ :=
  PiLp.norm_apply_le (p := 2) U.val j

theorem qlGraph_norm_le_sum {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (U : WeakH2TimeCylinder D T) : ‖U‖ ≤ ‖U.val 0‖ + ‖U.val 1‖ + ‖U.val 2‖ := by
  have H := weakH2TimeCylinder_norm_sq U
  rw [Fin.sum_univ_three] at H
  nlinarith [norm_nonneg U, norm_nonneg (U.val 0), norm_nonneg (U.val 1), norm_nonneg (U.val 2),
    mul_nonneg (norm_nonneg (U.val 0)) (norm_nonneg (U.val 1)),
    mul_nonneg (norm_nonneg (U.val 0)) (norm_nonneg (U.val 2)),
    mul_nonneg (norm_nonneg (U.val 1)) (norm_nonneg (U.val 2))]

def qlInverseK (D : Domain1D) (T ν Λ : ℝ) : ℝ :=
  max (max Λ⁻¹ (√(2/(ν*Λ)))) (max (robinEmbedConst T (robinH2_valueConst D ν Λ))
    (robinEmbedConst T (robinH2_gradientConst D ν Λ)))

def QLTimeJet.Bounded {D : Domain1D} {T : ℝ} [Fact (0 < T)] (J : QLTimeJet D T) (U : ℝ) : Prop :=
  ‖J.w‖ ≤ U ∧ ‖J.wt‖ ≤ U ∧ ‖J.wtt‖ ≤ U

private def QLTimeJet.SubBound {D : Domain1D} {T : ℝ} [Fact (0 < T)] (J H : QLTimeJet D T) (Z : ℝ) : Prop :=
  ‖J.w - H.w‖ ≤ Z ∧ ‖J.wt - H.wt‖ ≤ Z ∧ ‖J.wtt - H.wtt‖ ≤ Z

private theorem qlSubBound_add_left {D : Domain1D} {T Z : ℝ} [Fact (0 < T)]
    (I J H : QLTimeJet D T) (h : J.SubBound H Z) : (I.add J).SubBound (I.add H) Z := by
  simpa only [QLTimeJet.SubBound, QLTimeJet.add, add_sub_add_left_eq_sub] using h

private theorem qlBound_add {D : Domain1D} {T Z U : ℝ} [Fact (0 < T)]
    (J H : QLTimeJet D T) (hj : J.Bounded Z) (hh : H.Bounded U) : (J.add H).Bounded (Z + U) :=
  ⟨(norm_add_le ..).trans (add_le_add hj.1 hh.1),
    (norm_add_le ..).trans (add_le_add hj.2.1 hh.2.1),
    (norm_add_le ..).trans (add_le_add hj.2.2 hh.2.2)⟩

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set AddCircle

noncomputable section

private theorem qlAtState_size {D : Domain1D} {T E : ℝ} {a : QLCoeff D T}
    [Fact (0 < T)] (hE : 0 ≤ E) (hb : qlSized univ a E) (w : QLCMap D T) : ‖qlAtState a w‖ ≤ E :=
  (ContinuousMap.norm_le _ hE).mpr (fun p => by
    rw [Real.norm_eq_abs]
    exact hb p (w p) (mem_univ _))

private theorem qlAtState_sub {D : Domain1D} {T E : ℝ} {a : QLCoeff D T}
    [Fact (0 < T)] (hE : 0 ≤ E) (hb : qlStateLip univ a E) (w v : QLCMap D T) :
    ‖qlAtState a w - qlAtState a v‖ ≤ E * ‖w - v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hE (norm_nonneg _))).mpr
  intro p
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  refine (hb p (w p) (v p) (mem_univ _) (mem_univ _)).trans (mul_le_mul_of_nonneg_left ?_ hE)
  simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (w - v) p

private theorem qlNorm_sub_add {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖(a + b) - (c + d)‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [add_sub_add_comm]
  exact norm_add_le ..

private theorem qlNorm_sub_mul {D : Domain1D} {T : ℝ} [Fact (0 < T)] (a b c d : QLCMap D T) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  exact (norm_add_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))

private theorem qlNorm_sub_bound {D : Domain1D} {T : ℝ} [Fact (0 < T)]
    (w v : QLCMap D T) : ‖robinPullLp w - robinPullLp v‖ ≤ √D.length * ‖w - v‖ := by
  rw [← qlPull_sub]; exact qlPull_norm _

private theorem qlChain_continuous_bounds {D : Domain1D} {T E U Z : ℝ} [Fact (0 < T)]
    {a at' az att atz azz : QLCoeff D T} (J H : QLTimeJet D T)
    (ha : qlPathDerivative a at' az) (hat : qlPathDerivative at' att atz)
    (haz : qlPathDerivative az atz azz) (hE : 0 ≤ E) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (b₀ : QLScalarBound univ a E E) (bt : QLScalarBound univ at' E E)
    (bz : QLScalarBound univ az E E) (btt : QLScalarBound univ att E E)
    (btz : QLScalarBound univ atz E E) (bzz : QLScalarBound univ azz E E)
    (hJ : J.Bounded U) (hH : H.Bounded U) (hD : J.SubBound H Z) :
    let I := J.chain ha hat haz
    let K := H.chain ha hat haz
    ‖I.w‖ ≤ E ∧ ‖I.wt‖ ≤ E * (1 + U) ∧
    ‖I.wtt‖ ≤ E * (√D.length * (1 + U)^2 + U) ∧
    ‖I.w - K.w‖ ≤ E * Z ∧ ‖I.wt - K.wt‖ ≤ E * Z * (2+U) ∧
    ‖I.wtt - K.wtt‖ ≤ E * Z * (√D.length * (3+4*U+U^2) + (1+U)) := by
  dsimp only [QLTimeJet.chain]
  have hEU : 0 ≤ E + E * U := add_nonneg hE (mul_nonneg hE hU)
  have hDZ : 0 ≤ E*Z+(E*Z*U+E*Z) := by positivity
  have bs (b : QLCoeff D T) (hb : QLScalarBound univ b E E) (u : QLCMap D T) :
      ‖qlAtState b u‖ ≤ E := qlAtState_size hE hb.size u
  have ds (b : QLCoeff D T) (hb : QLScalarBound univ b E E) :
      ‖qlAtState b J.w - qlAtState b H.w‖ ≤ E * Z :=
    (qlAtState_sub hE hb.lip J.w H.w).trans (mul_le_mul_of_nonneg_left hD.1 hE)
  have P (b : QLCoeff D T) (hb : QLScalarBound univ b E E) :
      ‖qlAtState b J.w * J.wt‖ ≤ E * U :=
    (norm_mul_le ..).trans (mul_le_mul (bs b hb _) hJ.2.1 (norm_nonneg _) hE)
  have dp (b : QLCoeff D T) (hb : QLScalarBound univ b E E) :
      ‖qlAtState b J.w * J.wt - qlAtState b H.w * H.wt‖ ≤ E*Z*U + E*Z :=
    (qlNorm_sub_mul ..).trans (add_le_add
      (mul_le_mul (ds b hb) hJ.2.1 (norm_nonneg _) (mul_nonneg hE hZ))
      (mul_le_mul (bs b hb _) hD.2.1 (norm_nonneg _) hE))
  let C (I : QLTimeJet D T) := qlAtState atz I.w + qlAtState azz I.w * I.wt
  let B (I : QLTimeJet D T) := qlAtState att I.w + qlAtState atz I.w * I.wt
  have dB : ‖B J - B H‖ ≤ E*Z + (E*Z*U + E*Z) :=
    (qlNorm_sub_add ..).trans (add_le_add (ds att btt) (dp atz btz))
  have dC : ‖C J - C H‖ ≤ E*Z + (E*Z*U + E*Z) :=
    (qlNorm_sub_add ..).trans (add_le_add (ds atz btz) (dp azz bzz))
  have bB : ‖B J‖ ≤ E + E * U := (norm_add_le ..).trans (add_le_add (bs att btt _) (P atz btz))
  have bCJ : ‖C J‖ ≤ E + E * U := (norm_add_le ..).trans (add_le_add (bs atz btz _) (P azz bzz))
  have bCH : ‖C H‖ ≤ E + E * U := (norm_add_le ..).trans (add_le_add (bs atz btz _)
    ((norm_mul_le ..).trans (mul_le_mul (bs azz bzz _) hH.2.1 (norm_nonneg _) hE)))
  have b_q := (qlMul_norm (qlAtState az J.w) J.wtt).trans
    (mul_le_mul (bs az bz _) hJ.2.2 (norm_nonneg _) hE)
  have d_q := (qlMul_sub_norm (qlAtState az J.w) (qlAtState az H.w) J.wtt H.wtt).trans
    (add_le_add (mul_le_mul (ds az bz) hJ.2.2 (norm_nonneg _) (mul_nonneg hE hZ))
      (mul_le_mul (bs az bz _) hD.2.2 (norm_nonneg _) hE))
  have m₀ : 0 ≤ √D.length := Real.sqrt_nonneg _
  refine ⟨bs a b₀ _, ?_, ?_, ds a b₀, ?_, ?_⟩
  · calc
      _ ≤ E + E*U := (norm_add_le ..).trans (add_le_add (bs at' bt _) (P az bz))
      _ = _ := by ring
  · change ‖robinPullLp (B J) + (robinPullLp (C J * J.wt) + qlMul (qlAtState az J.w) J.wtt)‖ ≤ _
    calc
      _ ≤ √D.length * (E+E*U) + (√D.length * ((E+E*U)*U) + E*U) := by
        refine (norm_add_le ..).trans (add_le_add ((qlPull_norm _).trans
          (mul_le_mul_of_nonneg_left bB m₀)) ((norm_add_le ..).trans (add_le_add ?_ b_q)))
        exact (qlPull_norm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
          (mul_le_mul bCJ hJ.2.1 (norm_nonneg _) hEU)) m₀)
      _ = _ := by ring
  · calc
      _ ≤ E*Z + (E*Z*U + E*Z) := (qlNorm_sub_add ..).trans (add_le_add (ds at' bt) (dp az bz))
      _ = _ := by ring
  · change ‖(robinPullLp (B J) + (robinPullLp (C J * J.wt) + qlMul (qlAtState az J.w) J.wtt)) -
      (robinPullLp (B H) + (robinPullLp (C H * H.wt) + qlMul (qlAtState az H.w) H.wtt))‖ ≤ _
    calc
      _ ≤ √D.length*(E*Z+(E*Z*U+E*Z)) +
          (√D.length*((E*Z+(E*Z*U+E*Z))*U + (E+E*U)*Z) + (E*Z*U+E*Z)) := by
        refine (qlNorm_sub_add ..).trans (add_le_add ((qlNorm_sub_bound ..).trans
          (mul_le_mul_of_nonneg_left dB m₀)) ((qlNorm_sub_add ..).trans (add_le_add ?_ d_q)))
        exact (qlNorm_sub_bound ..).trans (mul_le_mul_of_nonneg_left ((qlNorm_sub_mul ..).trans
          (add_le_add (mul_le_mul dC hJ.2.1 (norm_nonneg _) hDZ)
            (mul_le_mul bCH hD.2.1 (norm_nonneg _) hEU))) m₀)
      _ = _ := by ring

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set AddCircle

noncomputable section

private theorem qlProduct_bounds {D : Domain1D} {T E U Z : ℝ} [Fact (0 < T)]
    (J H Q W : QLTimeJet D T) (hE : 0 ≤ E) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hH₀ : ‖H.w‖ ≤ E) (hH₁ : ‖H.wt‖ ≤ E*(1+U))
    (hJ₂ : ‖J.wtt‖ ≤ E*(√D.length*(1+U)^2+U))
    (e₀ : ‖J.w-H.w‖ ≤ E*Z) (e₁ : ‖J.wt-H.wt‖ ≤ E*Z*(2+U))
    (e₂ : ‖J.wtt-H.wtt‖ ≤ E*Z*(√D.length*(3+4*U+U^2)+(1+U)))
    (hQ : Q.Bounded U) (hW : W.Bounded U) (hD : Q.SubBound W Z) :
    let m := √D.length
    let p₀ := m
    let p₁ := m*(2+U)
    let p₂ := m*(3+4*U+U^2)+(1+U)
    let d₀ := U*p₀+m
    let d₁ := U*p₁+(1+U)*m+U*p₀+m
    let d₂ := U*p₂+(m*(1+U)^2+U)+2*U*p₁+2*(1+U)*m+(U+1)
    ‖robinPullLp (J.mul Q).w - robinPullLp (H.mul W).w‖ ≤ E*Z*d₀ ∧
    ‖robinPullLp (J.mul Q).wt - robinPullLp (H.mul W).wt‖ ≤ E*Z*d₁ ∧
    ‖(J.mul Q).wtt - (H.mul W).wtt‖ ≤ E*Z*d₂ := by
  dsimp only [QLTimeJet.mul]
  have m₀ : 0 ≤ √D.length := Real.sqrt_nonneg _
  have eZ : 0 ≤ E*Z := mul_nonneg hE hZ
  have eZ₁ : 0 ≤ E*Z*(2+U) := by positivity
  have eH : 0 ≤ E*(1+U) := by positivity
  have eJ : 0 ≤ E*(√D.length*(1+U)^2+U) := by positivity
  have a₀ : ‖J.w*Q.w-H.w*W.w‖ ≤ E*Z*U + E*Z :=
    (qlNorm_sub_mul ..).trans (add_le_add (mul_le_mul e₀ hQ.1 (norm_nonneg _) eZ)
      (mul_le_mul hH₀ hD.1 (norm_nonneg _) hE))
  have a₁ : ‖J.wt*Q.w-H.wt*W.w‖ ≤ E*Z*(2+U)*U + E*(1+U)*Z :=
    (qlNorm_sub_mul ..).trans (add_le_add (mul_le_mul e₁ hQ.1 (norm_nonneg _) eZ₁)
      (mul_le_mul hH₁ hD.1 (norm_nonneg _) eH))
  have a₂ : ‖J.w*Q.wt-H.w*W.wt‖ ≤ E*Z*U + E*Z :=
    (qlNorm_sub_mul ..).trans (add_le_add (mul_le_mul e₀ hQ.2.1 (norm_nonneg _) eZ)
      (mul_le_mul hH₀ hD.2.1 (norm_nonneg _) hE))
  have a₃ : ‖J.wt*Q.wt-H.wt*W.wt‖ ≤ E*Z*(2+U)*U + E*(1+U)*Z :=
    (qlNorm_sub_mul ..).trans (add_le_add (mul_le_mul e₁ hQ.2.1 (norm_nonneg _) eZ₁)
      (mul_le_mul hH₁ hD.2.1 (norm_nonneg _) eH))
  have P₁ := (qlNorm_sub_bound (J.wt*Q.wt) (H.wt*W.wt)).trans (mul_le_mul_of_nonneg_left a₃ m₀)
  have P₂ := (qlMul_sub_norm Q.w W.w J.wtt H.wtt).trans
    (add_le_add (mul_le_mul hD.1 hJ₂ (norm_nonneg _) hZ)
      (mul_le_mul hW.1 e₂ (norm_nonneg _) hU))
  have P₃ : ‖qlMul J.w Q.wtt - qlMul H.w W.wtt‖ ≤ E*Z*U + E*Z :=
    (qlMul_sub_norm ..).trans (add_le_add (mul_le_mul e₀ hQ.2.2 (norm_nonneg _) eZ)
      (mul_le_mul hH₀ hD.2.2 (norm_nonneg _) hE))
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ √D.length * (E*Z*U + E*Z) :=
        (qlNorm_sub_bound ..).trans (mul_le_mul_of_nonneg_left a₀ m₀)
      _ = _ := by ring
  · calc
      _ ≤ √D.length * ((E*Z*(2+U)*U + E*(1+U)*Z) + (E*Z*U + E*Z)) :=
        (qlNorm_sub_bound ..).trans (mul_le_mul_of_nonneg_left
          ((qlNorm_sub_add ..).trans (add_le_add a₁ a₂)) m₀)
      _ = _ := by ring
  · calc
      _ ≤ (_ + _) + (_ + _) := (qlNorm_sub_add ..).trans (add_le_add
        ((qlNorm_sub_add ..).trans (add_le_add P₂ P₁)) ((qlNorm_sub_add ..).trans (add_le_add P₁ P₃)))
      _ = _ := by ring

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set AddCircle

noncomputable section

theorem qlInverseK_bounds (D : Domain1D) (T ν Λ : ℝ) :
    let K := qlInverseK D T ν Λ
    Λ⁻¹ ≤ K ∧ √(2/(ν*Λ)) ≤ K ∧ robinEmbedConst T (robinH2_valueConst D ν Λ) ≤ K ∧
      robinEmbedConst T (robinH2_gradientConst D ν Λ) ≤ K := by
  dsimp only [qlInverseK]
  exact ⟨(le_max_left ..).trans (le_max_left ..), (le_max_right ..).trans (le_max_left ..),
    (le_max_left ..).trans (le_max_right ..), (le_max_right ..).trans (le_max_right ..)⟩

private theorem qlInverse_bound {D : Domain1D} {T ν Λ : ℝ} [Fact (0 < T)] {L R : BoundaryOp1D}
    {S : RobinInverseData D T} (hs : RobinInverseRegular L R S) {r : ℝ} (hr : 0 ≤ r)
    (h : RobinInverseBound ν Λ r S) :
    (qlFromGraph S.U S.w S.wt hs.valRep hs.time).Bounded (qlInverseK D T ν Λ * r) ∧
    (qlFromGraph S.Q S.q S.qt hs.gradRep hs.gradTime).Bounded (qlInverseK D T ν Λ * r) := by
  obtain ⟨hU, hQ, hw, hwt, hq, hqt⟩ := h
  obtain ⟨kU, kQ, kw, kq⟩ := qlInverseK_bounds D T ν Λ
  exact ⟨⟨hw.trans (mul_le_mul_of_nonneg_right kw hr), hwt.trans (mul_le_mul_of_nonneg_right kw hr),
    (qlGraph_norm_comp S.U 2).trans (hU.trans (mul_le_mul_of_nonneg_right kU hr))⟩,
    ⟨hq.trans (mul_le_mul_of_nonneg_right kq hr), hqt.trans (mul_le_mul_of_nonneg_right kq hr),
      (qlGraph_norm_comp S.Q 2).trans (hQ.trans (mul_le_mul_of_nonneg_right kQ hr))⟩⟩

private theorem qlInverse_sub_bound {D : Domain1D} {T ν Λ : ℝ} [Fact (0 < T)] {L R : BoundaryOp1D}
    {S V : RobinInverseData D T} (hs : RobinInverseRegular L R S) (hv : RobinInverseRegular L R V)
    {r : ℝ} (hr : 0 ≤ r) (h : RobinInverseBound ν Λ r (S.sub V)) :
    (qlFromGraph S.U S.w S.wt hs.valRep hs.time).SubBound
      (qlFromGraph V.U V.w V.wt hv.valRep hv.time) (qlInverseK D T ν Λ * r) ∧
    (qlFromGraph S.Q S.q S.qt hs.gradRep hs.gradTime).SubBound
      (qlFromGraph V.Q V.q V.qt hv.gradRep hv.gradTime) (qlInverseK D T ν Λ * r) := by
  obtain ⟨hU, hQ, hw, hwt, hq, hqt⟩ := h
  obtain ⟨kU, kQ, kw, kq⟩ := qlInverseK_bounds D T ν Λ
  exact ⟨⟨hw.trans (mul_le_mul_of_nonneg_right kw hr), hwt.trans (mul_le_mul_of_nonneg_right kw hr),
    (qlGraph_norm_comp (S.U - V.U) 2).trans (hU.trans (mul_le_mul_of_nonneg_right kU hr))⟩,
    ⟨hq.trans (mul_le_mul_of_nonneg_right kq hr), hqt.trans (mul_le_mul_of_nonneg_right kq hr),
      (qlGraph_norm_comp (S.Q - V.Q) 2).trans (hQ.trans (mul_le_mul_of_nonneg_right kQ hr))⟩⟩

private theorem qlGraph_sub_le_sum {D : Domain1D} {T : ℝ} [Fact (0 < T)] (J H : QLTimeJet D T) :
    ‖J.graph - H.graph‖ ≤ ‖robinPullLp J.w - robinPullLp H.w‖ +
      ‖robinPullLp J.wt - robinPullLp H.wt‖ + ‖J.wtt - H.wtt‖ :=
  qlGraph_norm_le_sum (J.graph - H.graph)

private theorem qlProduct_center {D : Domain1D} {T E L : ℝ} [Fact (0 < T)]
    (J Q : QLTimeJet D T) (hE : 0 ≤ E) (hL : 0 ≤ L) (hQ : Q.Bounded L)
    (h₀ : ‖J.w‖ ≤ E) (h₁ : ‖J.wt‖ ≤ E*(1+L))
    (h₂ : ‖J.wtt‖ ≤ E*(√D.length*(1+L)^2+L)) :
    ‖(J.mul Q).graph‖ ≤ E*L*(2*√D.length+3*√D.length*(1+L)+(√D.length*(1+L)^2+L)+1) := by
  have hm : 0 ≤ √D.length := Real.sqrt_nonneg _
  have h₁' : 0 ≤ E*(1+L) := by positivity
  have h₂' : 0 ≤ E*(√D.length*(1+L)^2+L) := by positivity
  have a₀ : ‖J.w * Q.w‖ ≤ E*L := (norm_mul_le ..).trans (mul_le_mul h₀ hQ.1 (norm_nonneg _) hE)
  have a₁ : ‖J.wt * Q.w‖ ≤ E*(1+L)*L := (norm_mul_le ..).trans
    (mul_le_mul h₁ hQ.1 (norm_nonneg _) h₁')
  have a₂ : ‖J.w * Q.wt‖ ≤ E*L := (norm_mul_le ..).trans (mul_le_mul h₀ hQ.2.1 (norm_nonneg _) hE)
  have a₃ : ‖J.wt * Q.wt‖ ≤ E*(1+L)*L := (norm_mul_le ..).trans
    (mul_le_mul h₁ hQ.2.1 (norm_nonneg _) h₁')
  have a₄ : ‖qlMul Q.w J.wtt‖ ≤ L*(E*(√D.length*(1+L)^2+L)) := (qlMul_norm ..).trans
    (mul_le_mul hQ.1 h₂ (norm_nonneg _) hL)
  have a₅ : ‖qlMul J.w Q.wtt‖ ≤ E*L := (qlMul_norm ..).trans (mul_le_mul h₀ hQ.2.2 (norm_nonneg _) hE)
  have b₀ := (qlPull_norm _).trans (mul_le_mul_of_nonneg_left a₀ hm)
  have b₁ := (qlPull_norm _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add a₁ a₂)) hm)
  have b₃ := (qlPull_norm _).trans (mul_le_mul_of_nonneg_left a₃ hm)
  have b₂ := (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add a₄ b₃)) ((norm_add_le ..).trans (add_le_add b₃ a₅)))
  refine (qlGraph_norm_le_sum (J.mul Q).graph).trans ?_
  calc
    _ ≤ _ := add_le_add (add_le_add b₀ b₁) b₂
    _ = _ := by ring

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function AddCircle Filter
open scoped NNReal

noncomputable section

structure QLRawCoeff (D : Domain1D) (T M E : ℝ) where
  f : QLCoeff D T
  ft : QLCoeff D T
  fz : QLCoeff D T
  ftt : QLCoeff D T
  ftz : QLCoeff D T
  fzz : QLCoeff D T
  first : qlFirstInBox M f ft fz
  first_t : qlFirstInBox M ft ftt ftz
  first_z : qlFirstInBox M fz ftz fzz
  size : qlSized (qlBox M) f E
  size_t : qlSized (qlBox M) ft E
  size_z : qlSized (qlBox M) fz E
  bound_tt : QLScalarBound (qlBox M) ftt E E
  bound_tz : QLScalarBound (qlBox M) ftz E E
  bound_zz : QLScalarBound (qlBox M) fzz E E

/-- Enlarged coefficient budget after state saturation. -/
def qlE (E : ℝ) : ℝ := E * (1 + 3 * qlSatDerivBound + qlSatDerivBound)

private def QLRawCoeff.atJet {D : Domain1D} {T M E : ℝ} [Fact (0 < T)]
    (a : QLRawCoeff D T M E) (hM : 0 ≤ M) (J : QLTimeJet D T) : QLTimeJet D T :=
  J.saturate hM a.first a.first_t a.first_z

private theorem QLRawCoeff.atJet_bounds {D : Domain1D} {T M E U Z : ℝ} [Fact (0 < T)]
    (a : QLRawCoeff D T M E) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (J H : QLTimeJet D T) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hJ : J.Bounded U) (hH : H.Bounded U) (hD : J.SubBound H Z) :
    let E' := qlE E
    let I := a.atJet hM J
    let K := a.atJet hM H
    ‖I.w‖ ≤ E' ∧ ‖I.wt‖ ≤ E' * (1 + U) ∧
    ‖I.wtt‖ ≤ E' * (√D.length*(1+U)^2+U) ∧
    ‖I.w-K.w‖ ≤ E'*Z ∧ ‖I.wt-K.wt‖ ≤ E'*Z*(2+U) ∧
    ‖I.wtt-K.wtt‖ ≤ E'*Z*(√D.length*(3+4*U+U^2)+(1+U)) := by
  obtain ⟨b₀, bt, bz, btt, btz, bzz⟩ := qlSaturation_bounds hM hE qlSatDerivBound_nonneg qlSatDerivBound_nonneg
    (qlSaturation_deriv2_le hM) (qlSaturation_deriv3_le hM)
    a.first a.first_t a.first_z a.size a.size_t a.size_z a.bound_tt a.bound_tz a.bound_zz
  exact qlChain_continuous_bounds J H (qlClipCoeff_path hM a.first) (qlClipCoeff_path hM a.first_t)
    (qlClipState_path hM a.first_z) (by unfold qlE qlSatDerivBound; positivity) hU hZ b₀ bt bz btt btz bzz hJ hH hD

def qlPSum (m U : ℝ) : ℝ := m + m*(2+U) + (m*(3+4*U+U^2)+(1+U))

def qlDSum (m U : ℝ) : ℝ :=
  (U*m+m) + (U*(m*(2+U))+(1+U)*m+U*m+m) +
    (U*(m*(3+4*U+U^2)+(1+U))+(m*(1+U)^2+U)+2*U*(m*(2+U))+2*(1+U)*m+(U+1))

def qlCenter (m L C₀ E_A E_B : ℝ) : ℝ :=
  C₀+E_A*(m+m*(1+L)+(m*(1+L)^2+L)) +
    E_B*L*(2*m+3*m*(1+L)+(m*(1+L)^2+L)+1)

private theorem qlCoeff_diff_budget {D : Domain1D} {T E U Z : ℝ} [Fact (0 < T)]
    (J H : QLTimeJet D T) (e₀ : ‖J.w-H.w‖ ≤ E*Z) (e₁ : ‖J.wt-H.wt‖ ≤ E*Z*(2+U))
    (e₂ : ‖J.wtt-H.wtt‖ ≤ E*Z*(√D.length*(3+4*U+U^2)+(1+U))) :
    ‖J.graph-H.graph‖ ≤ E*Z*qlPSum (√D.length) U := by
  have m₀ : 0 ≤ √D.length := Real.sqrt_nonneg _
  refine (qlGraph_sub_le_sum J H).trans ?_
  calc
    _ ≤ √D.length*(E*Z) + √D.length*(E*Z*(2+U)) + _ :=
      add_le_add (add_le_add ((qlNorm_sub_bound ..).trans (mul_le_mul_of_nonneg_left e₀ m₀))
        ((qlNorm_sub_bound ..).trans (mul_le_mul_of_nonneg_left e₁ m₀))) e₂
    _ = _ := by unfold qlPSum; ring

private theorem qlDrift_diff_budget {D : Domain1D} {T E U Z : ℝ} [Fact (0 < T)]
    (J H Q W : QLTimeJet D T) (hE : 0 ≤ E) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hH₀ : ‖H.w‖ ≤ E) (hH₁ : ‖H.wt‖ ≤ E*(1+U)) (hJ₂ : ‖J.wtt‖ ≤ E*(√D.length*(1+U)^2+U))
    (e₀ : ‖J.w-H.w‖ ≤ E*Z) (e₁ : ‖J.wt-H.wt‖ ≤ E*Z*(2+U))
    (e₂ : ‖J.wtt-H.wtt‖ ≤ E*Z*(√D.length*(3+4*U+U^2)+(1+U)))
    (hQ : Q.Bounded U) (hW : W.Bounded U) (hD : Q.SubBound W Z) :
    ‖(J.mul Q).graph-(H.mul W).graph‖ ≤ E*Z*qlDSum (√D.length) U := by
  obtain ⟨b₀, b₁, b₂⟩ := qlProduct_bounds J H Q W hE hU hZ hH₀ hH₁ hJ₂ e₀ e₁ e₂ hQ hW hD
  refine (qlGraph_sub_le_sum ..).trans ((add_le_add (add_le_add b₀ b₁) b₂).trans_eq ?_)
  unfold qlDSum
  ring

private theorem qlCoeff_center_budget {D : Domain1D} {T E L : ℝ} [Fact (0 < T)]
    (J : QLTimeJet D T) (h₀ : ‖J.w‖ ≤ E) (h₁ : ‖J.wt‖ ≤ E*(1+L))
    (h₂ : ‖J.wtt‖ ≤ E*(√D.length*(1+L)^2+L)) :
    ‖J.graph‖ ≤ E*(√D.length+√D.length*(1+L)+(√D.length*(1+L)^2+L)) := by
  have m₀ : 0 ≤ √D.length := Real.sqrt_nonneg _
  refine (qlGraph_norm_le_sum _).trans ?_
  calc
    _ ≤ √D.length*E + √D.length*(E*(1+L)) + _ := add_le_add (add_le_add
      ((qlPull_norm J.w).trans (mul_le_mul_of_nonneg_left h₀ m₀))
      ((qlPull_norm J.wt).trans (mul_le_mul_of_nonneg_left h₁ m₀))) h₂
    _ = _ := by ring

private theorem qlZeroInverse {D : Domain1D} {T ν Λ : ℝ} [Fact (0 < T)] {L R : BoundaryOp1D}
    (hL : L.IsStrictRobinOrDirichlet) (hR : R.IsStrictRobinOrDirichlet) (hν : 0 < ν) (hΛ : 0 < Λ) :
    let S := robinS₀ (D := D) (T := T) hL hR hν hΛ 0
    S.U = 0 ∧ S.Q = 0 ∧ S.w = 0 ∧ S.wt = 0 ∧ S.q = 0 ∧ S.qt = 0 := by
  let S := robinS₀ (D := D) (T := T) hL hR hν hΛ 0
  have hz {E : Type} [NormedAddCommGroup E] {u : E} {C : ℝ} (h : ‖u‖ ≤ C * 0) : u = 0 :=
    norm_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using h) (norm_nonneg _))
  have h : RobinInverseBound ν Λ 0 S := by
    simpa only [norm_zero] using (robinS₀_bound (D := D) (T := T) hL hR hν hΛ 0)
  exact ⟨hz h.1, hz h.2.1, hz h.2.2.1, hz h.2.2.2.1, hz h.2.2.2.2.1, hz h.2.2.2.2.2⟩

private theorem QLTimeJet.ext_data {D : Domain1D} {T : ℝ} [Fact (0 < T)] (J H : QLTimeJet D T)
    (h₀ : J.w = H.w) (h₁ : J.wt = H.wt) (h₂ : J.wtt = H.wtt) : J = H := by
  cases J
  cases H
  cases h₀
  cases h₁
  cases h₂
  rfl

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function Filter AddCircle
open scoped NNReal

noncomputable section

def qlTheta (D : Domain1D) (T ν Λ r₀ L R E_A E_B : ℝ) : ℝ :=
  let K := qlInverseK D T ν Λ
  let U := L+K*R
  (Λ-r₀)*Λ⁻¹ + E_A*K*qlPSum (√D.length) U + E_B*K*qlDSum (√D.length) U

/-- Coefficient, lift and scalar smallness data for a periodic Robin problem. -/
structure QuasilinearPeriodicRobinHyp (P : QuasilinearParabolic1DProblem) (T : ℝ) [Fact (0 < T)] where
  M : ℝ
  r₀ : ℝ
  Λ : ℝ
  R : ℝ
  L : ℝ
  Eₐ : ℝ
  Eᵦ : ℝ
  C₀ : ℝ
  B : ℝ≥0
  left_strict : P.bcLeft.IsStrictRobinOrDirichlet
  right_strict : P.bcRight.IsStrictRobinOrDirichlet
  a : QLRawCoeff P.dom T M Eₐ
  b : QLRawCoeff P.dom T M Eᵦ
  reaction_eq : ∀ (x : P.dom.closed) (t z : ℝ), z ∈ qlBox M →
    a.f ((x, (t : AddCircle T)), z) = P.reaction x t z - r₀*z
  drift_eq : ∀ (x : P.dom.closed) (t z : ℝ), z ∈ qlBox M →
    b.f ((x, (t : AddCircle T)), z) = P.drift x t z
  lift : QLTimeJet P.dom T
  liftX : QLTimeJet P.dom T
  defect : QLTimeJet P.dom T
  lift_jet : ParabolicC21PeriodicOn P.dom T (robinPull lift.w)
  liftX_eq : ∀ x ∈ P.dom.closed, ∀ t, robinPull liftX.w x t = lift_jet.ux x t
  defect_eq : ∀ x ∈ P.dom.closed, ∀ t, robinPull defect.w x t =
    P.source x t - (lift_jet.ut x t - P.nu * lift_jet.uxx x t + r₀ * robinPull lift.w x t)
  lift_left : ∀ t, P.bcLeft.evalLeft (robinPull lift.w P.dom.a t) (lift_jet.ux P.dom.a t) t = 0
  lift_right : ∀ t, P.bcRight.evalRight (robinPull lift.w P.dom.b t) (lift_jet.ux P.dom.b t) t = 0
  lift_bound : lift.Bounded L
  liftX_bound : liftX.Bounded L
  defect_bound : ‖defect.graph‖ ≤ C₀
  slope : ∀ x ∈ P.dom.interior, ∀ t z, z ∈ Icc (-(M+1/2)) (M+1/2) →
    ∃ d ∈ Icc r₀ Λ, HasDerivAt (P.reaction x t) d z
  drift_lip : ∀ x ∈ P.dom.interior, ∀ t, LipschitzOnWith B (P.drift x t) (Icc (-(M+1/2)) (M+1/2))
  gap : (B : ℝ) * (L+qlInverseK P.dom T P.nu Λ*R) < r₀
  theta_lt : qlTheta P.dom T P.nu Λ r₀ L R (qlE Eₐ) (qlE Eᵦ) < 1
  center_le : qlCenter (√P.dom.length) L C₀ (qlE Eₐ) (qlE Eᵦ) ≤
    (1-qlTheta P.dom T P.nu Λ r₀ L R (qlE Eₐ) (qlE Eᵦ))*R

variable {P : QuasilinearParabolic1DProblem} {T : ℝ} [Fact (0 < T)]

theorem QuasilinearPeriodicRobinHyp.shift_ge (H : QuasilinearPeriodicRobinHyp P T)
    (hM : 0 ≤ H.M) : H.r₀ ≤ H.Λ := by
  have hx : (P.dom.a + P.dom.b) / 2 ∈ P.dom.interior := by
    change P.dom.a < (P.dom.a + P.dom.b) / 2 ∧ (P.dom.a + P.dom.b) / 2 < P.dom.b
    constructor <;> linarith [P.dom.hab]
  have hz : (0 : ℝ) ∈ Icc (-(H.M + 1/2)) (H.M + 1/2) := by
    constructor <;> linarith
  obtain ⟨_, hd, _⟩ := H.slope _ hx 0 0 hz
  exact hd.1.trans hd.2

private abbrev QLH := QuasilinearPeriodicRobinHyp P T

private theorem QLRawCoeff.param_nonneg {D : Domain1D} {T M E : ℝ} (a : QLRawCoeff D T M E)
    (hM : 0 ≤ M) : 0 ≤ E :=
  (abs_nonneg _).trans (a.size (⟨D.a, ⟨le_rfl, D.hab.le⟩⟩, 0) 0 (by
    constructor <;> linarith))

private theorem QuasilinearPeriodicRobinHyp.lift_nonneg (H : QLH (P := P) (T := T)) : 0 ≤ H.L :=
  (norm_nonneg _).trans H.lift_bound.1

private theorem QuasilinearPeriodicRobinHyp.reaction_nonneg (H : QLH (P := P) (T := T))
    (hM : 0 ≤ H.M) : 0 ≤ H.Eₐ := H.a.param_nonneg hM

private theorem QuasilinearPeriodicRobinHyp.drift_nonneg (H : QLH (P := P) (T := T))
    (hM : 0 ≤ H.M) : 0 ≤ H.Eᵦ := H.b.param_nonneg hM

private theorem QuasilinearPeriodicRobinHyp.radius_nonneg (H : QLH (P := P) (T := T))
    (hM : 0 ≤ H.M) : 0 ≤ H.R := by
  have hL := H.lift_nonneg
  have hA := H.reaction_nonneg hM
  have hB := H.drift_nonneg hM
  have h₀ : 0 ≤ H.C₀ := (norm_nonneg _).trans H.defect_bound
  have hc : 0 ≤ qlCenter (√P.dom.length) H.L H.C₀ (qlE H.Eₐ) (qlE H.Eᵦ) := by
    unfold qlCenter qlE qlSatDerivBound
    positivity
  exact nonneg_of_mul_nonneg_right (hc.trans H.center_le) (sub_pos.mpr H.theta_lt)

private theorem qlK_nonneg (H : QLH (P := P) (T := T)) : 0 ≤ qlInverseK P.dom T P.nu H.Λ :=
  (Real.sqrt_nonneg _).trans (qlInverseK_bounds P.dom T P.nu H.Λ).2.1

theorem QuasilinearPeriodicRobinHyp.damping_pos (H : QuasilinearPeriodicRobinHyp P T)
    (hM : 0 ≤ H.M) : 0 < H.r₀ :=
  (mul_nonneg H.B.coe_nonneg
    (add_nonneg H.lift_nonneg (mul_nonneg (qlK_nonneg H) (H.radius_nonneg hM)))).trans_lt H.gap

theorem QuasilinearPeriodicRobinHyp.shift_pos (H : QuasilinearPeriodicRobinHyp P T)
    (hM : 0 ≤ H.M) : 0 < H.Λ :=
  (H.damping_pos hM).trans_le (H.shift_ge hM)

private def qlS (H : QLH (P := P) (T := T)) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T) : RobinInverseData P.dom T :=
  robinS₀ H.left_strict H.right_strict P.hnu (H.shift_pos hM) h

private theorem qlS_reg (H : QLH (P := P) (T := T)) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T) :
    RobinInverseRegular P.bcLeft P.bcRight (qlS H hM h) :=
  robinS₀_regular H.left_strict H.right_strict P.hnu (H.shift_pos hM) h

private def qlValue (H : QLH (P := P) (T := T)) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T) : QLTimeJet P.dom T :=
  qlLiftValue (qlS_reg H hM h) H.lift

private def qlGrad (H : QLH (P := P) (T := T)) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T) : QLTimeJet P.dom T :=
  qlLiftGradient (qlS_reg H hM h) H.liftX

private def qlPhi (H : QLH (P := P) (T := T)) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T) : WeakH2TimeCylinder P.dom T :=
  H.defect.graph + ((H.Λ-H.r₀ : ℝ) : ℂ) • (qlS H hM h).U -
    (H.a.atJet hM (qlValue H hM h)).graph -
    ((H.b.atJet hM (qlValue H hM h)).mul (qlGrad H hM h)).graph

private abbrev qlθ (H : QLH (P := P) (T := T)) : ℝ :=
  qlTheta P.dom T P.nu H.Λ H.r₀ H.L H.R (qlE H.Eₐ) (qlE H.Eᵦ)

private theorem qlSolutionBounds (H : QLH (P := P) (T := T)) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T)
    (hb : ‖h‖ ≤ H.R) :
    (qlValue H hM h).Bounded (H.L+qlInverseK P.dom T P.nu H.Λ*H.R) ∧
      (qlGrad H hM h).Bounded (H.L+qlInverseK P.dom T P.nu H.Λ*H.R) := by
  have hS := robinS₀_bound H.left_strict H.right_strict P.hnu (H.shift_pos hM) h
  have hC (a : ℝ) : 0 ≤ robinEmbedConst T (√a) := robinEmbedConst_nonneg T (Real.sqrt_nonneg a)
  have hS' : RobinInverseBound P.nu H.Λ H.R (qlS H hM h) := by
    obtain ⟨a,b,c,d,e,f⟩ := hS
    exact ⟨a.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (H.shift_pos hM).le)),
      b.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)),
      c.trans (mul_le_mul_of_nonneg_left hb (hC _)), d.trans (mul_le_mul_of_nonneg_left hb (hC _)),
      e.trans (mul_le_mul_of_nonneg_left hb (hC _)), f.trans (mul_le_mul_of_nonneg_left hb (hC _))⟩
  obtain ⟨a,b⟩ := qlInverse_bound (qlS_reg H hM h) (H.radius_nonneg hM) hS'
  exact ⟨qlBound_add _ _ H.lift_bound a, qlBound_add _ _ H.liftX_bound b⟩

private theorem qlPhi_contract (H : QLH (P := P) (T := T)) (hM : 0 ≤ H.M) (h g : WeakH2TimeCylinder P.dom T)
    (hh : ‖h‖ ≤ H.R) (hg : ‖g‖ ≤ H.R) : ‖qlPhi H hM h - qlPhi H hM g‖ ≤ qlθ H * ‖h-g‖ := by
  let K := qlInverseK P.dom T P.nu H.Λ
  let U := H.L+K*H.R
  let Z := K*‖h-g‖
  have hU : 0 ≤ U := add_nonneg H.lift_nonneg (mul_nonneg (qlK_nonneg H) (H.radius_nonneg hM))
  have hZ : 0 ≤ Z := mul_nonneg (qlK_nonneg H) (norm_nonneg _)
  have ⟨u, q⟩ := qlSolutionBounds H hM h hh
  have ⟨v, w⟩ := qlSolutionBounds H hM g hg
  obtain ⟨a,b⟩ := qlInverse_sub_bound (qlS_reg H hM h) (qlS_reg H hM g) (norm_nonneg _)
    (robinS₀_sub_bound H.left_strict H.right_strict P.hnu (H.shift_pos hM) h g)
  have dU : (qlValue H hM h).SubBound (qlValue H hM g) Z := qlSubBound_add_left _ _ _ a
  have dQ : (qlGrad H hM h).SubBound (qlGrad H hM g) Z := qlSubBound_add_left _ _ _ b
  have A := H.a.atJet_bounds hM (H.reaction_nonneg hM) _ _ hU hZ u v dU
  have B := H.b.atJet_bounds hM (H.drift_nonneg hM) _ _ hU hZ u v dU
  have C := H.b.atJet_bounds hM (H.drift_nonneg hM) _ _ hU hZ v u
    (show (qlValue H hM g).SubBound (qlValue H hM h) Z by
      simpa only [QLTimeJet.SubBound, norm_sub_rev] using dU)
  have EB : 0 ≤ qlE H.Eᵦ := by
    have hd := (H.drift_nonneg hM)
    unfold qlE qlSatDerivBound
    positivity
  have hA := qlCoeff_diff_budget _ _ A.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2
  have hB := qlDrift_diff_budget _ _ _ _ EB hU hZ C.1 C.2.1 B.2.2.1
    B.2.2.2.1 B.2.2.2.2.1 B.2.2.2.2.2 q w dQ
  have h_aff : ‖((H.Λ-H.r₀ : ℝ) : ℂ) • ((qlS H hM h).U - (qlS H hM g).U)‖ ≤
      (H.Λ-H.r₀)*(H.Λ⁻¹*‖h-g‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (H.shift_ge hM))]
    exact mul_le_mul_of_nonneg_left (robinS₀_sub_bound H.left_strict H.right_strict P.hnu
      (H.shift_pos hM) h g).1 (sub_nonneg.mpr (H.shift_ge hM))
  let A (t : WeakH2TimeCylinder P.dom T) := (H.a.atJet hM (qlValue H hM t)).graph
  let B (t : WeakH2TimeCylinder P.dom T) := ((H.b.atJet hM (qlValue H hM t)).mul (qlGrad H hM t)).graph
  have he : qlPhi H hM h - qlPhi H hM g =
      ((H.Λ-H.r₀ : ℝ) : ℂ) • ((qlS H hM h).U-(qlS H hM g).U) - (A h-A g) - (B h-B g) := by
    rw [smul_sub]
    change H.defect.graph + _ - A h - B h - (H.defect.graph + _ - A g - B g) = _
    abel
  rw [he]
  calc
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add h_aff hA)) hB)
    _ = _ := by dsimp only [qlθ, qlTheta, Z, K, U]; ring

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function Filter AddCircle
open scoped NNReal

noncomputable section

variable {P : QuasilinearParabolic1DProblem} {T : ℝ} [Fact (0 < T)]

private theorem qlPhi_center (H : QuasilinearPeriodicRobinHyp P T) (hM : 0 ≤ H.M) :
    ‖qlPhi H hM 0‖ ≤ qlCenter (√P.dom.length) H.L H.C₀ (qlE H.Eₐ) (qlE H.Eᵦ) := by
  have hz := qlZeroInverse (D := P.dom) (T := T) H.left_strict H.right_strict P.hnu (H.shift_pos hM)
  obtain ⟨hU,hQ,hw,hwt,hq,hqt⟩ := hz
  change (qlS H hM 0).U = 0 at hU
  change (qlS H hM 0).Q = 0 at hQ
  change (qlS H hM 0).w = 0 at hw
  change (qlS H hM 0).wt = 0 at hwt
  change (qlS H hM 0).q = 0 at hq
  change (qlS H hM 0).qt = 0 at hqt
  have a : qlValue H hM 0 = H.lift := QLTimeJet.ext_data _ _
    (by change H.lift.w + (qlS H hM 0).w = _; rw [hw, add_zero])
    (by change H.lift.wt + (qlS H hM 0).wt = _; rw [hwt, add_zero])
    (by change H.lift.wtt + (qlS H hM 0).U.val 2 = _; rw [hU]; exact add_zero _)
  have b : qlGrad H hM 0 = H.liftX := QLTimeJet.ext_data _ _
    (by change H.liftX.w + (qlS H hM 0).q = _; rw [hq, add_zero])
    (by change H.liftX.wt + (qlS H hM 0).qt = _; rw [hqt, add_zero])
    (by change H.liftX.wtt + (qlS H hM 0).Q.val 2 = _; rw [hQ]; exact add_zero _)
  have d : H.lift.SubBound H.lift 0 := by simp [QLTimeJet.SubBound]
  have A := H.a.atJet_bounds hM (H.reaction_nonneg hM) _ _ H.lift_nonneg le_rfl H.lift_bound H.lift_bound d
  have B := H.b.atJet_bounds hM (H.drift_nonneg hM) _ _ H.lift_nonneg le_rfl H.lift_bound H.lift_bound d
  have EB : 0 ≤ qlE H.Eᵦ := by
    have hd := (H.drift_nonneg hM)
    unfold qlE qlSatDerivBound
    positivity
  unfold qlPhi
  rw [a,b, show (qlS H hM 0).U = 0 from hU, smul_zero, add_zero]
  exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add H.defect_bound
    (qlCoeff_center_budget _ A.1 A.2.1 A.2.2.1)))
    (qlProduct_center _ _ EB H.lift_nonneg H.liftX_bound B.1 B.2.1 B.2.2.1))

private theorem qlθ_nonneg (H : QuasilinearPeriodicRobinHyp P T) (hM : 0 ≤ H.M) : 0 ≤ qlθ H := by
  have hK := qlK_nonneg H
  have hΛ := (H.shift_pos hM).le
  have hδ := sub_nonneg.mpr (H.shift_ge hM)
  have hL := H.lift_nonneg
  have hR := (H.radius_nonneg hM)
  have hA := (H.reaction_nonneg hM)
  have hB := (H.drift_nonneg hM)
  unfold qlθ qlTheta qlPSum qlDSum qlE qlSatDerivBound
  positivity

private theorem qlPhi_in_ball (H : QuasilinearPeriodicRobinHyp P T) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T)
    (hh : ‖h‖ ≤ H.R) : ‖qlPhi H hM h‖ ≤ H.R := by
  have Hc := qlPhi_contract H hM h 0 hh (by simpa only [norm_zero] using (H.radius_nonneg hM))
  rw [sub_zero] at Hc
  have hN := norm_sub_le (qlPhi H hM h) (qlPhi H hM 0)
  calc
    ‖qlPhi H hM h‖ = ‖qlPhi H hM h - qlPhi H hM 0 + qlPhi H hM 0‖ := by rw [sub_add_cancel]
    _ ≤ qlθ H * ‖h‖ + qlCenter (√P.dom.length) H.L H.C₀
        (qlE H.Eₐ) (qlE H.Eᵦ) :=
      (norm_add_le ..).trans (add_le_add Hc (qlPhi_center H hM))
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hh (qlθ_nonneg H hM)) H.center_le).trans_eq (by ring)

private theorem qlPhi_fixed (H : QuasilinearPeriodicRobinHyp P T) (hM : 0 ≤ H.M) :
    ∃ h : WeakH2TimeCylinder P.dom T, ‖h‖ ≤ H.R ∧ qlPhi H hM h = h := by
  let S : Set (WeakH2TimeCylinder P.dom T) := {h | ‖h‖ ≤ H.R}
  have hS : IsClosed S := isClosed_le continuous_norm continuous_const
  let _ : CompleteSpace S := hS.completeSpace_coe
  let _ : Nonempty S := ⟨⟨0, by
    change ‖(0 : WeakH2TimeCylinder P.dom T)‖ ≤ H.R
    simpa only [norm_zero] using (H.radius_nonneg hM)⟩⟩
  let Φ (h : S) : S := ⟨qlPhi H hM h, qlPhi_in_ball H hM h h.property⟩
  let θ : ℝ≥0 := ⟨qlθ H, qlθ_nonneg H hM⟩
  have hΦ : ContractingWith θ Φ := ⟨by exact_mod_cast H.theta_lt,
    LipschitzWith.of_dist_le_mul fun x y => by
      change dist (qlPhi H hM x.val) (qlPhi H hM y.val) ≤ (θ : ℝ)*dist x.val y.val
      rw [dist_eq_norm, dist_eq_norm]
      exact qlPhi_contract H hM x.val y.val x.property y.property⟩
  let h := hΦ.fixedPoint Φ
  exact ⟨h.val, h.property, congrArg Subtype.val (hΦ.fixedPoint_isFixedPt (f := Φ))⟩

private def qlPhiRep (H : QuasilinearPeriodicRobinHyp P T) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T) :
    QLCMap P.dom T := H.defect.w + (H.Λ-H.r₀) • (qlS H hM h).w -
      (H.a.atJet hM (qlValue H hM h)).w -
      (H.b.atJet hM (qlValue H hM h)).w * (qlGrad H hM h).w

private theorem qlPhi_rep (H : QuasilinearPeriodicRobinHyp P T) (hM : 0 ≤ H.M) (h : WeakH2TimeCylinder P.dom T) :
    (qlPhi H hM h).val 0 = robinPullLp (qlPhiRep H hM h) := by
  unfold qlPhiRep
  rw [qlPull_sub, qlPull_sub, qlPull_add, qlPull_smul]
  have e := ((robinGraphRep_iff _ _ _).mp (qlS_reg H hM h).valRep).1
  rw [← e]
  rfl

end
end M8aRobinQL

namespace M8aRobinQL

open M7a1D Set Function Filter AddCircle
open scoped NNReal

noncomputable section

private def qlAddJet {D T f g} (U : ParabolicC21PeriodicOn D T f) (V : ParabolicC21PeriodicOn D T g) :
    ParabolicC21PeriodicOn D T (fun x t => f x t + g x t) where
  periodic x hx t := congrArg₂ (· + ·) (U.periodic x hx t) (V.periodic x hx t)
  continuous := U.continuous.add V.continuous
  ux x t := U.ux x t + V.ux x t
  uxx x t := U.uxx x t + V.uxx x t
  ut x t := U.ut x t + V.ut x t
  continuous_ux := U.continuous_ux.add V.continuous_ux
  continuous_uxx := U.continuous_uxx.add V.continuous_uxx
  continuous_ut := U.continuous_ut.add V.continuous_ut
  space1 x hx t := (U.space1 x hx t).add (V.space1 x hx t)
  space2 x hx t := (U.space2 x hx t).add (V.space2 x hx t)
  time x hx t := (U.time x hx t).add (V.time x hx t)

/-- Existence of a classical periodic solution of the original quasilinear problem in the
barrier band, and pointwise uniqueness on the closed cylinder among weak periodic solutions
in that band. -/
theorem quasilinear_periodic_robin_exists_unique
    {P : QuasilinearParabolic1DProblem} {T : ℝ} [Fact (0 < T)] {lo hi : ℝ → ℝ → ℝ}
    (H : QuasilinearPeriodicRobinHyp P T) (L : WeakParabolicPeriodicOn P.dom T lo)
    (R : WeakParabolicPeriodicOn P.dom T hi) (hb : QLPeriodicBarriers P T H.M L R) :
    ∃ u, IsQLClassicalPeriodicSolution P T u ∧
      (∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ u x t ∧ u x t ≤ hi x t) ∧
      ∀ v, IsQLWeakPeriodicSolution P T v →
        (∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ v x t ∧ v x t ≤ hi x t) →
        ∀ x ∈ P.dom.closed, ∀ t, v x t = u x t := by
  have hM : 0 ≤ H.M := hb.box_nonneg
  obtain ⟨h, hh, fix⟩ := qlPhi_fixed H hM
  let F := qlPhiRep H hM h
  let hc := F.continuous.comp (robinPullCircle_continuous P.dom T)
  have he : h.val 0 = cylFunction P.dom T (Complex.continuous_ofReal.comp hc) := by
    rw [← fix]
    exact qlPhi_rep H hM h
  obtain ⟨V, Q, J, _, eqn, left, right, repr⟩ := robinS₀_continuous_agreement
    H.left_strict H.right_strict P.hnu (H.shift_pos hM) hc he
  let S := qlS H hM h
  let u := fun x t => robinPull H.lift.w x t + sumMode T V x t
  let I : ParabolicC21PeriodicOn P.dom T u := qlAddJet H.lift_jet J
  have hw (x : P.dom.closed) (t : ℝ) : S.w (x, t) = sumMode T V x t := (repr x t).1
  have hq (x : P.dom.closed) (t : ℝ) : S.q (x, t) = J.ux x t := (repr x t).2.1
  have urep (x : P.dom.closed) (t : ℝ) : (qlValue H hM h).w (x, t) = u x t := by
    change H.lift.w (x, t) + S.w (x, t) = robinPull H.lift.w x t + sumMode T V x t
    rw [hw, robinPull_eq H.lift.w x.property]
  have qrep (x : P.dom.closed) (t : ℝ) : (qlGrad H hM h).w (x, t) = I.ux x t := by
    change H.liftX.w (x, t) + S.q (x, t) = H.lift_jet.ux x t + J.ux x t
    rw [← robinPull_eq H.liftX.w x.property, H.liftX_eq x x.property, hq]
  have hD (x : P.dom.closed) (t : ℝ) : H.defect.w (x, t) =
      P.source x t - (H.lift_jet.ut x t - P.nu * H.lift_jet.uxx x t + H.r₀ * robinPull H.lift.w x t) := by
    rw [← robinPull_eq H.defect.w x.property]
    exact H.defect_eq x x.property t
  have sat (x : P.dom.closed) (t : ℝ) :
      J.ut x t - P.nu * J.uxx x t + H.Λ * sumMode T V x t =
      H.defect.w (x, t) + (H.Λ-H.r₀)*sumMode T V x t -
      (P.reaction x t (qlSaturation H.M (u x t)) - H.r₀*qlSaturation H.M (u x t)) -
      P.drift x t (qlSaturation H.M (u x t)) * I.ux x t := by
    calc
      _ = robinPull F x t := eqn x x.property t
      _ = F (x, t) := robinPull_eq F x.property t
      _ = _ := by
        change H.defect.w (x, t) + (H.Λ-H.r₀)*S.w (x, t) -
          H.a.f ((x, (t : AddCircle T)), qlSaturation H.M ((qlValue H hM h).w (x,t))) -
          H.b.f ((x, (t : AddCircle T)), qlSaturation H.M ((qlValue H hM h).w (x,t))) *
            (qlGrad H hM h).w (x,t) = _
        rw [hw, urep, qrep, H.reaction_eq x t _ (qlSigma_mem hM _),
          H.drift_eq x t _ (qlSigma_mem hM _)]
  have hP (x : ℝ) (hx : x ∈ P.dom.interior) (t : ℝ) :
      (quasilinearSaturated P H.r₀ H.M).stdResidual x t (u x t) (I.ut x t) (I.ux x t) (I.uxx x t) = 0 := by
    let y : P.dom.closed := ⟨x, Ioo_subset_Icc_self hx⟩
    have e := sat y t
    rw [hD] at e
    dsimp [y] at e
    dsimp [QuasilinearParabolic1DProblem.stdResidual, quasilinearSaturated, qlTruncatedReaction, I, qlAddJet, u] at e ⊢
    linarith only [e]
  have hL (t : ℝ) : P.bcLeft.evalLeft (u P.dom.a t) (I.ux P.dom.a t) t = 0 := by
    have e := H.lift_left t
    dsimp [BoundaryOp1D.evalLeft, u, I, qlAddJet] at e ⊢
    linarith only [e, left t]
  have hR (t : ℝ) : P.bcRight.evalRight (u P.dom.b t) (I.ux P.dom.b t) t = 0 := by
    have e := H.lift_right t
    dsimp [BoundaryOp1D.evalRight, u, I, qlAddJet] at e ⊢
    linarith only [e, right t]
  have hG := (qlSolutionBounds H hM h hh).2.1
  have heff := quasilinearSaturated_effective hM H.slope H.drift_lip
    (q := I.ux) (fun x hx t => by
      let y : P.dom.closed := ⟨x, Ioo_subset_Icc_self hx⟩
      change |I.ux y t| ≤ _
      rw [← qrep y t, ← Real.norm_eq_abs]
      exact (ContinuousMap.norm_coe_le_norm (qlGrad H hM h).w (y, t)).trans hG) H.gap
  exact ⟨u, quasilinear_periodic_recover_saturated Fact.out L R hb H.left_strict H.right_strict I hP hL hR heff⟩

end
end M8aRobinQL

-- Axioms of all public declarations (including generated declarations).

