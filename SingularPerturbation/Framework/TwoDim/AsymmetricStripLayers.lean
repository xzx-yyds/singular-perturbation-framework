/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.TwoDim.AdvectiveStripSeries

/-! # Asymmetric advective layers on the periodic strip -/

set_option autoImplicit false

namespace M6a2D.AdvectiveStrip

open M6a2D M6a2D.StripSeries Set Function Real Filter MeasureTheory
open M6a2D.StripPoly (PolyDecay)
open scoped Topology ContDiff Interval

noncomputable section

/-- Left decay rate for `-ε²*Δ+ε*a*∂x+c`. -/
def lambdaL (a c : ℝ) : ℝ := (-a + Real.sqrt (a ^ 2 + 4 * c)) / 2
/-- Right decay rate; it differs from the left rate by exactly `a`. -/
def lambdaR (a c : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 + 4 * c)) / 2

theorem lambdaL_pos {a c : ℝ} (hc : 0 < c) : 0 < lambdaL a c := by
  have H := modalRateL_pos (ν := 1) (a := a) (γ := c) zero_lt_one hc
  simpa only [modalRateL, lambdaL, mul_one] using H

theorem lambdaR_pos {a c : ℝ} (hc : 0 < c) : 0 < lambdaR a c := by
  have H := modalRateR_pos (ν := 1) (a := a) (γ := c) zero_lt_one hc
  simpa only [modalRateR, lambdaR, mul_one] using H

theorem lambdaL_char {a c : ℝ} (hc : 0 < c) :
    lambdaL a c ^ 2 + a * lambdaL a c - c = 0 := by
  have H := modalRateL_char (ν := 1) (a := a) (γ := c) zero_lt_one hc
  simpa only [modalRateL, lambdaL, mul_one, one_mul] using H

theorem lambdaR_char {a c : ℝ} (hc : 0 < c) :
    lambdaR a c ^ 2 - a * lambdaR a c - c = 0 := by
  have H := modalRateR_char (ν := 1) (a := a) (γ := c) zero_lt_one hc
  simpa only [modalRateR, lambdaR, mul_one, one_mul] using H

theorem lambdaR_sub_lambdaL (a c : ℝ) : lambdaR a c - lambdaL a c = a := by
  unfold lambdaR lambdaL
  ring

theorem lambda_asymmetric_of_pos {a c : ℝ} (ha : 0 < a) :
    lambdaL a c < lambdaR a c ∧ lambdaR a c - lambdaL a c = a := by
  exact ⟨by linarith [lambdaR_sub_lambdaL a c], lambdaR_sub_lambdaL a c⟩

theorem lambda_asymmetric_of_neg {a c : ℝ} (ha : a < 0) : lambdaR a c < lambdaL a c := by
  linarith [lambdaR_sub_lambdaL a c]

/-- Left and right nonpositive-exponential layer factors. -/
def layerEL (a c ε x : ℝ) : ℝ := Real.exp (-(lambdaL a c * x / ε))
def layerER (a c ε x : ℝ) : ℝ := Real.exp (-(lambdaR a c * (1 - x) / ε))

theorem layerEL_deriv (a c ε x : ℝ) :
    HasDerivAt (layerEL a c ε) (layerEL a c ε x * (-(lambdaL a c / ε))) x := by
  exact ((((hasDerivAt_id' x).const_mul (lambdaL a c)).div_const ε).neg.exp).congr_deriv
    (by simp [layerEL])

theorem layerER_deriv (a c ε x : ℝ) :
    HasDerivAt (fun z => layerER a c ε z) (layerER a c ε x * (lambdaR a c / ε)) x := by
  exact (((((hasDerivAt_id' x).const_sub 1).const_mul (lambdaR a c)).div_const ε).neg.exp).congr_deriv
    (by simp [layerER, neg_div])

theorem layerEL_bound_of {a c ε x : ℝ} (he : 0 < ε) (hc : 0 < c) (hx : 0 ≤ x) :
    |layerEL a c ε x| ≤ 1 := by
  rw [layerEL, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (lambdaL_pos hc).le hx) he.le)

theorem layerER_bound {a c ε x : ℝ} (he : 0 < ε) (hc : 0 < c) (hx : x ≤ 1) :
    |layerER a c ε x| ≤ 1 := by
  rw [layerER, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (lambdaR_pos hc).le (sub_nonneg.mpr hx)) he.le)

theorem layerEL_tail {a c ε : ℝ} (he : 0 < ε) (hc : 0 < c) :
    |layerEL a c ε 1| ≤ 2 * ε ^ 2 / lambdaL a c ^ 2 := by
  have hrate := lambdaL_pos (a := a) hc
  have ht := Real.pow_div_factorial_le_exp (lambdaL a c / ε) (by positivity) 2
  rw [layerEL, mul_one, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (pow_pos hrate 2), one_mul]
  field_simp at ht
  nlinarith

theorem layerER_tail {a c ε : ℝ} (he : 0 < ε) (hc : 0 < c) :
    |layerER a c ε 0| ≤ 2 * ε ^ 2 / lambdaR a c ^ 2 := by
  have hrate := lambdaR_pos (a := a) hc
  have ht := Real.pow_div_factorial_le_exp (lambdaR a c / ε) (by positivity) 2
  rw [layerER, sub_zero, mul_one, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (pow_pos hrate 2), one_mul]
  field_simp at ht
  nlinarith

/-- Smooth second-order data for the balanced two-sided composite. -/
structure AdvectiveCompositeData where
  f : ℝ → ℝ → ℝ
  fx : ℝ → ℝ → ℝ
  fxx : ℝ → ℝ → ℝ
  fy : ℝ → ℝ → ℝ
  fyy : ℝ → ℝ → ℝ
  gL : ℝ → ℝ
  gLy : ℝ → ℝ
  gLyy : ℝ → ℝ
  gR : ℝ → ℝ
  gRy : ℝ → ℝ
  gRyy : ℝ → ℝ
  normal : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y,
    HasDerivAt (fun z => f z y) (fx x y) x ∧ HasDerivAt (fun z => fx z y) (fxx x y) x
  tangent : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y,
    HasDerivAt (f x) (fy x y) y ∧ HasDerivAt (fy x) (fyy x y) y
  left : ∀ y, HasDerivAt gL (gLy y) y ∧ HasDerivAt gLy (gLyy y) y
  right : ∀ y, HasDerivAt gR (gRy y) y ∧ HasDerivAt gRy (gRyy y) y
  continuous : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) unitStrip.closed
  periodicF : ∀ x, Periodic (f x) (2 * π)
  periodicL : Periodic gL (2 * π)
  periodicR : Periodic gR (2 * π)
  M : ℝ
  hM : 0 ≤ M
  fB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |f x y| ≤ M
  fxB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |fx x y| ≤ M
  fxxB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |fxx x y| ≤ M
  fyyB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |fyy x y| ≤ M
  gLB : ∀ y, |gL y| ≤ M
  gRB : ∀ y, |gR y| ≤ M
  gLyyB : ∀ y, |gLyy y| ≤ M
  gRyyB : ∀ y, |gRyy y| ≤ M

/-- Left and right amplitudes and their second tangential derivatives. -/
def layerA (D : AdvectiveCompositeData) (c y : ℝ) := D.gL y - D.f 0 y / c
def layerB (D : AdvectiveCompositeData) (c y : ℝ) := D.gR y - D.f 1 y / c
def layerA2 (D : AdvectiveCompositeData) (c y : ℝ) := D.gLyy y - D.fyy 0 y / c
def layerB2 (D : AdvectiveCompositeData) (c y : ℝ) := D.gRyy y - D.fyy 1 y / c

/-- Zero-order outer solution with the exact asymmetric exponential rates. -/
def balancedComposite (D : AdvectiveCompositeData) (a c ε x y : ℝ) : ℝ :=
  D.f x y / c + layerA D c y * layerEL a c ε x + layerB D c y * layerER a c ε x

def balancedX (D : AdvectiveCompositeData) (a c ε x y : ℝ) : ℝ :=
  D.fx x y / c + layerA D c y * (layerEL a c ε x * (-(lambdaL a c / ε))) +
    layerB D c y * (layerER a c ε x * (lambdaR a c / ε))

def balancedXX (D : AdvectiveCompositeData) (a c ε x y : ℝ) : ℝ :=
  D.fxx x y / c + (lambdaL a c / ε) ^ 2 * (layerA D c y * layerEL a c ε x) +
    (lambdaR a c / ε) ^ 2 * (layerB D c y * layerER a c ε x)

def balancedY (D : AdvectiveCompositeData) (a c ε x y : ℝ) : ℝ :=
  D.fy x y / c + (D.gLy y - D.fy 0 y / c) * layerEL a c ε x +
    (D.gRy y - D.fy 1 y / c) * layerER a c ε x

def balancedYY (D : AdvectiveCompositeData) (a c ε x y : ℝ) : ℝ :=
  D.fyy x y / c + layerA2 D c y * layerEL a c ε x + layerB2 D c y * layerER a c ε x

theorem layerA_jet (D : AdvectiveCompositeData) (c y : ℝ) :
    HasDerivAt (layerA D c) (D.gLy y - D.fy 0 y / c) y ∧
      HasDerivAt (fun z => D.gLy z - D.fy 0 z / c) (layerA2 D c y) y := by
  exact ⟨(D.left y).1.sub ((D.tangent 0 ⟨le_rfl, zero_le_one⟩ y).1.div_const c),
    (D.left y).2.sub ((D.tangent 0 ⟨le_rfl, zero_le_one⟩ y).2.div_const c)⟩

theorem layerB_jet (D : AdvectiveCompositeData) (c y : ℝ) :
    HasDerivAt (layerB D c) (D.gRy y - D.fy 1 y / c) y ∧
      HasDerivAt (fun z => D.gRy z - D.fy 1 z / c) (layerB2 D c y) y := by
  exact ⟨(D.right y).1.sub ((D.tangent 1 ⟨zero_le_one, le_rfl⟩ y).1.div_const c),
    (D.right y).2.sub ((D.tangent 1 ⟨zero_le_one, le_rfl⟩ y).2.div_const c)⟩

theorem balanced_normal (D : AdvectiveCompositeData) (a c ε : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => balancedComposite D a c ε z y) (balancedX D a c ε x y) x ∧
      HasDerivAt (fun z => balancedX D a c ε z y) (balancedXX D a c ε x y) x := by
  obtain ⟨hf, hf'⟩ := D.normal x hx y
  have hl := layerEL_deriv a c ε x
  have hr := layerER_deriv a c ε x
  refine ⟨((hf.div_const c).add (hl.const_mul (layerA D c y))).add (hr.const_mul (layerB D c y)), ?_⟩
  exact (((hf'.div_const c).add ((hl.mul_const (-(lambdaL a c / ε))).const_mul (layerA D c y))).add
    ((hr.mul_const (lambdaR a c / ε)).const_mul (layerB D c y))).congr_deriv (by
      unfold balancedXX
      ring)

theorem balanced_tangent (D : AdvectiveCompositeData) (a c ε : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (balancedComposite D a c ε x) (balancedY D a c ε x y) y ∧
      HasDerivAt (balancedY D a c ε x) (balancedYY D a c ε x y) y := by
  obtain ⟨hf, hf'⟩ := D.tangent x hx y
  obtain ⟨hl, hl'⟩ := layerA_jet D c y
  obtain ⟨hr, hr'⟩ := layerB_jet D c y
  exact ⟨((hf.div_const c).add (hl.mul_const (layerEL a c ε x))).add
      (hr.mul_const (layerER a c ε x)),
    ((hf'.div_const c).add (hl'.mul_const (layerEL a c ε x))).add
      (hr'.mul_const (layerER a c ε x))⟩

theorem balanced_continuous (D : AdvectiveCompositeData) (a c ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => balancedComposite D a c ε p.1 p.2) unitStrip.closed := by
  have hgL : Continuous D.gL := continuous_iff_continuousAt.mpr fun y => (D.left y).1.continuousAt
  have hgR : Continuous D.gR := continuous_iff_continuousAt.mpr fun y => (D.right y).1.continuousAt
  have hf0 : Continuous (fun y => D.f 0 y) := D.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩)
  have hf1 : Continuous (fun y => D.f 1 y) := D.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩)
  have hE : Continuous (fun p : ℝ × ℝ => layerEL a c ε p.1) := by unfold layerEL; fun_prop
  have hEr : Continuous (fun p : ℝ × ℝ => layerER a c ε p.1) := by unfold layerER; fun_prop
  apply ContinuousOn.congr ((D.continuous.div_const c).add
    (((((hgL.sub (hf0.div_const c)).comp continuous_snd).mul hE).add
      (((hgR.sub (hf1.div_const c)).comp continuous_snd).mul hEr)).continuousOn))
  intro p _
  simp [balancedComposite, layerA, layerB]
  ring

theorem balanced_periodic (D : AdvectiveCompositeData) (a c ε x : ℝ) :
    Periodic (balancedComposite D a c ε x) unitStrip.periodY := by
  intro y
  change balancedComposite D a c ε x (y + 2 * π) = balancedComposite D a c ε x y
  simp only [balancedComposite, layerA, layerB]
  rw [D.periodicF x y, D.periodicF 0 y, D.periodicF 1 y, D.periodicL y, D.periodicR y]

def balancedJet (D : AdvectiveCompositeData) (a c ε : ℝ) :
    StripEllipticJet2D unitStrip (balancedComposite D a c ε) where
  ux := balancedX D a c ε
  uxx := balancedXX D a c ε
  uy := balancedY D a c ε
  uyy := balancedYY D a c ε
  dx _ y h := (balanced_normal D a c ε (Ioo_subset_Icc_self h.1) y).1
  dxx _ y h := (balanced_normal D a c ε (Ioo_subset_Icc_self h.1) y).2
  dy _ y h := (balanced_tangent D a c ε (Ioo_subset_Icc_self h.1) y).1
  dyy _ y h := (balanced_tangent D a c ε (Ioo_subset_Icc_self h.1) y).2
  left y := (balanced_normal D a c ε (x := 0) ⟨le_rfl, zero_le_one⟩ y).1.hasDerivWithinAt
  right y := (balanced_normal D a c ε (x := 1) ⟨zero_le_one, le_rfl⟩ y).1.hasDerivWithinAt
  continuousOn := balanced_continuous D a c ε
  periodicY x _ := balanced_periodic D a c ε x

/-- Exact residual, including the `ε*a*f_x/c` outer-advection term. -/
theorem balanced_residual (D : AdvectiveCompositeData) {a c ε : ℝ} (he : 0 < ε) (hc : 0 < c)
    (x y : ℝ) :
    (problem he (ε * a) c D.f).residualOn (balancedJet D a c ε).toInteriorJet2D x y =
      ε * a * D.fx x y / c - ε ^ 2 * ((D.fxx x y + D.fyy x y) / c +
        layerA2 D c y * layerEL a c ε x + layerB2 D c y * layerER a c ε x) := by
  have hL := lambdaL_char (a := a) hc
  have hR := lambdaR_char (a := a) hc
  simp only [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, problem,
    advectiveProblem, balancedJet, balancedComposite, balancedX, balancedXX, balancedYY]
  field_simp [he.ne', hc.ne']
  have hL' := congrArg (fun q => c * (layerA D c y * layerEL a c ε x) * q) hL
  have hR' := congrArg (fun q => c * (layerB D c y * layerER a c ε x) * q) hR
  ring_nf at hL' hR' ⊢
  linarith

theorem balanced_traces (D : AdvectiveCompositeData) (a c ε y : ℝ) :
    balancedComposite D a c ε 0 y - D.gL y = layerB D c y * layerER a c ε 0 ∧
      balancedComposite D a c ε 1 y - D.gR y = layerA D c y * layerEL a c ε 1 := by
  simp [balancedComposite, layerA, layerB, layerEL, layerER]
  ring

/-- Constants fixed before `ε`. -/
def dataScale (D : AdvectiveCompositeData) : ℝ := D.M + 1
def layerBound (D : AdvectiveCompositeData) (c : ℝ) := dataScale D + dataScale D / c
def residualLinear (D : AdvectiveCompositeData) (a c : ℝ) := |a| * dataScale D / c
def residualQuadratic (D : AdvectiveCompositeData) (c : ℝ) :=
  2 * dataScale D / c + 2 * layerBound D c
def errorLinear (D : AdvectiveCompositeData) (a c : ℝ) := residualLinear D a c / c
def errorQuadratic (D : AdvectiveCompositeData) (a c : ℝ) :=
  max (residualQuadratic D c / c)
    (2 * layerBound D c * (1 / lambdaL a c ^ 2 + 1 / lambdaR a c ^ 2))

theorem dataScale_pos (D : AdvectiveCompositeData) : 0 < dataScale D := by
  unfold dataScale
  linarith [D.hM]

theorem layerBound_pos (D : AdvectiveCompositeData) {c : ℝ} (hc : 0 < c) : 0 < layerBound D c :=
  add_pos_of_pos_of_nonneg (dataScale_pos D) (div_nonneg (dataScale_pos D).le hc.le)

theorem errorLinear_nonneg (D : AdvectiveCompositeData) {a c : ℝ} (hc : 0 < c) :
    0 ≤ errorLinear D a c := div_nonneg (div_nonneg (mul_nonneg (abs_nonneg a) (dataScale_pos D).le) hc.le) hc.le

theorem errorQuadratic_pos (D : AdvectiveCompositeData) {a c : ℝ} (hc : 0 < c) :
    0 < errorQuadratic D a c := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  exact mul_pos (mul_pos (by norm_num) (layerBound_pos D hc))
    (add_pos (div_pos zero_lt_one (pow_pos (lambdaL_pos (a := a) hc) 2))
      (div_pos zero_lt_one (pow_pos (lambdaR_pos (a := a) hc) 2)))

theorem layer_amplitude_bound (D : AdvectiveCompositeData) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    |layerA D c y| ≤ layerBound D c ∧ |layerB D c y| ≤ layerBound D c := by
  have h0 : |D.f 0 y / c| ≤ dataScale D / c := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((D.fB 0 ⟨le_rfl, zero_le_one⟩ y).trans
      (by unfold dataScale; linarith)) hc.le
  have h1 : |D.f 1 y / c| ≤ dataScale D / c := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((D.fB 1 ⟨zero_le_one, le_rfl⟩ y).trans
      (by unfold dataScale; linarith)) hc.le
  constructor
  · exact (abs_sub _ _).trans (add_le_add ((D.gLB y).trans (by unfold dataScale; linarith)) h0)
  · exact (abs_sub _ _).trans (add_le_add ((D.gRB y).trans (by unfold dataScale; linarith)) h1)

theorem layer_second_bound (D : AdvectiveCompositeData) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    |layerA2 D c y| ≤ layerBound D c ∧ |layerB2 D c y| ≤ layerBound D c := by
  have h0 : |D.fyy 0 y / c| ≤ dataScale D / c := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((D.fyyB 0 ⟨le_rfl, zero_le_one⟩ y).trans
      (by unfold dataScale; linarith)) hc.le
  have h1 : |D.fyy 1 y / c| ≤ dataScale D / c := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((D.fyyB 1 ⟨zero_le_one, le_rfl⟩ y).trans
      (by unfold dataScale; linarith)) hc.le
  exact ⟨(abs_sub _ _).trans (add_le_add ((D.gLyyB y).trans (by unfold dataScale; linarith)) h0),
    (abs_sub _ _).trans (add_le_add ((D.gRyyB y).trans (by unfold dataScale; linarith)) h1)⟩

theorem balanced_boundary_budget (D : AdvectiveCompositeData) {a c ε : ℝ}
    (he : 0 < ε) (hc : 0 < c) (y : ℝ) :
    |balancedComposite D a c ε 0 y - D.gL y| ≤ errorQuadratic D a c * ε ^ 2 ∧
      |balancedComposite D a c ε 1 y - D.gR y| ≤ errorQuadratic D a c * ε ^ 2 := by
  rw [(balanced_traces D a c ε y).1, (balanced_traces D a c ε y).2]
  have hL : |layerA D c y * layerEL a c ε 1| ≤ errorQuadratic D a c * ε ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ layerBound D c * (2 * ε ^ 2 / lambdaL a c ^ 2) :=
        mul_le_mul (layer_amplitude_bound D hc y).1 (layerEL_tail he hc) (abs_nonneg _)
          ((abs_nonneg _).trans (layer_amplitude_bound D hc y).1)
      _ = (2 * layerBound D c * (1 / lambdaL a c ^ 2)) * ε ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
        exact (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (div_nonneg zero_le_one (sq_nonneg _)))
          (mul_nonneg (by norm_num) (layerBound_pos D hc).le)).trans (le_max_right _ _)
  have hR : |layerB D c y * layerER a c ε 0| ≤ errorQuadratic D a c * ε ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ layerBound D c * (2 * ε ^ 2 / lambdaR a c ^ 2) :=
        mul_le_mul (layer_amplitude_bound D hc y).2 (layerER_tail he hc) (abs_nonneg _)
          ((abs_nonneg _).trans (layer_amplitude_bound D hc y).2)
      _ = (2 * layerBound D c * (1 / lambdaR a c ^ 2)) * ε ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
        exact (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (div_nonneg zero_le_one (sq_nonneg _)))
          (mul_nonneg (by norm_num) (layerBound_pos D hc).le)).trans (le_max_right _ _)
  exact ⟨hR, hL⟩

theorem balanced_residual_budget (D : AdvectiveCompositeData) {a c ε : ℝ}
    (he : 0 < ε) (hc : 0 < c) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    |(problem he (ε * a) c D.f).residualOn (balancedJet D a c ε).toInteriorJet2D x y| ≤
      c * (errorLinear D a c * ε + errorQuadratic D a c * ε ^ 2) := by
  have hfx : |D.fx x y| ≤ dataScale D := (D.fxB x hx y).trans (by unfold dataScale; linarith)
  have hxx : |D.fxx x y| ≤ dataScale D := (D.fxxB x hx y).trans (by unfold dataScale; linarith)
  have hyy : |D.fyy x y| ≤ dataScale D := (D.fyyB x hx y).trans (by unfold dataScale; linarith)
  have houter : |(D.fxx x y + D.fyy x y) / c| ≤ 2 * dataScale D / c := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hc.le
  have hA : |layerA2 D c y * layerEL a c ε x| ≤ layerBound D c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (layerEL_bound_of he hc hx.1)).trans
      (layer_second_bound D hc y).1
  have hB : |layerB2 D c y * layerER a c ε x| ≤ layerBound D c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (layerER_bound he hc hx.2)).trans
      (layer_second_bound D hc y).2
  have hlin : |ε * a * D.fx x y / c| ≤ c * (errorLinear D a c * ε) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos he, abs_of_pos hc]
    have h := mul_le_mul_of_nonneg_left hfx (abs_nonneg a)
    have h' := mul_le_mul_of_nonneg_left h he.le
    unfold errorLinear residualLinear
    field_simp [hc.ne']
    nlinarith
  have hquad : |ε ^ 2 * ((D.fxx x y + D.fyy x y) / c +
      layerA2 D c y * layerEL a c ε x + layerB2 D c y * layerER a c ε x)| ≤
      c * (errorQuadratic D a c * ε ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hq : |(D.fxx x y + D.fyy x y) / c + layerA2 D c y * layerEL a c ε x +
        layerB2 D c y * layerER a c ε x| ≤ residualQuadratic D c := by
      calc
        _ ≤ |(D.fxx x y + D.fyy x y) / c| + |layerA2 D c y * layerEL a c ε x| +
            |layerB2 D c y * layerER a c ε x| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by unfold residualQuadratic; linarith
    have hmax : residualQuadratic D c / c ≤ errorQuadratic D a c := le_max_left _ _
    have hmax' := (div_le_iff₀ hc).mp hmax
    calc
      ε ^ 2 * _ ≤ ε ^ 2 * residualQuadratic D c := mul_le_mul_of_nonneg_left hq (sq_nonneg ε)
      _ ≤ ε ^ 2 * (c * errorQuadratic D a c) := by nlinarith [sq_nonneg ε]
      _ = c * (errorQuadratic D a c * ε ^ 2) := by ring
  rw [balanced_residual D he hc]
  exact (abs_sub _ _).trans (by linarith)

/-- The `f_x = 0` residual loses the entire linear-in-`ε` term. -/
theorem balanced_residual_budget_of_fx_zero (D : AdvectiveCompositeData) {a c ε : ℝ}
    (he : 0 < ε) (hc : 0 < c) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ)
    (hfx : D.fx x y = 0) :
    |(problem he (ε * a) c D.f).residualOn (balancedJet D a c ε).toInteriorJet2D x y| ≤
      c * (errorQuadratic D a c * ε ^ 2) := by
  have hxx : |D.fxx x y| ≤ dataScale D := (D.fxxB x hx y).trans (by unfold dataScale; linarith)
  have hyy : |D.fyy x y| ≤ dataScale D := (D.fyyB x hx y).trans (by unfold dataScale; linarith)
  have houter : |(D.fxx x y + D.fyy x y) / c| ≤ 2 * dataScale D / c := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hc.le
  have hA : |layerA2 D c y * layerEL a c ε x| ≤ layerBound D c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (layerEL_bound_of he hc hx.1)).trans
      (layer_second_bound D hc y).1
  have hB : |layerB2 D c y * layerER a c ε x| ≤ layerBound D c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (layerER_bound he hc hx.2)).trans
      (layer_second_bound D hc y).2
  rw [balanced_residual D he hc, hfx, mul_zero, zero_div, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg ε)]
  have hq : |(D.fxx x y + D.fyy x y) / c + layerA2 D c y * layerEL a c ε x +
      layerB2 D c y * layerER a c ε x| ≤ residualQuadratic D c := by
    calc
      _ ≤ |(D.fxx x y + D.fyy x y) / c| + |layerA2 D c y * layerEL a c ε x| +
          |layerB2 D c y * layerER a c ε x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by unfold residualQuadratic; linarith
  have hmax : residualQuadratic D c / c ≤ errorQuadratic D a c := le_max_left _ _
  have hmax' := (div_le_iff₀ hc).mp hmax
  calc
    ε ^ 2 * _ ≤ ε ^ 2 * residualQuadratic D c := mul_le_mul_of_nonneg_left hq (sq_nonneg ε)
    _ ≤ ε ^ 2 * (c * errorQuadratic D a c) := by nlinarith [sq_nonneg ε]
    _ = c * (errorQuadratic D a c * ε ^ 2) := by ring

/-- Conditional balanced-layer error for any classical solution. -/
theorem balanced_error (D : AdvectiveCompositeData) {a c ε : ℝ} (he : 0 < ε) (hc : 0 < c)
    {u : ℝ → ℝ → ℝ} {U : StripEllipticJet2D unitStrip u}
    (hu : StripEllipticSolution (problem he (ε * a) c D.f) (StripSeries.edge D.gL)
      (StripSeries.edge D.gR) U) :
    ∀ x ∈ unitStrip.domX.closed, ∀ y, |u x y - balancedComposite D a c ε x y| ≤
      errorLinear D a c * ε + errorQuadratic D a c * ε ^ 2 := by
  apply strip_advective_dirichlet_error_bound (S := unitStrip) (ν₁ := ε ^ 2) (ν₂ := ε ^ 2)
    (c₀ := c) (δ := errorLinear D a c * ε + errorQuadratic D a c * ε ^ 2)
    (pow_pos he 2) (pow_pos he 2) hc
    (add_nonneg (mul_nonneg (errorLinear_nonneg D hc) he.le)
      (mul_nonneg (errorQuadratic_pos D hc).le (sq_nonneg ε)))
    (fun _ _ => ε * a) (fun _ _ => 0) (fun _ _ => c) D.f (fun _ _ _ => le_rfl) hu
    (balancedJet D a c ε)
  · intro x hx y
    exact balanced_residual_budget D he hc (Ioo_subset_Icc_self hx) y
  · intro y
    exact ((balanced_boundary_budget D he hc y).1).trans
      (le_add_of_nonneg_left (mul_nonneg (errorLinear_nonneg D hc) he.le))
  · intro y
    exact ((balanced_boundary_budget D he hc y).2).trans
      (le_add_of_nonneg_left (mul_nonneg (errorLinear_nonneg D hc) he.le))

/-- Single-entry balanced theorem: existence, uniqueness, and the exact all-positive
`K₁*ε+K₂*ε²` error from polynomially recovered data. -/
theorem balanced_allPositive (D : AdvectiveCompositeData) (P Q : PolyDecay)
    (data : Recovers P.raw Q.raw D.f D.gL D.gR) {a c : ℝ} (hc : 0 < c) :
    ∃ K₁ K₂ : ℝ, K₁ = errorLinear D a c ∧ K₂ = errorQuadratic D a c ∧ 0 ≤ K₁ ∧ 0 < K₂ ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (problem he (ε * a) c D.f) (StripSeries.edge D.gL)
          (StripSeries.edge D.gR) (pairJet P.raw Q.raw (a := ε * a) he hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (problem he (ε * a) c D.f) (StripSeries.edge D.gL)
            (StripSeries.edge D.gR) J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y,
              combine P.raw Q.raw ε (ε * a) c he hc x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine P.raw Q.raw ε (ε * a) c he hc x y - balancedComposite D a c ε x y| ≤
            K₁ * ε + K₂ * ε ^ 2) := by
  refine ⟨errorLinear D a c, errorQuadratic D a c, rfl, rfl,
    errorLinear_nonneg D hc, errorQuadratic_pos D hc, ?_⟩
  intro ε he
  have hu := advective_strip_solve (a := ε * a) he hc data
  have huniq := fun v J hv => advective_strip_unique (a := ε * a) he hc data (v := v) (J := J) hv
  exact ⟨hu, huniq, balanced_error D he hc hu⟩

/-- On `0 < ε ≤ 1` the exact hybrid bound is a genuine uniform `O(ε)` bound. -/
theorem balanced_smallEpsilon (D : AdvectiveCompositeData) (P Q : PolyDecay)
    (data : Recovers P.raw Q.raw D.f D.gL D.gR) {a c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, K = errorLinear D a c + errorQuadratic D a c ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 →
        StripEllipticSolution (problem he (ε * a) c D.f) (StripSeries.edge D.gL)
          (StripSeries.edge D.gR) (pairJet P.raw Q.raw (a := ε * a) he hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (problem he (ε * a) c D.f) (StripSeries.edge D.gL)
            (StripSeries.edge D.gR) J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y,
              combine P.raw Q.raw ε (ε * a) c he hc x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine P.raw Q.raw ε (ε * a) c he hc x y - balancedComposite D a c ε x y| ≤ K * ε) := by
  refine ⟨errorLinear D a c + errorQuadratic D a c, rfl,
    add_pos_of_nonneg_of_pos (errorLinear_nonneg D hc) (errorQuadratic_pos D hc), ?_⟩
  intro ε he hε1
  obtain ⟨K₁, K₂, hK₁, hK₂, _, _, H⟩ := balanced_allPositive D P Q data (a := a) hc
  refine ⟨(H ε he).1, (H ε he).2.1, fun x hx y => ((H ε he).2.2 x hx y).trans ?_⟩
  subst K₁
  subst K₂
  have hquad : errorQuadratic D a c * ε ^ 2 ≤ errorQuadratic D a c * ε := by
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_left hε2 (errorQuadratic_pos D hc).le
  nlinarith [mul_nonneg (errorLinear_nonneg D (a := a) hc) he.le]

/-- If `f_x=0`, the same zero-order composite has all-positive `O(ε²)` error. -/
theorem balanced_quadratic_allPositive (D : AdvectiveCompositeData) (P Q : PolyDecay)
    (data : Recovers P.raw Q.raw D.f D.gL D.gR) {a c : ℝ} (hc : 0 < c)
    (hfx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, D.fx x y = 0) :
    ∃ K : ℝ, K = errorQuadratic D a c ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (problem he (ε * a) c D.f) (StripSeries.edge D.gL)
          (StripSeries.edge D.gR) (pairJet P.raw Q.raw (a := ε * a) he hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (problem he (ε * a) c D.f) (StripSeries.edge D.gL)
            (StripSeries.edge D.gR) J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y,
              combine P.raw Q.raw ε (ε * a) c he hc x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine P.raw Q.raw ε (ε * a) c he hc x y - balancedComposite D a c ε x y| ≤ K * ε ^ 2) := by
  refine ⟨errorQuadratic D a c, rfl, errorQuadratic_pos D hc, ?_⟩
  intro ε he
  have hu := advective_strip_solve (a := ε * a) he hc data
  refine ⟨hu, (fun v J hv => advective_strip_unique (a := ε * a) he hc data (v := v) (J := J) hv), ?_⟩
  apply strip_advective_dirichlet_error_bound (S := unitStrip) (ν₁ := ε ^ 2) (ν₂ := ε ^ 2)
    (c₀ := c) (δ := errorQuadratic D a c * ε ^ 2) (pow_pos he 2) (pow_pos he 2) hc
    (mul_nonneg (errorQuadratic_pos D hc).le (sq_nonneg ε))
    (fun _ _ => ε * a) (fun _ _ => 0) (fun _ _ => c) D.f (fun _ _ _ => le_rfl) hu
    (balancedJet D a c ε)
  · intro x hx y
    exact balanced_residual_budget_of_fx_zero D he hc (Ioo_subset_Icc_self hx) y
      (hfx x (Ioo_subset_Icc_self hx) y)
  · exact fun y => (balanced_boundary_budget D he hc y).1
  · exact fun y => (balanced_boundary_budget D he hc y).2

/-- Strong-advection problem `-ε*Δu+a*u_x+c*u=f`, in the library sign convention. -/
def strongProblem {ε : ℝ} (he : 0 < ε) (a c : ℝ) (F : ℝ → ℝ → ℝ) :=
  advectiveProblem unitStrip he he (fun _ _ => a) (fun _ _ => 0) (fun _ _ => c) F

theorem strongProblem_eq_series {ε : ℝ} (he : 0 < ε) (a c : ℝ) (F : ℝ → ℝ → ℝ) :
    strongProblem he a c F = problem (Real.sqrt_pos.mpr he) a c F := by
  simp only [strongProblem, problem, advectiveProblem, Real.sq_sqrt he.le]

/-- General strong-advection data.  This extends the derivative package without
changing any older declaration. -/
structure StrongData where
  f : ℝ → ℝ → ℝ
  u0 : ℝ → ℝ → ℝ
  u0x : ℝ → ℝ → ℝ
  u0xx : ℝ → ℝ → ℝ
  u0y : ℝ → ℝ → ℝ
  u0yy : ℝ → ℝ → ℝ
  gL : ℝ → ℝ
  gR : ℝ → ℝ
  gRy : ℝ → ℝ
  gRyy : ℝ → ℝ
  normal : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y,
    HasDerivAt (fun z => u0 z y) (u0x x y) x ∧ HasDerivAt (fun z => u0x z y) (u0xx x y) x
  tangent : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y,
    HasDerivAt (u0 x) (u0y x y) y ∧ HasDerivAt (u0y x) (u0yy x y) y
  right : ∀ y, HasDerivAt gR (gRy y) y ∧ HasDerivAt gRy (gRyy y) y
  a : ℝ
  c : ℝ
  ha : 0 < a
  hc : 0 < c
  transport : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, a * u0x x y + c * u0 x y = f x y
  left : ∀ y, u0 0 y = gL y
  continuous : ContinuousOn (fun p : ℝ × ℝ => u0 p.1 p.2) unitStrip.closed
  periodicU : ∀ x, Periodic (u0 x) (2 * π)
  periodicR : Periodic gR (2 * π)
  M : ℝ
  hM : 0 ≤ M
  u0xxB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |u0xx x y| ≤ M
  u0yyB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |u0yy x y| ≤ M
  mismatchB : ∀ y, |gR y - u0 1 y| ≤ M
  mismatch2B : ∀ y, |gRyy y - u0yy 1 y| ≤ M

def outflowER (a ε x : ℝ) : ℝ := Real.exp (-a * (1 - x) / ε)
def outflowHalf (a ε x : ℝ) : ℝ := Real.exp (-a * (1 - x) / (2 * ε))

theorem outflowER_deriv (a ε x : ℝ) :
    HasDerivAt (outflowER a ε) (outflowER a ε x * (a / ε)) x := by
  exact (((((hasDerivAt_id' x).const_sub 1).const_mul (-a)).div_const ε).exp).congr_deriv
    (by simp [outflowER])

theorem outflowHalf_deriv (a ε x : ℝ) :
    HasDerivAt (outflowHalf a ε) (outflowHalf a ε x * (a / (2 * ε))) x := by
  exact (((((hasDerivAt_id' x).const_sub 1).const_mul (-a)).div_const (2 * ε)).exp).congr_deriv
    (by simp [outflowHalf])

theorem outflowER_bound {a ε x : ℝ} (ha : 0 < a) (he : 0 < ε) (hx : x ≤ 1) :
    |outflowER a ε x| ≤ 1 := by
  rw [outflowER, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hx)) he.le

theorem outflowHalf_bound {a ε x : ℝ} (ha : 0 < a) (he : 0 < ε) (hx : x ≤ 1) :
    |outflowHalf a ε x| ≤ 1 := by
  rw [outflowHalf, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hx)) (by positivity)

theorem outflowER_le_half {a ε x : ℝ} (ha : 0 < a) (he : 0 < ε) (hx : x ≤ 1) :
    outflowER a ε x ≤ outflowHalf a ε x := by
  apply Real.exp_le_exp.mpr
  have hnonneg : 0 ≤ a * (1 - x) := mul_nonneg ha.le (sub_nonneg.mpr hx)
  have hdiv : a * (1 - x) / (2 * ε) ≤ a * (1 - x) / ε := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * ε) he]
    nlinarith
  simpa only [neg_mul, neg_div] using neg_le_neg hdiv

theorem outflowER_zero_leak {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    outflowER a ε 0 ≤ 2 * ε / a := by
  have ht := Real.pow_div_factorial_le_exp (a / ε) (by positivity) 1
  have heq : outflowER a ε 0 = Real.exp (-(a / ε)) := by
    unfold outflowER
    congr 1
    ring
  rw [heq, Real.exp_neg, inv_eq_one_div]
  norm_num [Nat.factorial] at ht
  rw [div_le_div_iff₀ (Real.exp_pos _) ha, one_mul]
  field_simp at ht
  nlinarith

def outflowB (D : StrongData) (y : ℝ) := D.gR y - D.u0 1 y
def outflowB2 (D : StrongData) (y : ℝ) := D.gRyy y - D.u0yy 1 y

def strongComposite (D : StrongData) (ε x y : ℝ) : ℝ :=
  D.u0 x y + outflowB D y * outflowER D.a ε x

def strongX (D : StrongData) (ε x y : ℝ) : ℝ :=
  D.u0x x y + outflowB D y * (outflowER D.a ε x * (D.a / ε))
def strongXX (D : StrongData) (ε x y : ℝ) : ℝ :=
  D.u0xx x y + (D.a / ε) ^ 2 * (outflowB D y * outflowER D.a ε x)
def strongY (D : StrongData) (ε x y : ℝ) : ℝ :=
  D.u0y x y + (D.gRy y - D.u0y 1 y) * outflowER D.a ε x
def strongYY (D : StrongData) (ε x y : ℝ) : ℝ :=
  D.u0yy x y + outflowB2 D y * outflowER D.a ε x

theorem outflowB_jet (D : StrongData) (y : ℝ) :
    HasDerivAt (outflowB D) (D.gRy y - D.u0y 1 y) y ∧
      HasDerivAt (fun z => D.gRy z - D.u0y 1 z) (outflowB2 D y) y := by
  exact ⟨(D.right y).1.sub (D.tangent 1 ⟨zero_le_one, le_rfl⟩ y).1,
    (D.right y).2.sub (D.tangent 1 ⟨zero_le_one, le_rfl⟩ y).2⟩

theorem strong_normal (D : StrongData) (ε : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => strongComposite D ε z y) (strongX D ε x y) x ∧
      HasDerivAt (fun z => strongX D ε z y) (strongXX D ε x y) x := by
  obtain ⟨hf, hf'⟩ := D.normal x hx y
  have hl := outflowER_deriv D.a ε x
  refine ⟨(hf.add (hl.const_mul (outflowB D y))), ?_⟩
  exact (hf'.add ((hl.mul_const (D.a / ε)).const_mul (outflowB D y))).congr_deriv (by
    unfold strongXX
    ring)

theorem strong_tangent (D : StrongData) (ε : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (strongComposite D ε x) (strongY D ε x y) y ∧
      HasDerivAt (strongY D ε x) (strongYY D ε x y) y := by
  obtain ⟨hf, hf'⟩ := D.tangent x hx y
  obtain ⟨hl, hl'⟩ := outflowB_jet D y
  exact ⟨hf.add (hl.mul_const (outflowER D.a ε x)), hf'.add (hl'.mul_const (outflowER D.a ε x))⟩

theorem strong_continuous (D : StrongData) (ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => strongComposite D ε p.1 p.2) unitStrip.closed := by
  have hgR : Continuous D.gR := continuous_iff_continuousAt.mpr fun y => (D.right y).1.continuousAt
  have hu1 : Continuous (fun y => D.u0 1 y) := D.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩)
  have hE : Continuous (fun p : ℝ × ℝ => outflowER D.a ε p.1) := by unfold outflowER; fun_prop
  exact D.continuous.add (((hgR.sub hu1).comp continuous_snd).mul hE).continuousOn

theorem strong_periodic (D : StrongData) (ε x : ℝ) :
    Periodic (strongComposite D ε x) unitStrip.periodY := by
  intro y
  change strongComposite D ε x (y + 2 * π) = strongComposite D ε x y
  simp only [strongComposite, outflowB]
  rw [D.periodicU x y, D.periodicU 1 y, D.periodicR y]

def strongJet (D : StrongData) (ε : ℝ) : StripEllipticJet2D unitStrip (strongComposite D ε) where
  ux := strongX D ε
  uxx := strongXX D ε
  uy := strongY D ε
  uyy := strongYY D ε
  dx _ y h := (strong_normal D ε (Ioo_subset_Icc_self h.1) y).1
  dxx _ y h := (strong_normal D ε (Ioo_subset_Icc_self h.1) y).2
  dy _ y h := (strong_tangent D ε (Ioo_subset_Icc_self h.1) y).1
  dyy _ y h := (strong_tangent D ε (Ioo_subset_Icc_self h.1) y).2
  left y := (strong_normal D ε (x := 0) ⟨le_rfl, zero_le_one⟩ y).1.hasDerivWithinAt
  right y := (strong_normal D ε (x := 1) ⟨zero_le_one, le_rfl⟩ y).1.hasDerivWithinAt
  continuousOn := strong_continuous D ε
  periodicY x _ := strong_periodic D ε x

theorem strongComposite_residual (D : StrongData) {ε : ℝ} (he : 0 < ε)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    (strongProblem he D.a D.c D.f).residualOn (strongJet D ε).toInteriorJet2D x y =
      -ε * (D.u0xx x y + D.u0yy x y + outflowB2 D y * outflowER D.a ε x) +
        D.c * outflowB D y * outflowER D.a ε x := by
  simp only [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, strongProblem,
    advectiveProblem, strongJet, strongComposite, strongX, strongXX, strongYY, outflowB2]
  rw [← D.transport x hx y]
  field_simp [he.ne']
  ring

/-- Barrier `ε*M₀+ε*M₁*exp(-a(1-x)/(2ε))`. -/
def strongBarrier (a ε M₀ M₁ x : ℝ) : ℝ := ε * M₀ + ε * M₁ * outflowHalf a ε x
def strongBarrierX (a ε M₁ x : ℝ) : ℝ := ε * M₁ * (outflowHalf a ε x * (a / (2 * ε)))
def strongBarrierXX (a ε M₁ x : ℝ) : ℝ :=
  ε * M₁ * ((a / (2 * ε)) ^ 2 * outflowHalf a ε x)

def strongCandidate (D : StrongData) (ε M₀ M₁ s x y : ℝ) : ℝ :=
  strongComposite D ε x y + s * strongBarrier D.a ε M₀ M₁ x

def strongCandidateX (D : StrongData) (ε _M₀ M₁ s x y : ℝ) : ℝ :=
  strongX D ε x y + s * strongBarrierX D.a ε M₁ x
def strongCandidateXX (D : StrongData) (ε _M₀ M₁ s x y : ℝ) : ℝ :=
  strongXX D ε x y + s * strongBarrierXX D.a ε M₁ x
def strongCandidateY (D : StrongData) (ε _M₀ _M₁ _s x y : ℝ) : ℝ := strongY D ε x y
def strongCandidateYY (D : StrongData) (ε _M₀ _M₁ _s x y : ℝ) : ℝ := strongYY D ε x y

theorem strongBarrier_normal (a ε M₀ M₁ x : ℝ) :
    HasDerivAt (strongBarrier a ε M₀ M₁) (strongBarrierX a ε M₁ x) x ∧
      HasDerivAt (strongBarrierX a ε M₁) (strongBarrierXX a ε M₁ x) x := by
  have h := outflowHalf_deriv a ε x
  exact ⟨((h.const_mul (ε * M₁)).const_add (ε * M₀)),
    (h.mul_const (a / (2 * ε))).const_mul (ε * M₁) |>.congr_deriv (by
      unfold strongBarrierXX
      ring)⟩

theorem strongCandidate_normal (D : StrongData) (ε M₀ M₁ s : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => strongCandidate D ε M₀ M₁ s z y) (strongCandidateX D ε M₀ M₁ s x y) x ∧
      HasDerivAt (fun z => strongCandidateX D ε M₀ M₁ s z y)
        (strongCandidateXX D ε M₀ M₁ s x y) x := by
  obtain ⟨h, h'⟩ := strong_normal D ε hx y
  obtain ⟨b, b'⟩ := strongBarrier_normal D.a ε M₀ M₁ x
  exact ⟨h.add (b.const_mul s), h'.add (b'.const_mul s)⟩

theorem strongCandidate_tangent (D : StrongData) (ε M₀ M₁ s : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (strongCandidate D ε M₀ M₁ s x) (strongCandidateY D ε M₀ M₁ s x y) y ∧
      HasDerivAt (strongCandidateY D ε M₀ M₁ s x) (strongCandidateYY D ε M₀ M₁ s x y) y := by
  exact ⟨(strong_tangent D ε hx y).1.add_const (s * strongBarrier D.a ε M₀ M₁ x),
    (strong_tangent D ε hx y).2⟩

theorem strongCandidate_continuous (D : StrongData) (ε M₀ M₁ s : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => strongCandidate D ε M₀ M₁ s p.1 p.2) unitStrip.closed := by
  have hB : Continuous (fun p : ℝ × ℝ => strongBarrier D.a ε M₀ M₁ p.1) := by
    unfold strongBarrier outflowHalf
    fun_prop
  exact (strong_continuous D ε).add (hB.continuousOn.const_mul s)

theorem strongCandidate_periodic (D : StrongData) (ε M₀ M₁ s x : ℝ) :
    Periodic (strongCandidate D ε M₀ M₁ s x) unitStrip.periodY := by
  intro y
  exact congrArg (· + s * strongBarrier D.a ε M₀ M₁ x) (strong_periodic D ε x y)

def strongCandidateJet (D : StrongData) (ε M₀ M₁ s : ℝ) :
    StripEllipticJet2D unitStrip (strongCandidate D ε M₀ M₁ s) where
  ux := strongCandidateX D ε M₀ M₁ s
  uxx := strongCandidateXX D ε M₀ M₁ s
  uy := strongCandidateY D ε M₀ M₁ s
  uyy := strongCandidateYY D ε M₀ M₁ s
  dx _ y h := (strongCandidate_normal D ε M₀ M₁ s (Ioo_subset_Icc_self h.1) y).1
  dxx _ y h := (strongCandidate_normal D ε M₀ M₁ s (Ioo_subset_Icc_self h.1) y).2
  dy _ y h := (strongCandidate_tangent D ε M₀ M₁ s (Ioo_subset_Icc_self h.1) y).1
  dyy _ y h := (strongCandidate_tangent D ε M₀ M₁ s (Ioo_subset_Icc_self h.1) y).2
  left y := (strongCandidate_normal D ε M₀ M₁ s (x := 0) ⟨le_rfl, zero_le_one⟩ y).1.hasDerivWithinAt
  right y := (strongCandidate_normal D ε M₀ M₁ s (x := 1) ⟨zero_le_one, le_rfl⟩ y).1.hasDerivWithinAt
  continuousOn := strongCandidate_continuous D ε M₀ M₁ s
  periodicY x _ := strongCandidate_periodic D ε M₀ M₁ s x

theorem strongCandidate_residual (D : StrongData) {ε : ℝ} (he : 0 < ε)
    (M₀ M₁ s : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    (strongProblem he D.a D.c D.f).residualOn
        (strongCandidateJet D ε M₀ M₁ s).toInteriorJet2D x y =
      (-ε * (D.u0xx x y + D.u0yy x y + outflowB2 D y * outflowER D.a ε x) +
        D.c * outflowB D y * outflowER D.a ε x) +
        s * (ε * D.c * M₀ + M₁ * (D.a ^ 2 / 4 + ε * D.c) * outflowHalf D.a ε x) := by
  simp only [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, strongProblem,
    advectiveProblem, strongCandidateJet, strongCandidate, strongCandidateX,
    strongCandidateXX, strongCandidateYY, strongX, strongXX, strongYY,
    strongBarrier, strongBarrierX, strongBarrierXX, strongComposite, outflowB, outflowB2]
  rw [← D.transport x hx y]
  field_simp [he.ne']
  ring

/-- Explicit barrier constants, fixed independently of `ε`. -/
def strongScale (D : StrongData) : ℝ := D.M + 1
def strongM0 (D : StrongData) : ℝ := 3 * strongScale D / D.c + 2 * strongScale D / D.a + 1
def strongM1 (D : StrongData) : ℝ := 4 * D.c * strongScale D / D.a ^ 2 + 1

theorem strongScale_pos (D : StrongData) : 0 < strongScale D := by
  unfold strongScale
  linarith [D.hM]

theorem strongM0_pos (D : StrongData) : 0 < strongM0 D := by
  unfold strongM0
  have hs := strongScale_pos D
  have ha := D.ha
  have hc := D.hc
  positivity

theorem strongM1_pos (D : StrongData) : 0 < strongM1 D := by
  unfold strongM1
  have hs := strongScale_pos D
  have ha := D.ha
  have hc := D.hc
  positivity

theorem strongCandidate_residual_bounds (D : StrongData) {ε : ℝ} (he : 0 < ε)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    (strongProblem he D.a D.c D.f).residualOn
        (strongCandidateJet D ε (strongM0 D) (strongM1 D) (-1)).toInteriorJet2D x y ≤ 0 ∧
      0 ≤ (strongProblem he D.a D.c D.f).residualOn
        (strongCandidateJet D ε (strongM0 D) (strongM1 D) 1).toInteriorJet2D x y := by
  rw [strongCandidate_residual D he _ _ _ hx, strongCandidate_residual D he _ _ _ hx]
  have hxx := (D.u0xxB x hx y).trans (show D.M ≤ strongScale D by unfold strongScale; linarith)
  have hyy := (D.u0yyB x hx y).trans (show D.M ≤ strongScale D by unfold strongScale; linarith)
  have hB := (D.mismatchB y).trans (show D.M ≤ strongScale D by unfold strongScale; linarith)
  have hB2 : |outflowB2 D y * outflowER D.a ε x| ≤ strongScale D := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (outflowER_bound D.ha he hx.2)).trans
      ((D.mismatch2B y).trans (show D.M ≤ strongScale D by unfold strongScale; linarith))
  have hhalf := outflowER_le_half D.ha he hx.2
  have hhalf0 : 0 < outflowHalf D.a ε x := Real.exp_pos _
  have houter : |-ε * (D.u0xx x y + D.u0yy x y + outflowB2 D y * outflowER D.a ε x)| ≤
      3 * ε * strongScale D := by
    rw [abs_mul, abs_neg, abs_of_pos he]
    have hsum : |D.u0xx x y + D.u0yy x y + outflowB2 D y * outflowER D.a ε x| ≤
        3 * strongScale D := by
      calc
        _ ≤ |D.u0xx x y| + |D.u0yy x y| + |outflowB2 D y * outflowER D.a ε x| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by linarith
    calc
      ε * _ ≤ ε * (3 * strongScale D) := mul_le_mul_of_nonneg_left hsum he.le
      _ = 3 * ε * strongScale D := by ring
  have hlayer : |D.c * outflowB D y * outflowER D.a ε x| ≤
      D.c * strongScale D * outflowHalf D.a ε x := by
    rw [abs_mul, abs_mul, abs_of_pos D.hc]
    calc
      D.c * |outflowB D y| * |outflowER D.a ε x| ≤
          D.c * strongScale D * outflowER D.a ε x := by
        have hE := (abs_of_pos (Real.exp_pos _) : |outflowER D.a ε x| = outflowER D.a ε x)
        rw [hE]
        have hbc := mul_le_mul_of_nonneg_left hB D.hc.le
        simp only [outflowB]
        exact mul_le_mul_of_nonneg_right hbc (show 0 ≤ outflowER D.a ε x from (Real.exp_pos _).le)
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (mul_nonneg D.hc.le (strongScale_pos D).le)
  have hconst : 3 * ε * strongScale D ≤ ε * D.c * strongM0 D := by
    have hm : 3 * strongScale D / D.c ≤ strongM0 D := by
      unfold strongM0
      have hs := strongScale_pos D
      have ha := D.ha
      have hnon : 0 ≤ 2 * strongScale D / D.a + 1 := by positivity
      linarith
    calc
      3 * ε * strongScale D = ε * D.c * (3 * strongScale D / D.c) := by
        field_simp [D.hc.ne']
      _ ≤ ε * D.c * strongM0 D :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg he.le D.hc.le)
  have hexp : D.c * strongScale D * outflowHalf D.a ε x ≤
      strongM1 D * (D.a ^ 2 / 4 + ε * D.c) * outflowHalf D.a ε x := by
    apply mul_le_mul_of_nonneg_right _ hhalf0.le
    have hm : 4 * D.c * strongScale D / D.a ^ 2 ≤ strongM1 D := by
      unfold strongM1
      have hs := strongScale_pos D
      have hc := D.hc
      linarith
    have hbase : D.c * strongScale D ≤ strongM1 D * (D.a ^ 2 / 4) := by
      calc
        D.c * strongScale D = (4 * D.c * strongScale D / D.a ^ 2) * (D.a ^ 2 / 4) := by
          field_simp [D.ha.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
    nlinarith [mul_nonneg (strongM1_pos D).le (mul_nonneg he.le D.hc.le)]
  constructor
  · linarith [le_abs_self (-ε * (D.u0xx x y + D.u0yy x y + outflowB2 D y * outflowER D.a ε x)),
      le_abs_self (D.c * outflowB D y * outflowER D.a ε x)]
  · linarith [neg_le_abs (-ε * (D.u0xx x y + D.u0yy x y + outflowB2 D y * outflowER D.a ε x)),
      neg_le_abs (D.c * outflowB D y * outflowER D.a ε x)]

theorem strongCandidate_residual_lower (D : StrongData) {ε : ℝ} (he : 0 < ε)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    (strongProblem he D.a D.c D.f).residualOn
      (strongCandidateJet D ε (strongM0 D) (strongM1 D) (-1)).toInteriorJet2D x y ≤ 0 :=
  (strongCandidate_residual_bounds D he hx y).1

theorem strongCandidate_residual_upper (D : StrongData) {ε : ℝ} (he : 0 < ε)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    0 ≤ (strongProblem he D.a D.c D.f).residualOn
      (strongCandidateJet D ε (strongM0 D) (strongM1 D) 1).toInteriorJet2D x y :=
  (strongCandidate_residual_bounds D he hx y).2

theorem strongBarrier_nonneg {a ε M₀ M₁ x : ℝ} (he : 0 < ε)
    (h0 : 0 ≤ M₀) (h1 : 0 ≤ M₁) : 0 ≤ strongBarrier a ε M₀ M₁ x := by
  unfold strongBarrier
  have hh : 0 ≤ outflowHalf a ε x := (Real.exp_pos _).le
  positivity

theorem strong_left_leak (D : StrongData) {ε : ℝ} (he : 0 < ε) (y : ℝ) :
    |outflowB D y * outflowER D.a ε 0| ≤ ε * strongM0 D := by
  rw [abs_mul, abs_of_pos (show 0 < outflowER D.a ε 0 from Real.exp_pos _)]
  calc
    |outflowB D y| * outflowER D.a ε 0 ≤ strongScale D * (2 * ε / D.a) :=
      mul_le_mul ((D.mismatchB y).trans (show D.M ≤ strongScale D by unfold strongScale; linarith))
        (outflowER_zero_leak D.ha he) (show 0 ≤ outflowER D.a ε 0 from (Real.exp_pos _).le) ((abs_nonneg _).trans
          ((D.mismatchB y).trans (show D.M ≤ strongScale D by unfold strongScale; linarith)))
    _ ≤ ε * strongM0 D := by
      have hm : 2 * strongScale D / D.a ≤ strongM0 D := by
        unfold strongM0
        have hs := strongScale_pos D
        have hc := D.hc
        have hnon : 0 ≤ 3 * strongScale D / D.c + 1 := by positivity
        linarith
      calc
        strongScale D * (2 * ε / D.a) = ε * (2 * strongScale D / D.a) := by ring
        _ ≤ ε * strongM0 D := mul_le_mul_of_nonneg_left hm he.le

theorem strongBarrier_lower_const {a ε M₀ M₁ x : ℝ} (he : 0 < ε) (h1 : 0 ≤ M₁) :
    ε * M₀ ≤ strongBarrier a ε M₀ M₁ x := by
  unfold strongBarrier
  have hh0 : 0 ≤ outflowHalf a ε x := (Real.exp_pos _).le
  have hh : 0 ≤ ε * M₁ * outflowHalf a ε x := mul_nonneg (mul_nonneg he.le h1) hh0
  linarith

theorem strong_left_leak_barrier (D : StrongData) {ε : ℝ} (he : 0 < ε) (y : ℝ) :
    |outflowB D y * outflowER D.a ε 0| ≤ strongBarrier D.a ε (strongM0 D) (strongM1 D) 0 :=
  (strong_left_leak D he y).trans (strongBarrier_lower_const he (strongM1_pos D).le)

theorem strong_error (D : StrongData) {ε : ℝ} (he : 0 < ε)
    {u : ℝ → ℝ → ℝ} {U : StripEllipticJet2D unitStrip u}
    (hu : StripEllipticSolution (strongProblem he D.a D.c D.f)
      (StripSeries.edge D.gL) (StripSeries.edge D.gR) U) :
    ∀ x ∈ unitStrip.domX.closed, ∀ y, |u x y - strongComposite D ε x y| ≤
      ε * (strongM0 D + strongM1 D) := by
  have hul (y : ℝ) : u 0 y = D.gL y := by
    apply sub_eq_zero.mp
    simpa [StripSeries.edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
      BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, unitStrip] using hu.left y
  have hur (y : ℝ) : u 1 y = D.gR y := by
    apply sub_eq_zero.mp
    simpa [StripSeries.edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
      BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, unitStrip] using hu.right y
  have hV0 (y : ℝ) : strongComposite D ε 0 y = D.gL y + outflowB D y * outflowER D.a ε 0 := by
    rw [strongComposite, D.left y]
  have hV1 (y : ℝ) : strongComposite D ε 1 y = D.gR y := by
    simp [strongComposite, outflowB, outflowER]
  have hbar (z : ℝ) : 0 ≤ strongBarrier D.a ε (strongM0 D) (strongM1 D) z :=
    strongBarrier_nonneg he (strongM0_pos D).le (strongM1_pos D).le
  have hlo : StripEllipticOrder (strongProblem he D.a D.c D.f) (StripSeries.edge D.gL)
      (StripSeries.edge D.gR) (strongCandidateJet D ε (strongM0 D) (strongM1 D) (-1)) U := by
    refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
    · rw [hu.residual x hx y]
      exact strongCandidate_residual_lower D he (Ioo_subset_Icc_self hx) y
    · simp only [StripSeries.edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, strongCandidateJet,
        strongCandidate, unitStrip, one_mul, zero_mul, sub_zero]
      rw [hul y]
      rw [hV0]
      have hh := abs_le.mp (strong_left_leak_barrier D he y)
      linarith [hh.1, hh.2, hbar 0]
    · simp only [StripSeries.edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, strongCandidateJet,
        strongCandidate, unitStrip, one_mul, zero_mul, add_zero]
      rw [hur y]
      rw [hV1]
      linarith [hbar 1]
  have hhi : StripEllipticOrder (strongProblem he D.a D.c D.f) (StripSeries.edge D.gL)
      (StripSeries.edge D.gR) U (strongCandidateJet D ε (strongM0 D) (strongM1 D) 1) := by
    refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
    · rw [hu.residual x hx y]
      exact strongCandidate_residual_upper D he (Ioo_subset_Icc_self hx) y
    · simp only [StripSeries.edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, strongCandidateJet,
        strongCandidate, unitStrip, one_mul, zero_mul, sub_zero]
      rw [hul y]
      rw [hV0]
      have hh := abs_le.mp (strong_left_leak_barrier D he y)
      linarith [hh.1, hh.2, hbar 0]
    · simp only [StripSeries.edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, strongCandidateJet,
        strongCandidate, unitStrip, one_mul, zero_mul, add_zero]
      rw [hur y]
      rw [hV1]
      linarith [hbar 1]
  have pl : (StripSeries.edge D.gL).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  have pr : (StripSeries.edge D.gR).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  have mono (x : ℝ) (_ : x ∈ unitStrip.domX.interior) (y : ℝ) :
      StrictMono ((strongProblem he D.a D.c D.f).reaction x y) := by
    intro z w hzw
    exact mul_lt_mul_of_pos_left hzw D.hc
  intro x hx y
  have hlo' := strip_elliptic_comparison _ pl pr hlo (fun a ha b h => mono a ha b h) x hx y
  have hhi' := strip_elliptic_comparison _ pl pr hhi (fun a ha b h => mono a ha b h) x hx y
  have hhalf1 : outflowHalf D.a ε x ≤ 1 := (le_abs_self _).trans (outflowHalf_bound D.ha he hx.2)
  have hB : strongBarrier D.a ε (strongM0 D) (strongM1 D) x ≤ ε * (strongM0 D + strongM1 D) := by
    unfold strongBarrier
    have h := mul_le_mul_of_nonneg_left hhalf1 (mul_nonneg he.le (strongM1_pos D).le)
    nlinarith [strongM0_pos D, strongM1_pos D]
  change strongCandidate D ε (strongM0 D) (strongM1 D) (-1) x y ≤ u x y at hlo'
  change u x y ≤ strongCandidate D ε (strongM0 D) (strongM1 D) 1 x y at hhi'
  dsimp only [strongCandidate] at hlo' hhi'
  exact abs_le.mpr ⟨by linarith [hbar x], by linarith⟩

/-- Single-entry strong-advection theorem, with the true solution generated by the
same polynomial Fourier engine at diffusion `(√ε)²=ε`. -/
theorem strong_allPositive (D : StrongData) (P Q : PolyDecay)
    (data : Recovers P.raw Q.raw D.f D.gL D.gR) :
    ∃ K : ℝ, K = strongM0 D + strongM1 D ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (strongProblem he D.a D.c D.f) (StripSeries.edge D.gL)
          (StripSeries.edge D.gR) (pairJet P.raw Q.raw (a := D.a) (Real.sqrt_pos.mpr he) D.hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (strongProblem he D.a D.c D.f) (StripSeries.edge D.gL)
            (StripSeries.edge D.gR) J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y,
              combine P.raw Q.raw (Real.sqrt ε) D.a D.c (Real.sqrt_pos.mpr he) D.hc x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine P.raw Q.raw (Real.sqrt ε) D.a D.c (Real.sqrt_pos.mpr he) D.hc x y -
            strongComposite D ε x y| ≤ K * ε) := by
  refine ⟨strongM0 D + strongM1 D, rfl, add_pos (strongM0_pos D) (strongM1_pos D), ?_⟩
  intro ε he
  have hs : strongProblem he D.a D.c D.f = problem (Real.sqrt_pos.mpr he) D.a D.c D.f :=
    strongProblem_eq_series he D.a D.c D.f
  have hu : StripEllipticSolution (strongProblem he D.a D.c D.f) (StripSeries.edge D.gL)
      (StripSeries.edge D.gR) (pairJet P.raw Q.raw (a := D.a) (Real.sqrt_pos.mpr he) D.hc) := by
    rw [hs]
    exact advective_strip_solve (a := D.a) (Real.sqrt_pos.mpr he) D.hc data
  refine ⟨hu, ?_, by simpa only [mul_comm] using strong_error D he hu⟩
  intro v J hv
  rw [hs] at hv
  exact advective_strip_unique (a := D.a) (Real.sqrt_pos.mpr he) D.hc data hv

/-- Integrating-factor weight and primitive used by the general outer solution. -/
def transportWeight (a c x : ℝ) : ℝ := Real.exp (-(c / a) * x)
def transportPrimitive (a c : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, Real.exp ((c / a) * s) * g s y

def transportPrimitiveY (a c : ℝ) (_g gy : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  transportWeight a c x * (∫ s in (0 : ℝ)..x, Real.exp ((c / a) * s) * gy s y)

def transportOuter (a c : ℝ) (f : ℝ → ℝ → ℝ) (gL : ℝ → ℝ) (x y : ℝ) : ℝ :=
  gL y * transportWeight a c x + (1 / a) * (transportWeight a c x * transportPrimitive a c f x y)

def transportOuterX (a c : ℝ) (f : ℝ → ℝ → ℝ) (gL : ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(c / a) * gL y * transportWeight a c x +
    (1 / a) * (-(c / a) * transportWeight a c x * transportPrimitive a c f x y + f x y)

def transportOuterXX (a c : ℝ) (f fx : ℝ → ℝ → ℝ) (gL : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (c / a) ^ 2 * gL y * transportWeight a c x + (1 / a) *
    ((c / a) ^ 2 * transportWeight a c x * transportPrimitive a c f x y -
      (c / a) * f x y + fx x y)

def transportOuterY (a c : ℝ) (f fy : ℝ → ℝ → ℝ) (_gL gLy : ℝ → ℝ) (x y : ℝ) : ℝ :=
  gLy y * transportWeight a c x + (1 / a) * transportPrimitiveY a c f fy x y

def transportOuterYY (a c : ℝ) (_f fy fyy : ℝ → ℝ → ℝ) (_gLy gLyy : ℝ → ℝ) (x y : ℝ) : ℝ :=
  gLyy y * transportWeight a c x + (1 / a) * transportPrimitiveY a c fy fyy x y

theorem transportWeight_deriv (a c x : ℝ) :
    HasDerivAt (transportWeight a c) (transportWeight a c x * (-(c / a))) x := by
  exact (((hasDerivAt_id' x).const_mul (-(c / a))).exp).congr_deriv (by simp [transportWeight])

theorem transportPrimitive_normal {a c : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) (x y : ℝ) :
    HasDerivAt (fun z => transportPrimitive a c g z y)
      (Real.exp ((c / a) * x) * g x y) x := by
  have hc : Continuous (fun s => Real.exp ((c / a) * s) * g s y) := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg.comp (continuous_id.prodMk continuous_const))
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem transportPrimitive_tangent {a c M : ℝ} {g gy : ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (hgy : Continuous (fun p : ℝ × ℝ => gy p.1 p.2))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivAt (g s) (gy s y) y)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, |gy s y| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    (HasDerivAt (fun z => transportPrimitive a c g x z)
      (∫ s in (0 : ℝ)..x, Real.exp ((c / a) * s) * gy s y) y) ∧
    HasDerivAt (fun z => transportWeight a c x * transportPrimitive a c g x z)
      (transportPrimitiveY a c g gy x y) y := by
  let q := c / a
  let F : ℝ → ℝ → ℝ := fun z s => Real.exp (q * s) * g s z
  let F' : ℝ → ℝ → ℝ := fun z s => Real.exp (q * s) * gy s z
  let bound : ℝ := Real.exp |q| * M
  have hs (s : ℝ) (hs : s ∈ Ι (0 : ℝ) x) : s ∈ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le hx.1] at hs
    exact ⟨hs.1.le, hs.2.trans hx.2⟩
  have hbound (s : ℝ) (hsI : s ∈ Ι (0 : ℝ) x) (z : ℝ) : ‖F' z s‖ ≤ bound := by
    have hs' := hs s hsI
    have hsabs : |s| ≤ 1 := by
      rw [uIoc_of_le hx.1] at hsI
      exact abs_le.mpr ⟨by linarith [hsI.1], by linarith [hsI.2, hx.2]⟩
    have he : Real.exp (q * s) ≤ Real.exp |q| := by
      apply Real.exp_le_exp.mpr
      calc
        q * s ≤ |q * s| := le_abs_self _
        _ = |q| * |s| := abs_mul _ _
        _ ≤ |q| * 1 := mul_le_mul_of_nonneg_left hsabs (abs_nonneg q)
        _ = |q| := mul_one _
    change |Real.exp (q * s) * gy s z| ≤ Real.exp |q| * M
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul he (hb s hs' z) (abs_nonneg _) (Real.exp_pos _).le
  have hmeas (z : ℝ) : AEStronglyMeasurable (F z) (MeasureTheory.volume.restrict (Ι (0 : ℝ) x)) := by
    have hc : Continuous (F z) := by
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hg.comp (continuous_id.prodMk continuous_const))
    exact hc.aestronglyMeasurable
  have hcint : IntervalIntegrable (F y) MeasureTheory.volume 0 x := by
    have hc : Continuous (F y) := by
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hg.comp (continuous_id.prodMk continuous_const))
    exact hc.intervalIntegrable _ _
  have hm' : AEStronglyMeasurable (F' y) (MeasureTheory.volume.restrict (Ι (0 : ℝ) x)) := by
    have hc : Continuous (F' y) := by
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hgy.comp (continuous_id.prodMk continuous_const))
    exact hc.aestronglyMeasurable
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := y) (s := Set.univ) (bound := fun _ => bound)
    univ_mem (Eventually.of_forall hmeas) hcint hm'
    (Filter.Eventually.of_forall (fun s hsI z _ => hbound s hsI z))
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall (fun s hsI z _ =>
      (hd s (hs s hsI) z).const_mul (Real.exp (q * s))))
  have hH := H.2
  change HasDerivAt (fun z => transportPrimitive a c g x z)
    (∫ s in (0 : ℝ)..x, Real.exp ((c / a) * s) * gy s y) y at hH
  exact ⟨hH, hH.const_mul (transportWeight a c x)⟩

theorem transportOuter_normal {a c : ℝ} {f fx : ℝ → ℝ → ℝ} {gL : ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y,
      HasDerivAt (fun z => f z y) (fx x y) x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => transportOuter a c f gL z y) (transportOuterX a c f gL x y) x ∧
      HasDerivAt (fun z => transportOuterX a c f gL z y) (transportOuterXX a c f fx gL x y) x := by
  have hw := transportWeight_deriv a c x
  have hp := transportPrimitive_normal (a := a) (c := c) hf x y
  have hcancel : transportWeight a c x * Real.exp ((c / a) * x) = 1 := by
    unfold transportWeight
    rw [← Real.exp_add]
    ring_nf
    simp
  have h1 : HasDerivAt (fun z => transportOuter a c f gL z y) (transportOuterX a c f gL x y) x := by
    refine ((hw.const_mul (gL y)).add ((hw.mul hp).const_mul (1 / a))).congr_deriv ?_
    unfold transportOuterX
    linear_combination (1 / a) * f x y * hcancel
  have h2 : HasDerivAt (fun z => transportOuterX a c f gL z y) (transportOuterXX a c f fx gL x y) x := by
    have hb := ((hw.const_mul (-(c / a) * gL y)).add
      (((hw.mul hp).const_mul (-(c / a) * (1 / a))).add ((hd x hx y).const_mul (1 / a)))).congr_deriv
      (show -(c / a) * gL y * (transportWeight a c x * -(c / a)) +
          (-(c / a) * (1 / a) * (transportWeight a c x * -(c / a) *
              transportPrimitive a c f x y + transportWeight a c x *
                (Real.exp ((c / a) * x) * f x y)) + 1 / a * fx x y) =
        transportOuterXX a c f fx gL x y from by
        unfold transportOuterXX
        linear_combination (-(c / a) * (1 / a) * f x y) * hcancel)
    convert hb using 1
    funext z
    unfold transportOuterX
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  exact ⟨h1, h2⟩

theorem transportOuter_tangent {a c M : ℝ} {f fy fyy : ℝ → ℝ → ℝ} {gL gLy gLyy : ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfy : Continuous (fun p : ℝ × ℝ => fy p.1 p.2))
    (hfyy : Continuous (fun p : ℝ × ℝ => fyy p.1 p.2))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivAt (f s) (fy s y) y)
    (hdd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivAt (fy s) (fyy s y) y)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, |fy s y| ≤ M)
    (hbb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, |fyy s y| ≤ M)
    (hg : ∀ y, HasDerivAt gL (gLy y) y ∧ HasDerivAt gLy (gLyy y) y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (transportOuter a c f gL x) (transportOuterY a c f fy gL gLy x y) y ∧
      HasDerivAt (transportOuterY a c f fy gL gLy x)
        (transportOuterYY a c f fy fyy gLy gLyy x y) y := by
  have h1 : HasDerivAt (fun z => transportPrimitive a c f x z)
      (∫ s in (0 : ℝ)..x, Real.exp ((c / a) * s) * fy s y) y :=
    (transportPrimitive_tangent (a := a) (c := c) hf hfy hd hb hx y).1
  have h2 : HasDerivAt (fun z => transportWeight a c x * transportPrimitive a c fy x z)
      (transportPrimitiveY a c fy fyy x y) y :=
    (transportPrimitive_tangent (a := a) (c := c) hfy hfyy hdd hbb hx y).2
  refine ⟨((hg y).1.mul_const (transportWeight a c x)).add
      ((h1.const_mul (transportWeight a c x)).const_mul (1 / a)), ?_⟩
  have hb : HasDerivAt (transportOuterY a c f fy gL gLy x)
      (transportOuterYY a c f fy fyy gLy gLyy x y) y := by
    convert ((hg y).2.mul_const (transportWeight a c x)).add
      (h2.const_mul (1 / a)) using 1
    · funext z
      unfold transportOuterY transportPrimitiveY transportPrimitive
      simp only [Pi.add_apply]
    · unfold transportOuterYY
      ring
  exact hb

theorem transportOuter_left {a c : ℝ} (f : ℝ → ℝ → ℝ) (gL : ℝ → ℝ) (_ha : 0 < a) (y : ℝ) :
    transportOuter a c f gL 0 y = gL y := by
  simp [transportOuter, transportPrimitive, transportWeight]

theorem transportOuter_transport {a c : ℝ} (f : ℝ → ℝ → ℝ) (gL : ℝ → ℝ)
    (ha : 0 < a) (x y : ℝ) :
    a * transportOuterX a c f gL x y + c * transportOuter a c f gL x y = f x y := by
  unfold transportOuterX transportOuter
  field_simp [ha.ne']
  ring

theorem transportOuter_periodic {a c : ℝ} {f : ℝ → ℝ → ℝ} {gL : ℝ → ℝ}
    (hf : ∀ x, Periodic (f x) (2 * π)) (hg : Periodic gL (2 * π)) (x : ℝ) :
    Periodic (transportOuter a c f gL x) (2 * π) := by
  intro y
  simp only [transportOuter, transportPrimitive]
  rw [hg y]
  have hi : (∫ s in (0 : ℝ)..x, Real.exp ((c / a) * s) * f s (y + 2 * π)) =
      ∫ s in (0 : ℝ)..x, Real.exp ((c / a) * s) * f s y := by
    apply intervalIntegral.integral_congr
    intro s _
    change Real.exp ((c / a) * s) * f s (y + 2 * π) = Real.exp ((c / a) * s) * f s y
    rw [hf s y]
  rw [hi]


/-- Smooth strong-advection data whose outer solution is constructed automatically
from the integrating-factor `transportOuter` family. -/
structure TransportData where
  f : ℝ → ℝ → ℝ
  fx : ℝ → ℝ → ℝ
  fy : ℝ → ℝ → ℝ
  fyy : ℝ → ℝ → ℝ
  gL : ℝ → ℝ
  gLy : ℝ → ℝ
  gLyy : ℝ → ℝ
  gR : ℝ → ℝ
  gRy : ℝ → ℝ
  gRyy : ℝ → ℝ
  normal : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivAt (fun z => f z y) (fx x y) x
  tangent : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y,
    HasDerivAt (f x) (fy x y) y ∧ HasDerivAt (fy x) (fyy x y) y
  left : ∀ y, HasDerivAt gL (gLy y) y ∧ HasDerivAt gLy (gLyy y) y
  right : ∀ y, HasDerivAt gR (gRy y) y ∧ HasDerivAt gRy (gRyy y) y
  a : ℝ
  c : ℝ
  ha : 0 < a
  hc : 0 < c
  continuousF : Continuous (fun p : ℝ × ℝ => f p.1 p.2)
  continuousFy : Continuous (fun p : ℝ × ℝ => fy p.1 p.2)
  continuousFyy : Continuous (fun p : ℝ × ℝ => fyy p.1 p.2)
  periodicF : ∀ x, Periodic (f x) (2 * π)
  periodicL : Periodic gL (2 * π)
  periodicR : Periodic gR (2 * π)
  B : ℝ
  hB : 0 ≤ B
  fB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |f x y| ≤ B
  fxB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |fx x y| ≤ B
  fyB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |fy x y| ≤ B
  fyyB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |fyy x y| ≤ B
  gLB : ∀ y, |gL y| ≤ B
  gLyyB : ∀ y, |gLyy y| ≤ B
  gRB : ∀ y, |gR y| ≤ B
  gRyyB : ∀ y, |gRyy y| ≤ B

/-- A priori uniform bound for `transportOuter` and its second derivatives in terms of `a, c, B`. -/
def transportBound (a c B : ℝ) : ℝ :=
  (2 + (c / a) ^ 2 + 1 / a + (c / a) / a + ((c / a) ^ 2 / a + 1 / a) * Real.exp (c / a)) * B

theorem transportBound_nonneg {a c B : ℝ} (ha : 0 < a) (hc : 0 < c) (hB : 0 ≤ B) :
    0 ≤ transportBound a c B := by
  unfold transportBound
  positivity

theorem transportWeight_le_one {a c x : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) :
    transportWeight a c x ≤ 1 := by
  unfold transportWeight
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc.le ha.le)) hx

theorem transportWeight_nonneg (a c x : ℝ) : 0 ≤ transportWeight a c x :=
  (Real.exp_pos _).le

theorem transportPrimitive_abs_le {a c B : ℝ} (ha : 0 < a) (hc : 0 < c) (hB : 0 ≤ B)
    {g : ℝ → ℝ → ℝ} (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (hgB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, |g s y| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    |transportPrimitive a c g x y| ≤ Real.exp (c / a) * B := by
  have hcont : Continuous (fun s => Real.exp ((c / a) * s) * g s y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg.comp (continuous_id.prodMk continuous_const))
  have hint : IntervalIntegrable (fun s => Real.exp ((c / a) * s) * g s y) MeasureTheory.volume 0 x :=
    hcont.intervalIntegrable _ _
  have hbd : ∀ s ∈ Ioc 0 x, ‖Real.exp ((c / a) * s) * g s y‖ ≤ Real.exp (c / a) * B := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp ((c / a) * s) ≤ Real.exp (c / a) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (div_nonneg hc.le ha.le) hs1.2)
    exact mul_le_mul hexp (hgB s hs1 y) (abs_nonneg _) (Real.exp_pos _).le
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := Real.exp (c / a) * B) fun s hs => by
      rw [uIoc_of_le hx.1] at hs
      exact hbd s hs
  rw [Real.norm_eq_abs] at hnorm
  calc
    |transportPrimitive a c g x y| ≤ Real.exp (c / a) * B * |x - 0| := hnorm
    _ ≤ Real.exp (c / a) * B * 1 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le hB)
      rw [sub_zero, abs_of_nonneg hx.1]
      exact hx.2
    _ = Real.exp (c / a) * B := mul_one _

/-- Construct `StrongData` directly from smooth forcing and boundary data via `transportOuter`. -/
def TransportData.toStrongData (D : TransportData) : StrongData where
  f := D.f
  u0 := transportOuter D.a D.c D.f D.gL
  u0x := transportOuterX D.a D.c D.f D.gL
  u0xx := transportOuterXX D.a D.c D.f D.fx D.gL
  u0y := transportOuterY D.a D.c D.f D.fy D.gL D.gLy
  u0yy := transportOuterYY D.a D.c D.f D.fy D.fyy D.gLy D.gLyy
  gL := D.gL
  gR := D.gR
  gRy := D.gRy
  gRyy := D.gRyy
  normal _ hx y := transportOuter_normal D.continuousF D.normal hx y
  tangent _ hx y := transportOuter_tangent D.continuousF D.continuousFy D.continuousFyy
    (fun s hs z => (D.tangent s hs z).1) (fun s hs z => (D.tangent s hs z).2)
    D.fyB D.fyyB D.left hx y
  right := D.right
  a := D.a
  c := D.c
  ha := D.ha
  hc := D.hc
  transport _ _ y := transportOuter_transport D.f D.gL D.ha _ y
  left y := transportOuter_left D.f D.gL D.ha y
  continuous := by
    have hgL : Continuous D.gL := continuous_iff_continuousAt.mpr fun y => (D.left y).1.continuousAt
    have hw : Continuous (fun p : ℝ × ℝ => transportWeight D.a D.c p.1) := by
      unfold transportWeight
      fun_prop
    have hp : Continuous (fun p : ℝ × ℝ => transportPrimitive D.a D.c D.f p.1 p.2) := by
      let F : ℝ × ℝ → ℝ → ℝ := fun p s => Real.exp ((D.c / D.a) * s) * D.f s p.2
      have hF_meas : ∀ p : ℝ × ℝ, AEStronglyMeasurable (F p) MeasureTheory.volume := fun p =>
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (D.continuousF.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      have hF_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => F q.1 q.2) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
          (D.continuousF.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      have h_int : Continuous (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.1, F p s) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (a₀ := 0) (f := F) hF_cont continuous_fst
      exact h_int
    exact ((hgL.comp continuous_snd).mul hw |>.add
      (continuous_const.mul (hw.mul hp))).continuousOn
  periodicU x := transportOuter_periodic D.periodicF D.periodicL x
  periodicR := D.periodicR
  M := transportBound D.a D.c D.B
  hM := transportBound_nonneg D.ha D.hc D.hB
  u0xxB x hx y := by
    have ha := D.ha
    have hc := D.hc
    have hB := D.hB
    have hw0 := transportWeight_nonneg D.a D.c x
    have hw1 := transportWeight_le_one D.ha D.hc hx.1
    have hp := transportPrimitive_abs_le D.ha D.hc D.hB D.continuousF D.fB hx y
    have ha0 : 0 ≤ 1 / D.a := by positivity
    have hca0 : 0 ≤ D.c / D.a := by positivity
    unfold transportOuterXX transportBound
    have h1 : |(D.c / D.a) ^ 2 * D.gL y * transportWeight D.a D.c x| ≤ (D.c / D.a) ^ 2 * D.B := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hw0]
      exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hw1).trans
        (mul_le_mul_of_nonneg_left (D.gLB y) (sq_nonneg _))
    have h2 : |(D.c / D.a) ^ 2 * transportWeight D.a D.c x *
        transportPrimitive D.a D.c D.f x y| ≤ (D.c / D.a) ^ 2 * (Real.exp (D.c / D.a) * D.B) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hw0]
      have hwt : (D.c / D.a) ^ 2 * transportWeight D.a D.c x ≤ (D.c / D.a) ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) hw1
      exact mul_le_mul hwt hp (abs_nonneg _) (sq_nonneg _)
    have h3 : |(D.c / D.a) * D.f x y| ≤ (D.c / D.a) * D.B := by
      rw [abs_mul, abs_of_nonneg hca0]
      exact mul_le_mul_of_nonneg_left (D.fB x hx y) hca0
    have h4 : |D.fx x y| ≤ D.B := D.fxB x hx y
    have h234 : |(D.c / D.a) ^ 2 * transportWeight D.a D.c x * transportPrimitive D.a D.c D.f x y -
        (D.c / D.a) * D.f x y + D.fx x y| ≤
        (D.c / D.a) ^ 2 * (Real.exp (D.c / D.a) * D.B) + (D.c / D.a) * D.B + D.B := by
      calc
        _ ≤ |(D.c / D.a) ^ 2 * transportWeight D.a D.c x * transportPrimitive D.a D.c D.f x y -
            (D.c / D.a) * D.f x y| + |D.fx x y| := abs_add_le _ _
        _ ≤ (|(D.c / D.a) ^ 2 * transportWeight D.a D.c x * transportPrimitive D.a D.c D.f x y| +
            |(D.c / D.a) * D.f x y|) + |D.fx x y| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add h2 h3) h4
    calc
      _ ≤ |(D.c / D.a) ^ 2 * D.gL y * transportWeight D.a D.c x| +
          |(1 / D.a) * ((D.c / D.a) ^ 2 * transportWeight D.a D.c x *
            transportPrimitive D.a D.c D.f x y - (D.c / D.a) * D.f x y + D.fx x y)| := abs_add_le _ _
      _ = |(D.c / D.a) ^ 2 * D.gL y * transportWeight D.a D.c x| +
          (1 / D.a) * |(D.c / D.a) ^ 2 * transportWeight D.a D.c x *
            transportPrimitive D.a D.c D.f x y - (D.c / D.a) * D.f x y + D.fx x y| := by
        rw [abs_mul (1 / D.a), abs_of_nonneg ha0]
      _ ≤ (D.c / D.a) ^ 2 * D.B +
          (1 / D.a) * ((D.c / D.a) ^ 2 * (Real.exp (D.c / D.a) * D.B) + (D.c / D.a) * D.B + D.B) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h234 ha0)
      _ ≤ _ := by
        have hexp0 : 0 ≤ Real.exp (D.c / D.a) := (Real.exp_pos _).le
        have hcoeff : (D.c / D.a) ^ 2 + (D.c / D.a) ^ 2 / D.a * Real.exp (D.c / D.a) +
            (D.c / D.a) / D.a + 1 / D.a ≤
            2 + (D.c / D.a) ^ 2 + 1 / D.a + (D.c / D.a) / D.a +
              ((D.c / D.a) ^ 2 / D.a + 1 / D.a) * Real.exp (D.c / D.a) := by
          have h1e : 0 ≤ (1 / D.a) * Real.exp (D.c / D.a) := mul_nonneg ha0 hexp0
          linarith
        calc
          _ = ((D.c / D.a) ^ 2 + (D.c / D.a) ^ 2 / D.a * Real.exp (D.c / D.a) +
              (D.c / D.a) / D.a + 1 / D.a) * D.B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hB
  u0yyB x hx y := by
    have ha := D.ha
    have hc := D.hc
    have hB := D.hB
    have hw0 := transportWeight_nonneg D.a D.c x
    have hw1 := transportWeight_le_one D.ha D.hc hx.1
    have hp := transportPrimitive_abs_le D.ha D.hc D.hB D.continuousFyy D.fyyB hx y
    have ha0 : 0 ≤ 1 / D.a := by positivity
    unfold transportOuterYY transportPrimitiveY transportBound
    have h1 : |D.gLyy y * transportWeight D.a D.c x| ≤ D.B := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw1).trans (D.gLyyB y)
    have h2 : |(1 / D.a) * (transportWeight D.a D.c x *
        transportPrimitive D.a D.c D.fyy x y)| ≤ (1 / D.a) * (Real.exp (D.c / D.a) * D.B) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans hp) ha0
    calc
      _ ≤ |D.gLyy y * transportWeight D.a D.c x| +
          |(1 / D.a) * (transportWeight D.a D.c x * transportPrimitive D.a D.c D.fyy x y)| :=
        abs_add_le _ _
      _ ≤ D.B + (1 / D.a) * (Real.exp (D.c / D.a) * D.B) := add_le_add h1 h2
      _ ≤ _ := by
        have hexp0 : 0 ≤ Real.exp (D.c / D.a) := (Real.exp_pos _).le
        have hca0 : 0 ≤ D.c / D.a := by positivity
        have hcoeff : 1 + (1 / D.a) * Real.exp (D.c / D.a) ≤
            2 + (D.c / D.a) ^ 2 + 1 / D.a + (D.c / D.a) / D.a +
              ((D.c / D.a) ^ 2 / D.a + 1 / D.a) * Real.exp (D.c / D.a) := by
          have t1 : 0 ≤ (D.c / D.a) ^ 2 := sq_nonneg _
          have t2 : 0 ≤ (D.c / D.a) / D.a := div_nonneg hca0 ha.le
          have t3 : 0 ≤ ((D.c / D.a) ^ 2 / D.a) * Real.exp (D.c / D.a) :=
            mul_nonneg (div_nonneg t1 ha.le) hexp0
          linarith
        calc
          _ = (1 + (1 / D.a) * Real.exp (D.c / D.a)) * D.B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hB
  mismatchB y := by
    have ha := D.ha
    have hc := D.hc
    have hB := D.hB
    have hx1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hw0 := transportWeight_nonneg D.a D.c 1
    have hw1 := transportWeight_le_one D.ha D.hc zero_le_one
    have hp := transportPrimitive_abs_le D.ha D.hc D.hB D.continuousF D.fB hx1 y
    have ha0 : 0 ≤ 1 / D.a := by positivity
    unfold transportOuter transportBound
    have h1 : |D.gL y * transportWeight D.a D.c 1| ≤ D.B := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw1).trans (D.gLB y)
    have h2 : |(1 / D.a) * (transportWeight D.a D.c 1 *
        transportPrimitive D.a D.c D.f 1 y)| ≤ (1 / D.a) * (Real.exp (D.c / D.a) * D.B) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans hp) ha0
    calc
      _ ≤ |D.gR y| + |D.gL y * transportWeight D.a D.c 1 +
          (1 / D.a) * (transportWeight D.a D.c 1 * transportPrimitive D.a D.c D.f 1 y)| :=
        abs_sub _ _
      _ ≤ |D.gR y| + (|D.gL y * transportWeight D.a D.c 1| +
          |(1 / D.a) * (transportWeight D.a D.c 1 * transportPrimitive D.a D.c D.f 1 y)|) :=
        add_le_add le_rfl (abs_add_le _ _)
      _ ≤ D.B + (D.B + (1 / D.a) * (Real.exp (D.c / D.a) * D.B)) :=
        add_le_add (D.gRB y) (add_le_add h1 h2)
      _ ≤ _ := by
        have hexp0 : 0 ≤ Real.exp (D.c / D.a) := (Real.exp_pos _).le
        have hca0 : 0 ≤ D.c / D.a := by positivity
        have hcoeff : 2 + (1 / D.a) * Real.exp (D.c / D.a) ≤
            2 + (D.c / D.a) ^ 2 + 1 / D.a + (D.c / D.a) / D.a +
              ((D.c / D.a) ^ 2 / D.a + 1 / D.a) * Real.exp (D.c / D.a) := by
          have t1 : 0 ≤ (D.c / D.a) ^ 2 := sq_nonneg _
          have t2 : 0 ≤ (D.c / D.a) / D.a := div_nonneg hca0 ha.le
          have t3 : 0 ≤ ((D.c / D.a) ^ 2 / D.a) * Real.exp (D.c / D.a) :=
            mul_nonneg (div_nonneg t1 ha.le) hexp0
          linarith
        calc
          _ = (2 + (1 / D.a) * Real.exp (D.c / D.a)) * D.B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hB
  mismatch2B y := by
    have ha := D.ha
    have hc := D.hc
    have hB := D.hB
    have hx1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hw0 := transportWeight_nonneg D.a D.c 1
    have hw1 := transportWeight_le_one D.ha D.hc zero_le_one
    have hp := transportPrimitive_abs_le D.ha D.hc D.hB D.continuousFyy D.fyyB hx1 y
    have ha0 : 0 ≤ 1 / D.a := by positivity
    unfold transportOuterYY transportPrimitiveY transportBound
    have h1 : |D.gLyy y * transportWeight D.a D.c 1| ≤ D.B := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw1).trans (D.gLyyB y)
    have h2 : |(1 / D.a) * (transportWeight D.a D.c 1 *
        transportPrimitive D.a D.c D.fyy 1 y)| ≤ (1 / D.a) * (Real.exp (D.c / D.a) * D.B) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans hp) ha0
    calc
      _ ≤ |D.gRyy y| + |D.gLyy y * transportWeight D.a D.c 1 +
          (1 / D.a) * (transportWeight D.a D.c 1 * transportPrimitive D.a D.c D.fyy 1 y)| :=
        abs_sub _ _
      _ ≤ |D.gRyy y| + (|D.gLyy y * transportWeight D.a D.c 1| +
          |(1 / D.a) * (transportWeight D.a D.c 1 * transportPrimitive D.a D.c D.fyy 1 y)|) :=
        add_le_add le_rfl (abs_add_le _ _)
      _ ≤ D.B + (D.B + (1 / D.a) * (Real.exp (D.c / D.a) * D.B)) :=
        add_le_add (D.gRyyB y) (add_le_add h1 h2)
      _ ≤ _ := by
        have hexp0 : 0 ≤ Real.exp (D.c / D.a) := (Real.exp_pos _).le
        have hca0 : 0 ≤ D.c / D.a := by positivity
        have hcoeff : 2 + (1 / D.a) * Real.exp (D.c / D.a) ≤
            2 + (D.c / D.a) ^ 2 + 1 / D.a + (D.c / D.a) / D.a +
              ((D.c / D.a) ^ 2 / D.a + 1 / D.a) * Real.exp (D.c / D.a) := by
          have t1 : 0 ≤ (D.c / D.a) ^ 2 := sq_nonneg _
          have t2 : 0 ≤ (D.c / D.a) / D.a := div_nonneg hca0 ha.le
          have t3 : 0 ≤ ((D.c / D.a) ^ 2 / D.a) * Real.exp (D.c / D.a) :=
            mul_nonneg (div_nonneg t1 ha.le) hexp0
          linarith
        calc
          _ = (2 + (1 / D.a) * Real.exp (D.c / D.a)) * D.B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hB

/-- Single-entry strong-advection theorem for `TransportData`, using `transportOuter`
automatically as the outer profile. -/
theorem transport_strong_allPositive (D : TransportData) (P Q : PolyDecay)
    (data : Recovers P.raw Q.raw D.f D.gL D.gR) :
    ∃ K : ℝ, K = strongM0 D.toStrongData + strongM1 D.toStrongData ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (strongProblem he D.a D.c D.f) (StripSeries.edge D.gL)
          (StripSeries.edge D.gR) (pairJet P.raw Q.raw (a := D.a) (Real.sqrt_pos.mpr he) D.hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (strongProblem he D.a D.c D.f) (StripSeries.edge D.gL)
            (StripSeries.edge D.gR) J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y,
              combine P.raw Q.raw (Real.sqrt ε) D.a D.c (Real.sqrt_pos.mpr he) D.hc x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine P.raw Q.raw (Real.sqrt ε) D.a D.c (Real.sqrt_pos.mpr he) D.hc x y -
            strongComposite D.toStrongData ε x y| ≤ K * ε) :=
  strong_allPositive D.toStrongData P Q data

end
end M6a2D.AdvectiveStrip
