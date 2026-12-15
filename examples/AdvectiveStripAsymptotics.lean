/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework

/-! # Polynomial-Decay and Advective Periodic-Strip Examples -/

set_option autoImplicit false

namespace AdvectiveStripAsymptoticsExample

noncomputable section

section PolyExamples

open M6a2D M6a2D.StripSeries M6a2D.StripPoly Set Function Real Filter
open scoped Topology

/-- Smoothness and uniform-bound certificate for the original public benchmark. -/
def originalComposite : CompositeData where
  f := StripAsymptotics.f
  fx := fun x y => cos y / (2 - x * cos y) ^ 2
  fxx := StripAsymptotics.fxx
  fy := StripAsymptotics.fy
  fyy := StripAsymptotics.fyy
  gL := StripAsymptotics.g
  gLy := StripAsymptotics.fy 1
  gLyy := StripAsymptotics.fyy 1
  gR := fun _ => 0
  gRy := fun _ => 0
  gRyy := fun _ => 0
  normal := fun x hx y => StripAsymptotics.dxF hx y
  tangent := fun x hx y => StripAsymptotics.dyF hx y
  left := by
    intro y
    have h := StripAsymptotics.dyF (x := 1) ⟨zero_le_one, le_rfl⟩ y
    change HasDerivAt StripAsymptotics.g (StripAsymptotics.fy 1 y) y ∧
      HasDerivAt (StripAsymptotics.fy 1) (StripAsymptotics.fyy 1 y) y
    rw [show StripAsymptotics.g = StripAsymptotics.f 1 by
      funext z; simp [StripAsymptotics.g, StripAsymptotics.f]]
    exact h
  right := fun y => ⟨hasDerivAt_const y 0, hasDerivAt_const y 0⟩
  continuous := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hz : 2 - p.1 * cos p.2 ≠ 0 := by linarith [StripAsymptotics.denom hp.1 p.2]
    simp only [StripAsymptotics.f]
    fun_prop (disch := assumption)
  periodicF := by intro x y; simp [StripAsymptotics.f]
  periodicL := by intro y; simp [StripAsymptotics.g]
  periodicR := by intro y; rfl
  M := 3
  hM := by norm_num
  fB := fun x hx y => (StripAsymptotics.dataBounds hx y).1.trans (by norm_num)
  fxxB := fun x hx y => (StripAsymptotics.dataBounds hx y).2.1.trans (by norm_num)
  fyyB := fun x hx y => (StripAsymptotics.dataBounds hx y).2.2
  gLB := by
    intro y
    simpa only [StripAsymptotics.g, StripAsymptotics.f, one_mul] using
      (StripAsymptotics.dataBounds (x := 1) ⟨zero_le_one, le_rfl⟩ y).1.trans (by norm_num)
  gRB := by intro y; norm_num
  gLyyB := by intro y; exact StripAsymptotics.dataBounds ⟨zero_le_one, le_rfl⟩ y |>.2.2
  gRyyB := by intro y; norm_num

/-- Regression 1: the original benchmark is an unconditional instance of the general theorem. -/
theorem original_regression {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, K = errorConstant originalComposite c ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (problem he c StripAsymptotics.f)
          (edge StripAsymptotics.g) (edge (fun _ => 0))
          (pairJet StripAsymptotics.cosineData silent he hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (problem he c StripAsymptotics.f)
            (edge StripAsymptotics.g) (edge (fun _ => 0)) J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y,
              combine StripAsymptotics.cosineData silent ε c x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine StripAsymptotics.cosineData silent ε c x y - composite originalComposite ε c x y| ≤
            K * ε ^ 2) :=
  general_allPositive originalComposite StripAsymptotics.cosineData silent
    StripAsymptotics.cosineRecovers hc

/-- The exact second forcing: the original benchmark plus the nonzero `k = 2` sine channel. -/
def secondF (x y : ℝ) : ℝ := StripAsymptotics.f x y + x * (1 - x) * sin (2 * y)
/-- First normal derivative of `secondF`. -/
def secondFX (x y : ℝ) : ℝ := cos y / (2 - x * cos y) ^ 2 + (1 - 2 * x) * sin (2 * y)
/-- Second normal derivative of `secondF`. -/
def secondFXX (x y : ℝ) : ℝ := StripAsymptotics.fxx x y - 2 * sin (2 * y)
/-- First tangential derivative of `secondF`. -/
def secondFY (x y : ℝ) : ℝ := StripAsymptotics.fy x y + 2 * (x * (1 - x)) * cos (2 * y)
/-- Second tangential derivative of `secondF`. -/
def secondFYY (x y : ℝ) : ℝ := StripAsymptotics.fyy x y - 4 * (x * (1 - x)) * sin (2 * y)

theorem second_normal {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => secondF z y) (secondFX x y) x ∧
      HasDerivAt (fun z => secondFX z y) (secondFXX x y) x := by
  obtain ⟨hf, hf'⟩ := StripAsymptotics.dxF hx y
  have h : HasDerivAt (fun z : ℝ => z * (1 - z) * sin (2 * y)) ((1 - 2 * x) * sin (2 * y)) x := by
    exact (((hasDerivAt_id' x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id' x))).mul_const
      (sin (2 * y))).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have h' : HasDerivAt (fun z : ℝ => (1 - 2 * z) * sin (2 * y)) (-2 * sin (2 * y)) x := by
    exact (((hasDerivAt_const x 1).sub ((hasDerivAt_const x 2).mul (hasDerivAt_id' x))).mul_const
      (sin (2 * y))).congr_deriv (by ring)
  constructor
  · apply (hf.add h).congr_of_eventuallyEq
    filter_upwards with z
    rfl
  · apply ((hf'.add h').congr_deriv (by unfold secondFXX StripAsymptotics.fxx; ring)).congr_of_eventuallyEq
    filter_upwards with z
    rfl

theorem second_tangent {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (secondF x) (secondFY x y) y ∧
      HasDerivAt (secondFY x) (secondFYY x y) y := by
  obtain ⟨hf, hf'⟩ := StripAsymptotics.dyF hx y
  have h : HasDerivAt (fun z : ℝ => x * (1 - x) * sin (2 * z))
      (2 * (x * (1 - x)) * cos (2 * y)) y := by
    exact ((hasDerivAt_const y (x * (1 - x))).mul
      (((hasDerivAt_const y 2).mul (hasDerivAt_id' y)).sin)).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
  have h' : HasDerivAt (fun z : ℝ => 2 * (x * (1 - x)) * cos (2 * z))
      (-4 * (x * (1 - x)) * sin (2 * y)) y := by
    exact ((hasDerivAt_const y (2 * (x * (1 - x)))).mul
      (((hasDerivAt_const y 2).mul (hasDerivAt_id' y)).cos)).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
  constructor
  · apply (hf.add h).congr_of_eventuallyEq
    filter_upwards with z
    rfl
  · apply ((hf'.add h').congr_deriv (by unfold secondFYY; ring)).congr_of_eventuallyEq
    filter_upwards with z
    rfl

theorem second_poly_abs {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |x * (1 - x)| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
  exact (mul_le_of_le_one_right hx.1 (sub_le_self 1 hx.1)).trans hx.2

/-- Smoothness and uniform-bound certificate for the unmodified second data set. -/
def secondComposite : CompositeData where
  f := secondF
  fx := secondFX
  fxx := secondFXX
  fy := secondFY
  fyy := secondFYY
  gL := StripAsymptotics.g
  gLy := StripAsymptotics.fy 1
  gLyy := StripAsymptotics.fyy 1
  gR := sin
  gRy := cos
  gRyy := fun y => -sin y
  normal := fun _ hx y => second_normal hx y
  tangent := fun _ hx y => second_tangent hx y
  left := originalComposite.left
  right := by intro y; exact ⟨Real.hasDerivAt_sin y, by simpa using Real.hasDerivAt_cos y⟩
  continuous := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hz : 2 - p.1 * cos p.2 ≠ 0 := by linarith [StripAsymptotics.denom hp.1 p.2]
    simp only [secondF, StripAsymptotics.f]
    fun_prop (disch := assumption)
  periodicF := by
    intro x y
    simp only [secondF, StripAsymptotics.f, mul_add]
    rw [Real.cos_add_two_pi, show 2 * y + 2 * (2 * π) = (2 * y + 2 * π) + 2 * π by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  periodicL := originalComposite.periodicL
  periodicR := by intro y; exact Real.sin_add_two_pi y
  M := 7
  hM := by norm_num
  fB := by
    intro x hx y
    have h : |x * (1 - x) * sin (2 * y)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (second_poly_abs hx)
    exact (abs_add_le _ _).trans (((add_le_add (StripAsymptotics.dataBounds hx y).1 h)).trans
      (by norm_num : (1 : ℝ) + 1 ≤ 7))
  fxxB := by
    intro x hx y
    have h : |(2 : ℝ) * sin (2 * y)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)
    exact (abs_sub _ _).trans ((add_le_add (StripAsymptotics.dataBounds hx y).2.1 h).trans
      (by norm_num : (2 : ℝ) + 2 ≤ 7))
  fyyB := by
    intro x hx y
    have h : |(4 : ℝ) * (x * (1 - x)) * sin (2 * y)| ≤ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc
        4 * |x * (1 - x)| * |sin (2 * y)| ≤ 4 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (second_poly_abs hx) (by norm_num))
            (abs_sin_le_one _) (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    exact (abs_sub _ _).trans ((add_le_add (StripAsymptotics.dataBounds hx y).2.2 h).trans
      (by norm_num : (3 : ℝ) + 4 ≤ 7))
  gLB := by intro y; exact (originalComposite.gLB y).trans (by norm_num : (3 : ℝ) ≤ 7)
  gRB := by intro y; exact (abs_sin_le_one y).trans (by norm_num : (1 : ℝ) ≤ 7)
  gLyyB := by intro y; exact (originalComposite.gLyyB y).trans (by norm_num : (3 : ℝ) ≤ 7)
  gRyyB := by intro y; rw [abs_neg]; exact (abs_sin_le_one y).trans (by norm_num : (1 : ℝ) ≤ 7)

/-- Cosine channel shared by both regressions. -/
def secondCosine : Raw := StripAsymptotics.cosineData

/-- Original second sine channel: source `x(1-x)` at mode two and right trace one at mode one. -/
def secondSine : Raw where
  src := fun k x => if k = 2 then x * (1 - x) else 0
  l := fun _ => 0
  r := fun k => if k = 1 then 1 else 0
  T := fun k => if k = 2 then 1 else 0
  B := fun k => if k = 1 then 1 else 0
  cont := fun k => by by_cases h : k = 2 <;> simp only [h, ↓reduceIte] <;> fun_prop
  srcB := fun k x hx => by
    by_cases h : k = 2
    · simp only [h, ↓reduceIte]
      exact second_poly_abs hx
    · simp [h]
  leftB := fun k => by split <;> norm_num
  rightB := fun k => by split <;> norm_num
  srcSum := (hasSum_ite_eq (2 : ℕ) (1 : ℝ)).summable
  traceSum := summable_of_ne_finset_zero (s := {1}) fun k hk => by simp at hk; simp [hk]

/-- Exact Fourier recovery for the second data set, including both nonzero sine channels. -/
theorem secondRecovers : Recovers secondCosine secondSine secondF StripAsymptotics.g sin := by
  refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
  · have m := hasSum_single (f := fun k : ℕ => secondSine.src k x * sin (k * y)) 2
      (fun k hk => by simp [secondSine, hk])
    simpa [secondCosine, secondSine, secondF, StripAsymptotics.f,
      StripAsymptotics.cosineData] using (StripAsymptotics.recover hx y).add m
  · simpa [secondCosine, secondSine, StripAsymptotics.cosineData] using StripAsymptotics.leftData y
  · have m := hasSum_single (f := fun k : ℕ => secondSine.r k * sin (k * y)) 1
      (fun k hk => by simp [secondSine, hk])
    simpa [secondCosine, secondSine, StripAsymptotics.cosineData] using m

/-- Regression 2: existence, uniqueness, and the uniform `O(ε²)` estimate. -/
theorem second_regression {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, K = errorConstant secondComposite c ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (problem he c secondF) (edge StripAsymptotics.g) (edge sin)
          (pairJet secondCosine secondSine he hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (problem he c secondF) (edge StripAsymptotics.g) (edge sin) J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y, combine secondCosine secondSine ε c x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine secondCosine secondSine ε c x y - composite secondComposite ε c x y| ≤ K * ε ^ 2) :=
  general_allPositive secondComposite secondCosine secondSine secondRecovers hc

/-- Absolute cosine-series domination by the absolutely summable coefficient series. -/
theorem abs_tsum_cos_le_tsum_abs (a : ℕ → ℝ) (ha : Summable a) (y : ℝ) :
    |∑' k : ℕ, a k * cos (k * y)| ≤ ∑' k : ℕ, |a k| := by
  have hnorm : Summable fun k : ℕ => ‖a k * cos (k * y)‖ := by
    refine Summable.of_norm_bounded ha.abs fun k => ?_
    simp only [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (Summable.tsum_le_tsum (fun k => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) hnorm ha.abs)

/-- Quartic coefficients on all positive modes, with zero DC coefficient. -/
def quarticCoeff (k : ℕ) : ℝ := if k = 0 then 0 else 1 / (k : ℝ) ^ 4

theorem quarticCoeff_nonneg (k : ℕ) : 0 ≤ quarticCoeff k := by
  unfold quarticCoeff
  split <;> positivity

theorem quarticCoeff_summable : Summable quarticCoeff := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < 4 by norm_num)
  convert h using 1
  ext k
  by_cases hk : k = 0 <;> simp [quarticCoeff, hk]

theorem quarticCoeff_first_summable : Summable fun k : ℕ => |quarticCoeff k * k| := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < 3 by norm_num)
  convert h using 1
  ext k
  by_cases hk : k = 0
  · simp [hk]
  · have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    simp only [quarticCoeff, hk, ↓reduceIte]
    rw [abs_of_nonneg (by positivity)]
    field_simp

theorem quarticCoeff_second_summable : Summable fun k : ℕ => |quarticCoeff k * k * k| := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
  convert h using 1
  ext k
  by_cases hk : k = 0
  · simp [hk]
  · have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    simp only [quarticCoeff, hk, ↓reduceIte]
    rw [abs_of_nonneg (by positivity)]
    field_simp

/-- Left boundary function with genuinely infinite quartic cosine support. -/
def quarticLeft (y : ℝ) : ℝ := ∑' k : ℕ, quarticCoeff k * cos (k * y)
/-- Its actual first derivative, obtained by the public termwise differentiation theorem. -/
def quarticLeftY (y : ℝ) : ℝ := ∑' k : ℕ, quarticCoeff k * (-sin (k * y) * k)
/-- Its actual second derivative, with the full modal `k²` weight. -/
def quarticLeftYY (y : ℝ) : ℝ := ∑' k : ℕ, -(k : ℝ) ^ 2 * quarticCoeff k * cos (k * y)

theorem quarticLeft_normal (y : ℝ) :
    HasDerivAt quarticLeft (quarticLeftY y) y ∧
      HasDerivAt quarticLeftY (quarticLeftYY y) y := by
  exact ⟨StripSeries.dyCos quarticCoeff quarticCoeff_summable quarticCoeff_first_summable y,
    StripSeries.dyy quarticCoeff quarticCoeff_second_summable y⟩

theorem quarticLeft_periodic : Periodic quarticLeft (2 * π) := by
  intro y
  exact tsum_congr fun k => by rw [mul_add, cos_add_nat_mul_two_pi]

/-- A finite, nonnegative common bound for the quartic trace and its second derivative. -/
def quarticMass : ℝ := ∑' k : ℕ, (1 + (k : ℝ) ^ 2) * quarticCoeff k

theorem quarticMass_summable : Summable fun k : ℕ => (1 + (k : ℝ) ^ 2) * quarticCoeff k := by
  have h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * quarticCoeff k := by
    convert quarticCoeff_second_summable using 1
    ext k
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (quarticCoeff_nonneg k) (Nat.cast_nonneg k))
      (Nat.cast_nonneg k))]
    ring
  exact (quarticCoeff_summable.add h2).congr fun k => by ring

theorem quarticMass_nonneg : 0 ≤ quarticMass :=
  tsum_nonneg fun k => mul_nonneg (by positivity) (quarticCoeff_nonneg k)

theorem quarticLeft_bound (y : ℝ) : |quarticLeft y| ≤ quarticMass := by
  calc
    |quarticLeft y| ≤ ∑' k : ℕ, |quarticCoeff k| := abs_tsum_cos_le_tsum_abs _ quarticCoeff_summable y
    _ = ∑' k : ℕ, quarticCoeff k := tsum_congr fun k => abs_of_nonneg (quarticCoeff_nonneg k)
    _ ≤ quarticMass := Summable.tsum_le_tsum (fun k => by
      have h := quarticCoeff_nonneg k
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg (sq_nonneg (k : ℝ)) (quarticCoeff_nonneg k)])
      quarticCoeff_summable quarticMass_summable

theorem quarticLeftYY_bound (y : ℝ) : |quarticLeftYY y| ≤ quarticMass := by
  have h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * quarticCoeff k := by
    have h := quarticMass_summable.sub quarticCoeff_summable
    exact h.congr fun k => by ring
  calc
    |quarticLeftYY y| = |∑' k : ℕ, (-(k : ℝ) ^ 2 * quarticCoeff k) * cos (k * y)| := rfl
    _ ≤ ∑' k : ℕ, |-(k : ℝ) ^ 2 * quarticCoeff k| := by
      apply abs_tsum_cos_le_tsum_abs
      exact h2.neg.congr fun k => by ring
    _ = ∑' k : ℕ, (k : ℝ) ^ 2 * quarticCoeff k := tsum_congr fun k => by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (quarticCoeff_nonneg k)]
    _ ≤ quarticMass := Summable.tsum_le_tsum (fun k => by
      have h := quarticCoeff_nonneg k
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg (sq_nonneg (k : ℝ)) (quarticCoeff_nonneg k)])
      h2 quarticMass_summable

/-- Composite-data certificate for the zero-source, zero-right-trace quartic example. -/
def quarticComposite : CompositeData where
  f := fun _ _ => 0
  fx := fun _ _ => 0
  fxx := fun _ _ => 0
  fy := fun _ _ => 0
  fyy := fun _ _ => 0
  gL := quarticLeft
  gLy := quarticLeftY
  gLyy := quarticLeftYY
  gR := fun _ => 0
  gRy := fun _ => 0
  gRyy := fun _ => 0
  normal := by intro x hx y; exact ⟨hasDerivAt_const x 0, hasDerivAt_const x 0⟩
  tangent := by intro x hx y; exact ⟨hasDerivAt_const y 0, hasDerivAt_const y 0⟩
  left := quarticLeft_normal
  right := fun y => ⟨hasDerivAt_const y 0, hasDerivAt_const y 0⟩
  continuous := continuousOn_const
  periodicF := by intro x y; rfl
  periodicL := quarticLeft_periodic
  periodicR := by intro y; rfl
  M := quarticMass
  hM := quarticMass_nonneg
  fB := by intro x hx y; simpa using quarticMass_nonneg
  fxxB := by intro x hx y; simpa using quarticMass_nonneg
  fyyB := by intro x hx y; simpa using quarticMass_nonneg
  gLB := quarticLeft_bound
  gRB := by intro y; simpa using quarticMass_nonneg
  gLyyB := quarticLeftYY_bound
  gRyyB := by intro y; simpa using quarticMass_nonneg

/-- The quartic coefficients satisfy the shifted polynomial bound with exponent four. -/
theorem quarticCoeff_shifted_bound (k : ℕ) :
    |quarticCoeff k| ≤ 16 / ((k : ℝ) + 1) ^ (4 : ℝ) := by
  by_cases hk : k = 0
  · subst k
    norm_num [quarticCoeff]
  · have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hkge : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hk1 : (k : ℝ) + 1 ≤ 2 * k := by linarith
    have hpow := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) + 1 by positivity) hk1 4
    simp only [quarticCoeff, hk, ↓reduceIte]
    rw [abs_of_nonneg (by positivity)]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (pow_pos hkpos 4) (pow_pos (by positivity : 0 < (k : ℝ) + 1) 4)]
    nlinarith

/-- Polynomial input for the quartic example; no geometric summability envelope is used. -/
def quarticPoly : PolyDecay where
  src := fun _ _ => 0
  l := quarticCoeff
  r := fun _ => 0
  p := 4
  M := 16
  hp := by norm_num
  hM := by norm_num
  cont := fun _ => continuousOn_const
  srcB := by intro k x hx; simp; positivity
  leftB := quarticCoeff_shifted_bound
  rightB := by intro k; simp; positivity

/-- The silent polynomial channel. -/
def quarticSilent : PolyDecay where
  src := fun _ _ => 0
  l := fun _ => 0
  r := fun _ => 0
  p := 4
  M := 0
  hp := by norm_num
  hM := by norm_num
  cont := fun _ => continuousOn_const
  srcB := by intro k x hx; simp
  leftB := by intro k; simp
  rightB := by intro k; simp

theorem quartic_cos_summable (y : ℝ) : Summable fun k : ℕ => quarticCoeff k * cos (k * y) :=
  Summable.of_norm_bounded quarticCoeff_summable fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quarticCoeff_nonneg k)]
    exact mul_le_of_le_one_right (quarticCoeff_nonneg k) (abs_cos_le_one _)

/-- Fourier recovery for the quartic problem. -/
theorem quarticRecovers : Recovers quarticPoly.raw quarticSilent.raw (fun _ _ => 0) quarticLeft (fun _ => 0) := by
  refine ⟨by intro x hx y; simp [PolyDecay.raw, quarticPoly, quarticSilent],
    fun y => ?_, by intro y; simp [PolyDecay.raw, quarticPoly, quarticSilent]⟩
  simpa [quarticPoly, quarticSilent, PolyDecay.raw, quarticLeft] using (quartic_cos_summable y).hasSum

/-- No geometric envelope with `r ∈ [0, 1)` dominates the quartic coefficients. -/
theorem quartic_not_geometric :
    ¬ ∃ M : ℝ, 0 < M ∧ ∃ r : ℝ, r ∈ Ico (0 : ℝ) 1 ∧
      ∀ k, |quarticCoeff k| ≤ M * r ^ k := by
  rintro ⟨M, _, r, hr, hbound⟩
  have hgeo : Summable fun k : ℕ => (k : ℝ) ^ 3 * (M * r ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 3
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hr.1]; exact hr.2)
    exact (h.mul_left M).congr fun k => by ring
  have hweighted : Summable fun k : ℕ => (k : ℝ) ^ 3 * quarticCoeff k := by
    refine Summable.of_norm_bounded hgeo fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (quarticCoeff_nonneg k))]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound k)) (by positivity)
  have harmonic : Summable fun k : ℕ => 1 / (k : ℝ) := by
    convert hweighted using 1
    ext k
    by_cases hk : k = 0
    · simp [hk]
    · have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp only [quarticCoeff, hk, ↓reduceIte]
      field_simp
  exact Real.not_summable_one_div_natCast harmonic

/-- The quartic non-geometric problem is a direct instance of the `p > 3` main theorem. -/
theorem quartic_regression {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, K = errorConstant quarticComposite c ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (problem he c (fun _ _ => 0)) (edge quarticLeft) (edge (fun _ => 0))
          (pairJet quarticPoly.raw quarticSilent.raw he hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (problem he c (fun _ _ => 0)) (edge quarticLeft) (edge (fun _ => 0)) J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y,
              combine quarticPoly.raw quarticSilent.raw ε c x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine quarticPoly.raw quarticSilent.raw ε c x y - composite quarticComposite ε c x y| ≤
            K * ε ^ 2) :=
  poly_allPositive quarticComposite quarticPoly quarticSilent quarticRecovers hc

/-- `p = 3` is excluded by the present `k²`-weighted second-derivative summability gate. -/
theorem p3_threshold_not_summable :
    ¬ Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ (-3 : ℝ)) := by
  have heq : (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ (-3 : ℝ)) =
      fun k : ℕ => 1 / ((k : ℝ) + 1) := by
    funext k
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    field_simp
  rw [heq]
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).1
  simpa using h

/-- The second data cannot be recovered with the old zero right boundary. -/
theorem second_reject_zero_right :
    ¬ Recovers secondCosine secondSine secondF StripAsymptotics.g (fun _ => 0) := by
  intro h
  have t := (secondRecovers.2.2 (π / 2)).unique (h.2.2 (π / 2))
  norm_num at t

/-- The assembled true second solution satisfies the wrong zero-right problem nowhere:
already its actual right trace at `(1, π/2)` is one, not zero. -/
theorem second_wrong_right_solution {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ¬ StripEllipticSolution (problem he c secondF) (edge StripAsymptotics.g) (edge (fun _ => 0))
      (pairJet secondCosine secondSine he hc) := by
  intro bad
  have hz : combine secondCosine secondSine ε c 1 (π / 2) = 0 := by
    simpa [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalRight, unitStrip] using bad.right (π / 2)
  have ht := (StripSeries.traceValues he hc secondRecovers (π / 2)).2
  rw [sin_pi_div_two] at ht
  exact one_ne_zero (ht.symm.trans hz)

/-- At `c = 1`, `y = π/2`, the right layer is nonzero at `x = 1` (where its exponential is one). -/
theorem second_right_layer_nonzero (ε : ℝ) :
    layerB secondComposite 1 (π / 2) * StripAsymptotics.E ε 1 (1 - 1) ≠ 0 := by
  norm_num [layerB, secondComposite, secondF, StripAsymptotics.f, StripAsymptotics.E]

end PolyExamples

section AdvectiveExamples

open M6a2D M6a2D.AdvectiveStrip Set Function Real Filter
open M6a2D.StripPoly (PolyDecay summable_shifted_rpow)
open M6a2D.StripSeries (Recovers unitStrip)
open scoped Topology

/-- The non-geometric `p=4` boundary coefficients. -/
def polyCoeff (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (4 : ℝ)
def polyCos (y : ℝ) : ℝ := ∑' k : ℕ, polyCoeff k * Real.cos (k * y)
def polyCosY (y : ℝ) : ℝ := ∑' k : ℕ, polyCoeff k * (-Real.sin (k * y) * k)
def polyCosYY (y : ℝ) : ℝ := ∑' k : ℕ, -(k : ℝ) ^ 2 * polyCoeff k * Real.cos (k * y)

theorem summable_poly0 : Summable polyCoeff := summable_shifted_rpow (by norm_num)

theorem summable_poly1 : Summable (fun k : ℕ => |polyCoeff k * k|) := by
  have H := summable_shifted_rpow (p := (3 : ℝ)) (by norm_num)
  refine Summable.of_norm_bounded H fun k => ?_
  have hc : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (Nat.cast_nonneg k))]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  unfold polyCoeff
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k))]
  simp only [div_mul_eq_mul_div, one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    (k : ℝ) * ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hk.le 3)
    _ = 1 * ((k : ℝ) + 1) ^ 4 := by ring

theorem summable_poly2 : Summable (fun k : ℕ => |polyCoeff k * k * k|) := by
  have H := summable_shifted_rpow (p := (2 : ℝ)) (by norm_num)
  refine Summable.of_norm_bounded H fun k => ?_
  have hc : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg k))
    (Nat.cast_nonneg k))]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  unfold polyCoeff
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k)) (Nat.cast_nonneg k))]
  simp only [div_mul_eq_mul_div, one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    (k : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ^ 2 ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]) (pow_nonneg hk.le 2)
    _ = 1 * ((k : ℝ) + 1) ^ 4 := by ring

theorem polyCos_normal (y : ℝ) : HasDerivAt polyCos (polyCosY y) y :=
  StripSeries.dyCos polyCoeff summable_poly0 summable_poly1 y

theorem polyCos_second (y : ℝ) : HasDerivAt polyCosY (polyCosYY y) y :=
  StripSeries.dyy polyCoeff summable_poly2 y

theorem tsum_abs_le_of_bounded {z w : ℕ → ℝ} (hw : Summable w)
    (hz : ∀ k, |z k| ≤ w k) : |∑' k : ℕ, z k| ≤ ∑' k : ℕ, w k := by
  have hnorm : Summable (fun k : ℕ => ‖z k‖) :=
    Summable.of_norm_bounded hw fun k => by simpa only [Real.norm_eq_abs, abs_abs] using hz k
  have H := norm_tsum_le_tsum_norm hnorm
  rw [Real.norm_eq_abs] at H
  exact H.trans (Summable.tsum_le_tsum hz hnorm hw)

theorem polyCos_bound (y : ℝ) : |polyCos y| ≤ ∑' k : ℕ, polyCoeff k := by
  apply tsum_abs_le_of_bounded summable_poly0
  intro k
  have hpos : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  have hc : 0 < polyCoeff k := by unfold polyCoeff; positivity
  rw [abs_mul, abs_of_pos hc]
  exact mul_le_of_le_one_right hpos (abs_cos_le_one (k * y))

theorem polyCosYY_bound (y : ℝ) :
    |polyCosYY y| ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k := by
  let w := fun k : ℕ => (k : ℝ) ^ 2 * polyCoeff k
  have hw : Summable w := by
    have H := summable_poly2
    refine H.congr fun k => ?_
    have hc : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
    have hk : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    dsimp [w]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg k)) (Nat.cast_nonneg k))]
    ring
  apply tsum_abs_le_of_bounded hw
  intro k
  have hpos : 0 ≤ w k := by
    dsimp [w]
    exact mul_nonneg (sq_nonneg _) (by unfold polyCoeff; positivity)
  have hc : 0 < polyCoeff k := by unfold polyCoeff; positivity
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos hc]
  exact mul_le_of_le_one_right hpos (abs_cos_le_one (k * y))

theorem hasSum_single_cos (n : ℕ) (y : ℝ) :
    HasSum (fun k : ℕ => if k = n then (1 : ℝ) * Real.cos (k * y) else 0) (Real.cos (n * y)) := by
  convert hasSum_ite_eq n (Real.cos (n * y)) using 1
  funext k
  by_cases hk : k = n
  · subst k
    simp
  · simp [hk]

theorem hasSum_single_sin (n : ℕ) (y : ℝ) :
    HasSum (fun k : ℕ => if k = n then (1 : ℝ) * Real.sin (k * y) else 0) (Real.sin (n * y)) := by
  convert hasSum_ite_eq n (Real.sin (n * y)) using 1
  funext k
  by_cases hk : k = n
  · subst k
    simp
  · simp [hk]

theorem summable_polyCos (y : ℝ) : Summable (fun k : ℕ => polyCoeff k * Real.cos (k * y)) := by
  apply Summable.of_norm_bounded summable_poly0
  intro k
  have hpos : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  have hc : 0 < polyCoeff k := by unfold polyCoeff; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  exact mul_le_of_le_one_right hpos (abs_cos_le_one (k * y))

/-- Cosine channel for the balanced example. -/
def balancedC : PolyDecay where
  src k := if k = 1 then (fun _ => (1 : ℝ)) else (fun _ => 0)
  l := polyCoeff
  r := fun _ => 0
  p := 4
  M := 16
  hp := by norm_num
  hM := by norm_num
  cont k := by split <;> fun_prop
  srcB k x hx := by
    by_cases hk : k = 1
    · subst k
      norm_num [polyCoeff, Real.rpow_natCast]
    · simp [hk]
      positivity
  leftB k := by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [polyCoeff, abs_of_pos (by positivity : 0 < 1 / ((k : ℝ) + 1) ^ (4 : ℝ))]
    exact div_le_div_of_nonneg_right (by norm_num) (Real.rpow_nonneg hk.le _)
  rightB k := by simp; positivity

/-- Sine channel for the balanced example. -/
def balancedN : PolyDecay where
  src := fun _ _ => 0
  l := fun _ => 0
  r k := if k = 1 then (1 : ℝ) else 0
  p := 4
  M := 16
  hp := by norm_num
  hM := by norm_num
  cont k := continuousOn_const
  srcB k x hx := by simp; positivity
  leftB k := by simp; positivity
  rightB k := by
    by_cases hk : k = 1
    · subst k
      norm_num [polyCoeff, Real.rpow_natCast]
    · simp [hk]
      positivity

theorem balancedRecovers : Recovers balancedC.raw balancedN.raw
    (fun _ y => Real.cos y) polyCos Real.sin := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y
    convert hasSum_single_cos 1 y using 1
    funext k
    by_cases hk : k = 1
    · subst k
      simp [balancedC, balancedN, PolyDecay.raw]
    · simp [balancedC, balancedN, PolyDecay.raw, hk]
    norm_num
  · intro y
    simpa [balancedC, balancedN, PolyDecay.raw, polyCos] using (summable_polyCos y).hasSum
  · intro y
    simpa [balancedC, balancedN, PolyDecay.raw] using hasSum_single_sin 1 y

theorem polySum0_nonneg : 0 ≤ ∑' k : ℕ, polyCoeff k :=
  tsum_nonneg fun k => by unfold polyCoeff; positivity

theorem polySum2_nonneg : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k :=
  tsum_nonneg fun k => by unfold polyCoeff; positivity

/-- Smooth data for the balanced non-geometric example. -/
def balancedData : AdvectiveCompositeData where
  f := fun _ y => Real.cos y
  fx := fun _ _ => 0
  fxx := fun _ _ => 0
  fy := fun _ y => -Real.sin y
  fyy := fun _ y => -Real.cos y
  gL := polyCos
  gLy := polyCosY
  gLyy := polyCosYY
  gR := Real.sin
  gRy := Real.cos
  gRyy := fun y => -Real.sin y
  normal x hx y := by
    constructor
    · exact hasDerivAt_const x (Real.cos y)
    · exact hasDerivAt_const x 0
  tangent x hx y := by
    constructor
    · exact Real.hasDerivAt_cos y
    · exact (Real.hasDerivAt_sin y).neg
  left y := ⟨polyCos_normal y, polyCos_second y⟩
  right y := ⟨Real.hasDerivAt_sin y, Real.hasDerivAt_cos y⟩
  continuous := by fun_prop
  periodicF x := Real.cos_periodic
  periodicL y := by
    simp only [polyCos]
    apply tsum_congr
    intro k
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  periodicR := Real.sin_periodic
  M := 1 + (∑' k : ℕ, polyCoeff k) + ∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k
  hM := add_nonneg (add_nonneg zero_le_one polySum0_nonneg) polySum2_nonneg
  fB x hx y := by
    have h0 := polySum0_nonneg
    have h2 := polySum2_nonneg
    nlinarith [abs_cos_le_one y]
  fxB x hx y := by
    simp only [abs_zero]
    exact add_nonneg (add_nonneg zero_le_one polySum0_nonneg) polySum2_nonneg
  fxxB x hx y := by
    simp only [abs_zero]
    exact add_nonneg (add_nonneg zero_le_one polySum0_nonneg) polySum2_nonneg
  fyyB x hx y := by
    have h0 := polySum0_nonneg
    have h2 := polySum2_nonneg
    simp only [abs_neg]
    nlinarith [abs_cos_le_one y]
  gLB y := by
    have H := polyCos_bound y
    have h2 := polySum2_nonneg
    linarith
  gRB y := by
    have h0 := polySum0_nonneg
    have h2 := polySum2_nonneg
    nlinarith [abs_sin_le_one y]
  gLyyB y := by
    have H := polyCosYY_bound y
    have h0 := polySum0_nonneg
    linarith
  gRyyB y := by
    have h0 := polySum0_nonneg
    have h2 := polySum2_nonneg
    simp only [abs_neg]
    nlinarith [abs_sin_le_one y]

theorem summable_one_div_shifted_not :
    ¬ Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
  intro hs
  have hs' : Summable (fun k : ℕ => 1 / |(k : ℝ) + 1| ^ (1 : ℝ)) := by
    convert hs using 1
    ext k
    rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
    norm_num
  have H := (Real.summable_one_div_nat_add_rpow 1 (1 : ℝ)).1 hs'
  norm_num at H

/-- The infinite `p=4` channel admits no geometric upper envelope (`r ∈ [0, 1)`). -/
theorem polyCoeff_not_geometric (M r : ℝ) (_hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ¬ (∀ k : ℕ, |polyCoeff k| ≤ M * r ^ k) := by
  intro H
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h0 := summable_geometric_of_lt_one hr0 hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hr
  have h3 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 hr
  have hsum : Summable (fun k : ℕ => M * (((k : ℝ) + 1) ^ 3 * r ^ k)) := by
    have Hsum := (h3.add ((h2.mul_left 3).add ((h1.mul_left 3).add h0))).mul_left M
    refine Hsum.congr fun k => ?_
    ring
  have hid (k : ℕ) : ((k : ℝ) + 1) ^ 3 * |polyCoeff k| = 1 / ((k : ℝ) + 1) := by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [abs_of_pos (by unfold polyCoeff; positivity)]
    unfold polyCoeff
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum
    rw [← hid k]
    have hk := mul_le_mul_of_nonneg_left (H k) (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 3)
    convert hk using 1
    ring
  exact summable_one_div_shifted_not hs

/-- The explicit rates at `a=2,c=1`. -/
theorem balanced_example_rates :
    lambdaL 2 1 = Real.sqrt 2 - 1 ∧ lambdaR 2 1 = Real.sqrt 2 + 1 ∧
      lambdaR 2 1 - lambdaL 2 1 = 2 := by
  have hs : Real.sqrt ((2 : ℝ) ^ 2 + 4 * (1 : ℝ)) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 4 * (1 : ℝ) = 2 ^ 2 * 2 by norm_num]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  unfold lambdaL lambdaR
  rw [hs]
  constructor
  · ring
  · constructor <;> ring

/-- Unconditional balanced existence, uniqueness, and all-positive `O(ε²)` error. -/
theorem balanced_positive_example :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, ∀ he : 0 < ε,
      StripEllipticSolution (problem he (ε * 2) 1 (fun _ y => Real.cos y))
        (StripSeries.edge polyCos) (StripSeries.edge Real.sin)
        (pairJet balancedC.raw balancedN.raw (a := ε * 2) he zero_lt_one) ∧
      (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
        StripEllipticSolution (problem he (ε * 2) 1 (fun _ y => Real.cos y))
          (StripSeries.edge polyCos) (StripSeries.edge Real.sin) J →
          ∀ x ∈ unitStrip.domX.closed, ∀ y,
            combine balancedC.raw balancedN.raw ε (ε * 2) 1 he zero_lt_one x y = v x y) ∧
      (∀ x ∈ unitStrip.domX.closed, ∀ y,
        |combine balancedC.raw balancedN.raw ε (ε * 2) 1 he zero_lt_one x y -
          balancedComposite balancedData 2 1 ε x y| ≤ K * ε ^ 2) := by
  obtain ⟨K, hK, hK0, H⟩ := balanced_quadratic_allPositive balancedData balancedC balancedN
    balancedRecovers (a := 2) zero_lt_one (fun x hx y => rfl)
  exact ⟨K, hK0, fun ε he => by simpa only [balancedData] using H ε he⟩

/-- Cosine channel for the strong example `f(x,y)=x`, `gL=0`, `gR=1+sin y`. -/
def strongC : PolyDecay where
  src k := if k = 0 then (fun x => x) else (fun _ => 0)
  l := fun _ => 0
  r k := if k = 0 then (1 : ℝ) else 0
  p := 4
  M := 1
  hp := by norm_num
  hM := zero_le_one
  cont k := by split <;> fun_prop
  srcB k x hx := by
    by_cases hk : k = 0
    · subst k
      simpa using abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    · simp [hk]
      positivity
  leftB k := by simp; positivity
  rightB k := by
    by_cases hk : k = 0
    · subst k
      norm_num [polyCoeff, Real.rpow_natCast]
    · simp [hk]
      positivity

/-- Sine channel for the strong example. -/
def strongN : PolyDecay where
  src := fun _ _ => 0
  l := fun _ => 0
  r k := if k = 1 then (1 : ℝ) else 0
  p := 4
  M := 16
  hp := by norm_num
  hM := by norm_num
  cont k := continuousOn_const
  srcB k x hx := by simp; positivity
  leftB k := by simp; positivity
  rightB k := by
    by_cases hk : k = 1
    · subst k
      norm_num [polyCoeff, Real.rpow_natCast]
    · simp [hk]
      positivity

theorem strongRecovers : Recovers strongC.raw strongN.raw
    (fun x _ => x) (fun _ => 0) (fun y => 1 + Real.sin y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y
    convert hasSum_ite_eq (0 : ℕ) x using 1
    funext k
    by_cases hk : k = 0
    · subst k
      simp [strongC, strongN, PolyDecay.raw]
    · simp [strongC, strongN, PolyDecay.raw, hk]
  · intro y
    simp [strongC, strongN, PolyDecay.raw]
  · intro y
    have hc : HasSum (fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) * Real.cos (k * y)) 1 := by
      simpa using hasSum_single_cos 0 y
    have hs : HasSum (fun k : ℕ => (if k = 1 then (1 : ℝ) else 0) * Real.sin (k * y)) (Real.sin y) := by
      simpa using hasSum_single_sin 1 y
    exact hc.add hs

/-- Explicit transport outer solution `x-2+2*exp(-x/2)` for `2*u_x+u=x`. -/
def strongOuter (x : ℝ) : ℝ := x - 2 + 2 * Real.exp (-x / 2)
def strongOuterX (x : ℝ) : ℝ := 1 - Real.exp (-x / 2)
def strongOuterXX (x : ℝ) : ℝ := (1 / 2) * Real.exp (-x / 2)

theorem strongOuter_normal (x : ℝ) :
    HasDerivAt strongOuter (strongOuterX x) x ∧ HasDerivAt strongOuterX (strongOuterXX x) x := by
  have he : HasDerivAt (fun z : ℝ => Real.exp (-z / 2)) (-(1 / 2) * Real.exp (-x / 2)) x := by
    exact (((hasDerivAt_id x).neg.div_const 2).exp).congr_deriv (by
      simp only [Pi.neg_apply, id_eq, neg_div]
      ring)
  have h1 : HasDerivAt strongOuter (strongOuterX x) x := by
    exact (((hasDerivAt_id' x).sub_const 2).add (he.const_mul 2)).congr_deriv (by
      unfold strongOuterX
      ring)
  have h2 : HasDerivAt strongOuterX (strongOuterXX x) x := by
    exact ((hasDerivAt_const x 1).sub he).congr_deriv (by unfold strongOuterXX; ring)
  exact ⟨h1, h2⟩

/-- Strong-advection data with an outer profile different from `f/c`. -/
def strongData : StrongData where
  f := fun x _ => x
  u0 := fun x _ => strongOuter x
  u0x := fun x _ => strongOuterX x
  u0xx := fun x _ => strongOuterXX x
  u0y := fun _ _ => 0
  u0yy := fun _ _ => 0
  gL := fun _ => 0
  gR := fun y => 1 + Real.sin y
  gRy := Real.cos
  gRyy := fun y => -Real.sin y
  normal x hx y := strongOuter_normal x
  tangent x hx y := ⟨hasDerivAt_const y (strongOuter x), hasDerivAt_const y 0⟩
  right y := ⟨(Real.hasDerivAt_sin y).const_add 1, Real.hasDerivAt_cos y⟩
  a := 2
  c := 1
  ha := by norm_num
  hc := zero_lt_one
  transport x hx y := by
    unfold strongOuter strongOuterX
    ring
  left y := by simp [strongOuter]
  continuous := by
    have hc : Continuous strongOuter := by unfold strongOuter; fun_prop
    exact (hc.comp continuous_fst).continuousOn
  periodicU x y := rfl
  periodicR y := by
    change 1 + Real.sin (y + 2 * π) = 1 + Real.sin y
    rw [Real.sin_periodic y]
  M := 5
  hM := by norm_num
  u0xxB x hx y := by
    have he : 0 < Real.exp (-x / 2) := Real.exp_pos _
    have he1 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    rw [strongOuterXX, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos he]
    nlinarith
  u0yyB x hx y := by simp
  mismatchB y := by
    have he : 0 < Real.exp (-(1 : ℝ) / 2) := Real.exp_pos _
    have he1 : Real.exp (-(1 : ℝ) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hs := abs_sin_le_one y
    have hdecomp : 1 + Real.sin y - strongOuter 1 = (2 + Real.sin y) - 2 * Real.exp (-(1 : ℝ) / 2) := by
      unfold strongOuter
      ring
    rw [hdecomp]
    calc
      |(2 + Real.sin y) - 2 * Real.exp (-(1 : ℝ) / 2)| ≤
          |2 + Real.sin y| + |2 * Real.exp (-(1 : ℝ) / 2)| := abs_sub _ _
      _ ≤ (2 + |Real.sin y|) + 2 := by
        apply add_le_add
        · exact (abs_add_le _ _).trans (by norm_num)
        · rw [abs_of_pos (mul_pos (by norm_num) he)]
          nlinarith
      _ ≤ 5 := by nlinarith
  mismatch2B y := by
    simpa using (abs_sin_le_one y).trans (by norm_num : (1 : ℝ) ≤ 5)

/-- Unconditional strong-advection existence, uniqueness, and uniform `O(ε)` error. -/
theorem strong_positive_example :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, ∀ he : 0 < ε,
      StripEllipticSolution (strongProblem he 2 1 (fun x _ => x))
        (StripSeries.edge (fun _ => 0)) (StripSeries.edge (fun y => 1 + Real.sin y))
        (pairJet strongC.raw strongN.raw (a := 2) (Real.sqrt_pos.mpr he) zero_lt_one) ∧
      (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
        StripEllipticSolution (strongProblem he 2 1 (fun x _ => x))
          (StripSeries.edge (fun _ => 0)) (StripSeries.edge (fun y => 1 + Real.sin y)) J →
          ∀ x ∈ unitStrip.domX.closed, ∀ y,
            combine strongC.raw strongN.raw (Real.sqrt ε) 2 1 (Real.sqrt_pos.mpr he) zero_lt_one x y = v x y) ∧
      (∀ x ∈ unitStrip.domX.closed, ∀ y,
        |combine strongC.raw strongN.raw (Real.sqrt ε) 2 1 (Real.sqrt_pos.mpr he) zero_lt_one x y -
          strongComposite strongData ε x y| ≤ K * ε) := by
  obtain ⟨K, _, hKpos, H⟩ := strong_allPositive strongData strongC strongN strongRecovers
  refine ⟨K, hKpos, fun ε he => ?_⟩
  have Hε := H ε he
  simpa only [strongData] using Hε

/-- Automated `transportOuter` strong-advection instance on the same problem. -/
def strongTransportData : TransportData where
  f := fun x _ => x
  fx := fun _ _ => 1
  fy := fun _ _ => 0
  fyy := fun _ _ => 0
  gL := fun _ => 0
  gLy := fun _ => 0
  gLyy := fun _ => 0
  gR := fun y => 1 + Real.sin y
  gRy := Real.cos
  gRyy := fun y => -Real.sin y
  normal x _ _ := (hasDerivAt_id x).congr_deriv (by simp)
  tangent _ _ y := ⟨hasDerivAt_const y _, hasDerivAt_const y 0⟩
  left _ := ⟨hasDerivAt_const _ 0, hasDerivAt_const _ 0⟩
  right y := ⟨(Real.hasDerivAt_sin y).const_add 1, Real.hasDerivAt_cos y⟩
  a := 2
  c := 1
  ha := by norm_num
  hc := zero_lt_one
  continuousF := continuous_fst
  continuousFy := continuous_const
  continuousFyy := continuous_const
  periodicF _ _ := rfl
  periodicL _ := rfl
  periodicR y := by
    change 1 + Real.sin (y + 2 * π) = 1 + Real.sin y
    rw [Real.sin_periodic y]
  B := 2
  hB := by norm_num
  fB x hx _ := (show |x| ≤ 1 from abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans (by norm_num)
  fxB _ _ _ := by norm_num
  fyB _ _ _ := by norm_num
  fyyB _ _ _ := by norm_num
  gLB _ := by norm_num
  gLyyB _ := by norm_num
  gRB y := (abs_add_le 1 (Real.sin y)).trans (by linarith [abs_sin_le_one y, show |(1 : ℝ)| = 1 by norm_num])
  gRyyB y := by rw [abs_neg]; exact (abs_sin_le_one y).trans (by norm_num)

theorem strong_transport_example :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, ∀ he : 0 < ε,
      ∀ x ∈ unitStrip.domX.closed, ∀ y,
        |combine strongC.raw strongN.raw (Real.sqrt ε) 2 1 (Real.sqrt_pos.mpr he) zero_lt_one x y -
          strongComposite strongTransportData.toStrongData ε x y| ≤ K * ε := by
  obtain ⟨K, _, hKpos, H⟩ := transport_strong_allPositive strongTransportData strongC strongN strongRecovers
  exact ⟨K, hKpos, fun ε he => (H ε he).2.2⟩

theorem polyCos_zero : polyCos 0 = ∑' k : ℕ, polyCoeff k := by
  unfold polyCos
  apply tsum_congr
  intro k
  simp

theorem polyCosYY_zero : polyCosYY 0 = -∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k := by
  unfold polyCosYY
  rw [← tsum_neg]
  apply tsum_congr
  intro k
  simp

theorem summable_polySecond : Summable (fun k : ℕ => (k : ℝ) ^ 2 * polyCoeff k) := by
  have H := summable_poly2
  refine H.congr fun k => ?_
  have hc : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg k)) (Nat.cast_nonneg k))]
  ring

theorem polySum0_lower : 1 + 1 / 16 + 1 / 81 ≤ ∑' k : ℕ, polyCoeff k := by
  have H := summable_poly0.sum_le_tsum (Finset.range 3)
    (fun k _ => by unfold polyCoeff; positivity)
  norm_num [Finset.sum_range_succ, polyCoeff, Real.rpow_natCast] at H
  norm_num [polyCoeff, Real.rpow_natCast] at H ⊢
  exact H

theorem hasSum_poly_tail :
    HasSum (fun k : ℕ => 1 / (((k : ℝ) + 3) * ((k : ℝ) + 4))) (1 / 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    have H := (tendsto_add_atTop_iff_nat 2).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    convert H using 1
    ext n
    simp [Nat.cast_add, Nat.cast_ofNat]
    ring
  have heq : (fun n : ℕ => ∑ k ∈ Finset.range n,
      1 / (((k : ℝ) + 3) * ((k : ℝ) + 4))) =
      (fun n : ℕ => 1 / 3 - 1 / ((n : ℝ) + 3)) := by
    funext n
    have hs := Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 3)) n
    convert hs using 1
    · apply Finset.sum_congr rfl
      intro k hk
      push_cast
      field_simp
      ring
    · norm_num
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub ht

theorem polySum2_upper : (∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k) ≤ 1 / 2 := by
  have htail : (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 2 * polyCoeff (k + 3)) ≤ 1 / 3 := by
    have hs : Summable (fun k : ℕ => ((k + 3 : ℕ) : ℝ) ^ 2 * polyCoeff (k + 3)) :=
      (summable_nat_add_iff 3).2 summable_polySecond
    have hle (k : ℕ) : ((k + 3 : ℕ) : ℝ) ^ 2 * polyCoeff (k + 3) ≤
        1 / (((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
      have hn : 0 < (k : ℝ) + 3 := by positivity
      have hn1 : 0 < (k : ℝ) + 4 := by positivity
      have hpow : ((k : ℝ) + 3) ^ 3 ≤ ((k : ℝ) + 4) ^ 3 := by
        nlinarith [sq_nonneg ((k : ℝ) + 3), sq_nonneg ((k : ℝ) + 4)]
      unfold polyCoeff
      push_cast
      rw [show (k : ℝ) + 3 + 1 = (k : ℝ) + 4 by ring]
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      simp only [one_div, ← div_eq_mul_inv]
      rw [← one_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        ((k : ℝ) + 3) ^ 2 * (((k : ℝ) + 3) * ((k : ℝ) + 4)) =
            ((k : ℝ) + 3) ^ 3 * ((k : ℝ) + 4) := by ring
        _ ≤ ((k : ℝ) + 4) ^ 3 * ((k : ℝ) + 4) :=
          mul_le_mul_of_nonneg_right hpow hn1.le
        _ = 1 * ((k : ℝ) + 4) ^ 4 := by ring
    exact (Summable.tsum_le_tsum hle hs hasSum_poly_tail.summable).trans_eq
      hasSum_poly_tail.tsum_eq
  have hsplit := summable_polySecond.sum_add_tsum_nat_add 3
  rw [← hsplit]
  have hfirst : (∑ k ∈ Finset.range 3, (k : ℝ) ^ 2 * polyCoeff k) = 1 / 16 + 4 / 81 := by
    norm_num [Finset.sum_range_succ, polyCoeff, Real.rpow_natCast]
  rw [hfirst]
  linarith

theorem lambdaL_zero_one : lambdaL 0 1 = 1 := by
  unfold lambdaL
  rw [show (0 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem lambdaR_zero_one : lambdaR 0 1 = 1 := by
  unfold lambdaR
  rw [show (0 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The drift-free symmetric-rate approximation, obtained by setting `a=0`
in the balanced composite; both decay rates are then exactly `√c=1`. -/
def symApprox (ε x y : ℝ) : ℝ := balancedComposite balancedData 0 1 ε x y

/-- Its already-certified classical jet, reused without changing the core modules. -/
def symJet (ε : ℝ) : StripEllipticJet2D unitStrip (symApprox ε) :=
  balancedJet balancedData 0 1 ε

/-- Exact residual of the symmetric-rate approximation in the actual `a=2`
balanced operator, evaluated at `(x, 0)`. -/
theorem sym_residual_at_x_zero {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    (problem he (ε * 2) 1 balancedData.f).residualOn (symJet ε).toInteriorJet2D x 0 =
      -2 * (polyCos 0 - 1) * Real.exp (-x / ε) - 2 * Real.exp (-(1 - x) / ε) +
        ε ^ 2 * (1 - Real.exp (-x / ε) - polyCosYY 0 * Real.exp (-x / ε) - Real.exp (-(1 - x) / ε)) := by
  have H := balanced_residual balancedData (a := 0) he zero_lt_one x 0
  change (problem he (ε * 0) 1 balancedData.f).residualOn
    (symJet ε).toInteriorJet2D x 0 = _ at H
  have hrel :
      (problem he (ε * 2) 1 balancedData.f).residualOn (symJet ε).toInteriorJet2D x 0 =
        (problem he (ε * 0) 1 balancedData.f).residualOn (symJet ε).toInteriorJet2D x 0 +
          2 * ε * balancedX balancedData 0 1 ε x 0 := by
    simp only [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual,
      problem, advectiveProblem, symJet, balancedJet]
    ring
  rw [hrel, H]
  simp only [balancedData, balancedX, layerA, layerB, layerA2, layerB2,
    lambdaL_zero_one, lambdaR_zero_one, layerEL, layerER]
  norm_num
  field_simp [he.ne']
  ring_nf

/-- Exact residual of the symmetric-rate approximation in the actual `a=2`
balanced operator, evaluated at `x=y=0`. -/
theorem sym_residual_at_zero {ε : ℝ} (he : 0 < ε) :
    (problem he (ε * 2) 1 balancedData.f).residualOn (symJet ε).toInteriorJet2D 0 0 =
      -2 * (polyCos 0 - 1) - 2 * Real.exp (-1 / ε) +
        ε ^ 2 * (-polyCosYY 0 - Real.exp (-1 / ε)) := by
  have h := sym_residual_at_x_zero he 0
  rw [h]
  simp [Real.exp_zero]

/-- Algebraically, the actual balanced rates remain strictly asymmetric. -/
theorem balanced_symmetric_rate_mismatch :
    lambdaL 2 1 < lambdaR 2 1 ∧ lambdaR 2 1 - lambdaL 2 1 = 2 :=
  lambda_asymmetric_of_pos (c := 1) (by norm_num)

theorem sym_residual_lower {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 2 : ℝ)) :
    2 / 81 ≤ |(problem hε.1 (ε * 2) 1 balancedData.f).residualOn
      (symJet ε).toInteriorJet2D 0 0| := by
  have hE : 0 < Real.exp (-1 / ε) := Real.exp_pos _
  have hS0 := polySum0_lower
  have hS2 := polySum2_upper
  have hε2 : ε ^ 2 < 1 / 4 := by nlinarith [hε.1, hε.2]
  have hquad : ε ^ 2 * (∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k) ≤ (1 / 4) * (1 / 2) :=
    mul_le_mul hε2.le hS2 polySum2_nonneg (by norm_num)
  have hE2 : 0 < ε ^ 2 * Real.exp (-1 / ε) := mul_pos (pow_pos hε.1 2) hE
  have hR : (problem hε.1 (ε * 2) 1 balancedData.f).residualOn
      (symJet ε).toInteriorJet2D 0 0 < -2 / 81 := by
    rw [sym_residual_at_zero hε.1, polyCos_zero, polyCosYY_zero]
    nlinarith
  rw [abs_of_neg (by linarith [hR])]
  linarith

/-- The symmetric-rate jet has a fixed positive residual margin at `(0,0)` on the whole
small-parameter interval, so it cannot satisfy `O(ε)` residual cancellation. -/
theorem balanced_symmetric_approx_residual_fails :
    (∃ δ > 0, ∀ ε (hε : ε ∈ Ioo 0 (1 / 2 : ℝ)),
      δ ≤ |(problem hε.1 (ε * 2) 1 balancedData.f).residualOn
        (symJet ε).toInteriorJet2D 0 0|) ∧
    ¬ ∃ C > 0, ∀ ε (hε : ε ∈ Ioo 0 (1 / 2 : ℝ)),
      |(problem hε.1 (ε * 2) 1 balancedData.f).residualOn
        (symJet ε).toInteriorJet2D 0 0| ≤ C * ε := by
  refine ⟨⟨2 / 81, by norm_num, fun ε hε => sym_residual_lower hε⟩, ?_⟩
  rintro ⟨C, hC, H⟩
  let ε : ℝ := min (1 / 4) (1 / (81 * (C + 1)))
  have hden : 0 < 81 * (C + 1) := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hmem : ε ∈ Ioo 0 (1 / 2 : ℝ) := ⟨hε0, hε2⟩
  have hlo := sym_residual_lower hmem
  have hhi := H ε hmem
  have hεle : ε ≤ 1 / (81 * (C + 1)) := min_le_right _ _
  have hmul := mul_le_mul_of_nonneg_left hεle hC.le
  have hfrac : C / (81 * (C + 1)) < 1 / 81 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]
    nlinarith [hC]
  dsimp [ε] at hmul
  rw [mul_one_div] at hmul
  nlinarith

/-- Explicit interior-point `x ∈ Ioo 0 1` residual failure for the symmetric-rate jet
at `x = ε ∈ (0, 1)`, refuting uniform `O(ε)` residual cancellation on `Ioo 0 1`. -/
theorem sym_interior_residual_lower {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 6 : ℝ)) :
    ε ∈ Ioo (0 : ℝ) 1 ∧
      1 / 200 ≤ |(problem hε.1 (ε * 2) 1 balancedData.f).residualOn
        (symJet ε).toInteriorJet2D ε 0| := by
  refine ⟨⟨hε.1, hε.2.trans (by norm_num)⟩, ?_⟩
  have hexp1 : (1 / 3 : ℝ) < Real.exp (-1) := by
    have h1 := Real.exp_one_lt_d9
    rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hE1 : 0 < Real.exp (-1) := Real.exp_pos _
  have hE2 : 0 < Real.exp (-(1 - ε) / ε) := Real.exp_pos _
  have hS0 := polySum0_lower
  have hS2 := polySum2_upper
  have hε2 : ε ^ 2 < 1 / 36 := by nlinarith [hε.1, hε.2]
  have hquad : ε ^ 2 * (∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k) ≤ (1 / 36) * (1 / 2) :=
    mul_le_mul hε2.le hS2 polySum2_nonneg (by norm_num)
  have hmul1 : (1 + 1 / 16 + 1 / 81 : ℝ) * (1 / 3) ≤ (∑' k : ℕ, polyCoeff k) * Real.exp (-1) :=
    mul_le_mul hS0 hexp1.le (by norm_num) polySum0_nonneg
  have hquad1 : ε ^ 2 * ((∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k) * Real.exp (-1)) ≤
      ε ^ 2 * (∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_of_le_one_right polySum2_nonneg (Real.exp_le_one_iff.mpr (by norm_num))
  have hR : (problem hε.1 (ε * 2) 1 balancedData.f).residualOn
      (symJet ε).toInteriorJet2D ε 0 < -1 / 200 := by
    have hres := sym_residual_at_x_zero hε.1 ε
    rw [show -ε / ε = -1 by field_simp [hε.1.ne']] at hres
    rw [hres, polyCos_zero, polyCosYY_zero]
    have hε2pos : 0 < ε ^ 2 := pow_pos hε.1 2
    nlinarith
  rw [abs_of_neg (by linarith [hR])]
  linarith

theorem balanced_symmetric_approx_interior_residual_fails :
    (∃ δ > 0, ∀ ε (hε : ε ∈ Ioo 0 (1 / 6 : ℝ)), ∃ x ∈ Ioo (0 : ℝ) 1,
      δ ≤ |(problem hε.1 (ε * 2) 1 balancedData.f).residualOn
        (symJet ε).toInteriorJet2D x 0|) ∧
    ¬ ∃ C > 0, ∀ ε (hε : ε ∈ Ioo 0 (1 / 6 : ℝ)), ∀ x ∈ Ioo (0 : ℝ) 1,
      |(problem hε.1 (ε * 2) 1 balancedData.f).residualOn
        (symJet ε).toInteriorJet2D x 0| ≤ C * ε := by
  refine ⟨⟨1 / 200, by norm_num, fun ε hε => ⟨ε, (sym_interior_residual_lower hε).1,
    (sym_interior_residual_lower hε).2⟩⟩, ?_⟩
  rintro ⟨C, hC, H⟩
  let ε : ℝ := min (1 / 12) (1 / (200 * (C + 1)))
  have hden : 0 < 200 * (C + 1) := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε6 : ε < 1 / 6 := (min_le_left _ _).trans_lt (by norm_num)
  have hmem : ε ∈ Ioo 0 (1 / 6 : ℝ) := ⟨hε0, hε6⟩
  obtain ⟨hx, hlo⟩ := sym_interior_residual_lower hmem
  have hhi := H ε hmem ε hx
  have hεle : ε ≤ 1 / (200 * (C + 1)) := min_le_right _ _
  have hmul := mul_le_mul_of_nonneg_left hεle hC.le
  have hfrac : C / (200 * (C + 1)) < 1 / 200 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]
    nlinarith [hC]
  dsimp [ε] at hmul
  rw [mul_one_div] at hmul
  nlinarith

/-- The drift-free symmetric approximation for the strong example.  The left
layer coefficient is zero; the right coefficient is `sin y`. -/
def noAdvApprox (ε x y : ℝ) : ℝ :=
  x + Real.sin y * Real.exp (-(1 - x) / Real.sqrt ε)

theorem noAdvApprox_midpoint (ε : ℝ) : noAdvApprox ε (1 / 2) 0 = 1 / 2 := by
  simp [noAdvApprox]

theorem strongOuter_half_lt : strongOuter (1 / 2) < 1 / 10 := by
  have H := Real.exp_bound (x := -(1 : ℝ) / 4) (by norm_num) (n := 3) (by norm_num)
  have H' := (abs_le.mp H).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at H'
  norm_num [strongOuter]
  linarith

theorem strongComposite_midpoint (ε : ℝ) :
    strongComposite strongData ε (1 / 2) 0 =
      strongOuter (1 / 2) + (2 - 2 * Real.exp (-(1 : ℝ) / 2)) * Real.exp (-1 / ε) := by
  norm_num [strongComposite, outflowB, outflowER, strongData, strongOuter]
  ring

theorem exp_neg_inv_le_two_mul {ε : ℝ} (he : 0 < ε) : Real.exp (-1 / ε) ≤ 2 * ε := by
  have ht := Real.pow_div_factorial_le_exp (1 / ε) (by positivity) 1
  have heq : -1 / ε = -(1 / ε) := by ring
  rw [heq, Real.exp_neg, inv_eq_one_div]
  norm_num [Nat.factorial] at ht
  rw [div_le_iff₀ (Real.exp_pos _)]
  field_simp at ht
  nlinarith

/-- The no-advection approximation cannot track the actual strong-advection
solution with a uniform `O(ε)` error, even at the single midpoint `(1/2,0)`. -/
theorem strong_no_advection_approx_fails :
    ¬ ∃ C > 0, ∀ (ε : ℝ) (he : 0 < ε), ∀ x ∈ unitStrip.domX.closed, ∀ y,
      |combine strongC.raw strongN.raw (Real.sqrt ε) 2 1 (Real.sqrt_pos.mpr he) zero_lt_one x y -
        noAdvApprox ε x y| ≤ C * ε := by
  rintro ⟨C, hC, Hbad⟩
  obtain ⟨K, hK, Hs⟩ := strong_positive_example
  let ε : ℝ := 1 / (5 * (C + K + 5))
  have hD : 0 < C + K + 5 := by positivity
  have he : 0 < ε := by dsimp [ε]; positivity
  have hx : (1 / 2 : ℝ) ∈ unitStrip.domX.closed := by
    change (1 / 2 : ℝ) ∈ Icc 0 1
    norm_num
  have hbad := Hbad ε he (1 / 2) hx 0
  rw [noAdvApprox_midpoint] at hbad
  have herr := (Hs ε he).2.2 (1 / 2) hx 0
  have hsmall : (C + K + 4) * ε < 1 / 5 := by
    dsimp [ε]
    field_simp [hD.ne']
    nlinarith [hC, hK]
  have hEpos : 0 < Real.exp (-1 / ε) := Real.exp_pos _
  have hE := exp_neg_inv_le_two_mul he
  have hehalf : 0 < Real.exp (-(1 : ℝ) / 2) := Real.exp_pos _
  have hehalf1 : Real.exp (-(1 : ℝ) / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlayer : |(2 - 2 * Real.exp (-(1 : ℝ) / 2)) * Real.exp (-1 / ε)| ≤ 4 * ε := by
    have ha : 0 ≤ 2 - 2 * Real.exp (-(1 : ℝ) / 2) := by linarith
    rw [abs_mul, abs_of_nonneg ha, abs_of_pos hEpos]
    nlinarith
  have hS : |strongComposite strongData ε (1 / 2) 0 - strongOuter (1 / 2)| ≤ 4 * ε := by
    rw [strongComposite_midpoint]
    have heq : strongOuter (1 / 2) +
        (2 - 2 * Real.exp (-(1 : ℝ) / 2)) * Real.exp (-1 / ε) - strongOuter (1 / 2) =
        (2 - 2 * Real.exp (-(1 : ℝ) / 2)) * Real.exp (-1 / ε) := by ring
    rw [heq]
    exact hlayer
  have hno_low := (abs_le.mp hbad).1
  have herr_hi := (abs_le.mp herr).2
  have hS_hi := (abs_le.mp hS).2
  have hgap : strongOuter (1 / 2) - 1 / 2 < -2 / 5 := by
    have H := strongOuter_half_lt
    linarith
  nlinarith

/-- Negative drift is excluded by the `StrongData` input class itself, while
the general Fourier solver still proves existence and uniqueness for the same
`ε`-diffusion `strongProblem`. -/
theorem negative_drift_rejected_but_series_solves :
    (¬ ∃ D : StrongData, D.a = -2) ∧ ∀ ε : ℝ, ∀ he : 0 < ε,
      StripEllipticSolution (strongProblem he (-2) 1 (fun x _ => x))
        (StripSeries.edge (fun _ => 0)) (StripSeries.edge (fun y => 1 + Real.sin y))
        (pairJet strongC.raw strongN.raw (a := -2) (Real.sqrt_pos.mpr he) zero_lt_one) ∧
      (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
        StripEllipticSolution (strongProblem he (-2) 1 (fun x _ => x))
          (StripSeries.edge (fun _ => 0)) (StripSeries.edge (fun y => 1 + Real.sin y)) J →
          ∀ x ∈ unitStrip.domX.closed, ∀ y,
            combine strongC.raw strongN.raw (Real.sqrt ε) (-2) 1
              (Real.sqrt_pos.mpr he) zero_lt_one x y = v x y) := by
  constructor
  · rintro ⟨D, hD⟩
    have ha := D.ha
    rw [hD] at ha
    norm_num at ha
  · intro ε he
    have hs := strongProblem_eq_series he (-2) 1 (fun x _ => x)
    constructor
    · rw [hs]
      exact advective_strip_solve (a := -2) (Real.sqrt_pos.mpr he) zero_lt_one strongRecovers
    · intro v J hv
      rw [hs] at hv
      exact advective_strip_unique (a := -2) (Real.sqrt_pos.mpr he) zero_lt_one strongRecovers hv

end AdvectiveExamples

end
end AdvectiveStripAsymptoticsExample
