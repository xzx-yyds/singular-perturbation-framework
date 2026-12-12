/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.TwoDim.StripFourierSeries

/-!
# Periodic Strip Perturbation Error & Explicit `O(ε²)` Composite Asymptotics

Provides:
1. A general `StripEllipticJet2D` vertical shift and Dirichlet comparison error lemma
   (`strip_elliptic_dirichlet_error_bound`) on `unitStrip`.
2. Explicit composite boundary-layer approximation `V` and all-positive-parameter (`ε > 0`, `c > 0`)
   existence, uniqueness, and uniform `O(ε²)` error theorem (`allPositive`) for the
   periodic strip screened Poisson problem `-(ε²) Δu + c u = 1 / (2 - x cos y)`.
-/

set_option autoImplicit false

namespace M6a2D.StripAsymptotics

open M6a2D M6a2D.StripSeries Set Real
open scoped Topology

noncomputable section

/-- Vertical constant shift of a classical strip jet. -/
def shift {v : ℝ → ℝ → ℝ} (J : StripEllipticJet2D unitStrip v) (r : ℝ) :
    StripEllipticJet2D unitStrip (fun x y => v x y + r) where
  ux := J.ux
  uxx := J.uxx
  uy := J.uy
  uyy := J.uyy
  dx x y h := (J.dx x y h).add_const r
  dxx := J.dxx
  dy x y h := (J.dy x y h).add_const r
  dyy := J.dyy
  left y := (J.left y).add_const r
  right y := (J.right y).add_const r
  continuousOn := J.continuousOn.add continuousOn_const
  periodicY x hx y := congrArg (· + r) (J.periodicY x hx y)

theorem shifted {ε c : ℝ} (he : 0 < ε) (F : ℝ → ℝ → ℝ)
    {v : ℝ → ℝ → ℝ} (J : StripEllipticJet2D unitStrip v) (r x y : ℝ) :
    (problem he c F).residualOn (shift J r).toInteriorJet2D x y =
      (problem he c F).residualOn J.toInteriorJet2D x y + c * r := by
  simp only [problem, Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, shift]
  ring

/-- General comparison error bound: if a classical Dirichlet solution `u` and an approximate
`StripEllipticJet2D` profile `v` differ in residual by at most `c * r` and in boundary traces
by at most `r`, then `|u x y - v x y| ≤ r` on the closed strip. -/
theorem strip_elliptic_dirichlet_error_bound {ε c r : ℝ} (he : 0 < ε) (hc : 0 < c)
    {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {U : StripEllipticJet2D unitStrip u}
    (hu : StripEllipticSolution (problem he c F) (edge G) (edge H) U)
    (J : StripEllipticJet2D unitStrip v)
    (hres : ∀ x ∈ unitStrip.domX.interior, ∀ y, |(problem he c F).residualOn J.toInteriorJet2D x y| ≤ c * r)
    (h0 : ∀ y, |v 0 y - G y| ≤ r) (h1 : ∀ y, |v 1 y - H y| ≤ r) :
    ∀ x ∈ unitStrip.domX.closed, ∀ y, |u x y - v x y| ≤ r := by
  have hl (y : ℝ) : u 0 y - G y = 0 := by
    simpa [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalLeft, unitStrip] using hu.left y
  have hr (y : ℝ) : u 1 y - H y = 0 := by
    simpa [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalRight, unitStrip] using hu.right y
  have lo : StripEllipticOrder (problem he c F) (edge G) (edge H) (shift J (-r)) U := by
    refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
    · rw [shifted, hu.residual x hx y]; linarith [(abs_le.mp (hres x hx y)).2]
    · simp only [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
        M7a1D.BoundaryOp1D.evalLeft, unitStrip, one_mul, zero_mul, sub_zero]
      linarith [(abs_le.mp (h0 y)).2, hl y]
    · simp only [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
        M7a1D.BoundaryOp1D.evalRight, unitStrip, one_mul, zero_mul, add_zero]
      linarith [(abs_le.mp (h1 y)).2, hr y]
  have hi : StripEllipticOrder (problem he c F) (edge G) (edge H) U (shift J r) := by
    refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
    · rw [shifted, hu.residual x hx y]; linarith [(abs_le.mp (hres x hx y)).1]
    · simp only [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
        M7a1D.BoundaryOp1D.evalLeft, unitStrip, one_mul, zero_mul, sub_zero]
      linarith [(abs_le.mp (h0 y)).1, hl y]
    · simp only [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
        M7a1D.BoundaryOp1D.evalRight, unitStrip, one_mul, zero_mul, add_zero]
      linarith [(abs_le.mp (h1 y)).1, hr y]
  have pl : (edge G).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  have pr : (edge H).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  intro x hx y
  have hlo := strip_elliptic_comparison _ pl pr lo (fun _ _ _ h => mul_lt_mul_of_pos_left h hc) x hx y
  have hhi := strip_elliptic_comparison _ pl pr hi (fun _ _ _ h => mul_lt_mul_of_pos_left h hc) x hx y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Explicit Periodic Strip Screened Poisson Benchmark and `O(ε²)` Composite Error -/

def d (x : ℝ) : ℝ := Real.sqrt (4 - x ^ 2)
def q (x : ℝ) : ℝ := x / (2 + d x)
def coeff (k : ℕ) (x : ℝ) : ℝ := (if k = 0 then (1 : ℝ) else 2) / d x * q x ^ k

theorem dmin {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 ≤ d x :=
  Real.one_le_sqrt.mpr (by nlinarith [hx.1, hx.2])

theorem qrange {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q x ∈ Icc (0 : ℝ) (1 / 3) := by
  have hd := dmin hx
  exact ⟨div_nonneg hx.1 (by linarith), (div_le_iff₀ (by linarith : 0 < 2 + d x)).mpr (by linarith [hx.2])⟩

theorem coeffC (k : ℕ) : ContinuousOn (coeff k) (Icc (0 : ℝ) 1) := by
  have hd : Continuous d := by unfold d; fun_prop
  exact (continuousOn_const.div hd.continuousOn (fun _ hx => (lt_of_lt_of_le zero_lt_one (dmin hx)).ne')).mul
    ((continuousOn_id.div (continuousOn_const.add hd.continuousOn)
      (fun x hx => (by linarith [dmin hx] : (2 : ℝ) + d x ≠ 0))).pow k)

theorem coeffB (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |coeff k x| ≤ 2 * (1 / 3 : ℝ) ^ k := by
  have hd := dmin hx
  have hq := qrange hx
  have ha : (if k = 0 then (1 : ℝ) else 2) ∈ Icc (0 : ℝ) 2 := by split <;> norm_num
  rw [coeff, abs_of_nonneg (mul_nonneg (div_nonneg ha.1 (by linarith)) (pow_nonneg hq.1 _))]
  exact mul_le_mul ((div_le_iff₀ (by linarith : 0 < d x)).mpr (by linarith [ha.2]))
    (pow_le_pow_left₀ hq.1 hq.2 _) (pow_nonneg hq.1 _) (by norm_num)

theorem infiniteBoundary (k : ℕ) : 0 < coeff k 1 := by
  have hd := dmin (x := 1) ⟨zero_le_one, le_rfl⟩
  have h : 0 < d 1 := by linarith
  unfold coeff q
  split <;> positivity

def f (x y : ℝ) : ℝ := 1 / (2 - x * cos y)
def g (y : ℝ) : ℝ := 1 / (2 - cos y)
def L : BoundaryOp2D := edge g
def R : BoundaryOp2D := edge (fun _ => 0)
def P {ε : ℝ} (he : 0 < ε) (c : ℝ) : Elliptic2DProblem unitStrip.interior := problem he c f

theorem denom {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) : 1 ≤ 2 - x * cos y := by
  linarith [mul_le_of_le_one_right hx.1 (cos_le_one y), hx.2]

theorem geometricSlots {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    2 / d x * ((1 - (q x : ℂ) * Complex.exp (y * Complex.I))⁻¹).re - 1 / d x = f x y := by
  have hd : 0 < d x := lt_of_lt_of_le zero_lt_one (dmin hx)
  have hw : 0 < 2 + d x := by linarith
  have ht : 0 < 2 - x * cos y := by linarith [denom hx y]
  have hs : d x ^ 2 = 4 - x ^ 2 := sq_sqrt (by nlinarith [hx.1, hx.2])
  have hD : Complex.normSq (1 - (q x : ℂ) * Complex.exp (y * Complex.I)) =
      2 * (2 - x * cos y) / (2 + d x) := by
    rw [Complex.normSq_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add, q]
    field_simp
    linear_combination hs + x ^ 2 * (cos_sq_add_sin_sq y)
  rw [Complex.inv_re, hD, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.add_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, q, f]
  field_simp
  ring

theorem recover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasSum (fun k : ℕ => coeff k x * cos (k * y)) (f x y) := by
  have hq := qrange hx
  have h := geometricRe (r := q x) (by rw [abs_of_nonneg hq.1]; linarith [hq.2]) y
  rw [← geometricSlots hx y]
  convert (h.mul_left (2 / d x)).sub (hasSum_ite_eq (0 : ℕ) (1 / d x)) using 1
  funext k
  by_cases hk : k = 0
  · subst k; simp [coeff]; ring
  · simp [coeff, hk, mul_assoc]

theorem leftData (y : ℝ) : HasSum (fun k : ℕ => coeff k 1 * cos (k * y)) (g y) := by
  simpa [f, g] using recover (x := 1) ⟨zero_le_one, le_rfl⟩ y

theorem dxF {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => f z y) (cos y / (2 - x * cos y) ^ 2) x ∧
    HasDerivAt (fun z => cos y / (2 - z * cos y) ^ 2)
      (2 * cos y ^ 2 / (2 - x * cos y) ^ 3) x := by
  have hz : 2 - x * cos y ≠ 0 := by linarith [denom hx y]
  have h := ((hasDerivAt_id' x).mul_const (cos y)).const_sub 2
  exact ⟨((hasDerivAt_const x (1 : ℝ)).div h hz).congr_deriv (by simp),
    ((hasDerivAt_const x (cos y)).div (h.pow 2) (pow_ne_zero _ hz)).congr_deriv (by norm_num; field_simp)⟩

def A (c y : ℝ) : ℝ := g y - f 0 y / c
def B (c y : ℝ) : ℝ := 0 - f 1 y / c
def E (ε c x : ℝ) : ℝ := exp (-(√c * x / ε))
def V (ε c x y : ℝ) : ℝ := f x y / c + A c y * E ε c x + B c y * E ε c (1 - x)

theorem traces (ε c y : ℝ) : V ε c 0 y - g y = B c y * E ε c 1 ∧
    V ε c 1 y = A c y * E ε c 1 := by
  simp [V, A, B, E]

theorem periodicV (ε c x : ℝ) : Function.Periodic (V ε c x) unitStrip.periodY := by
  intro y
  change V ε c x (y + 2 * π) = _
  simp [V, A, B, g, f]

theorem residualSlots {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (x y t fxx fyy ayy byy : ℝ) :
    (P he c).ellipticResidual x y (V ε c x y + t) 0
      (fxx / c + (√c / ε) ^ 2 * (A c y * E ε c x + B c y * E ε c (1 - x))) 0
      (fyy / c + ayy * E ε c x + byy * E ε c (1 - x)) =
    -(ε ^ 2) * ((fxx + fyy) / c + ayy * E ε c x + byy * E ε c (1 - x)) + c * t := by
  simp only [Elliptic2DProblem.ellipticResidual, P, problem, V, div_pow, Real.sq_sqrt hc.le]
  field_simp
  ring

def fy (x y : ℝ) : ℝ := -(x * sin y) / (2 - x * cos y) ^ 2
def fyy (x y : ℝ) : ℝ := -(x * cos y) / (2 - x * cos y) ^ 2 +
  2 * (x * sin y) ^ 2 / (2 - x * cos y) ^ 3
def fxx (x y : ℝ) : ℝ := 2 * cos y ^ 2 / (2 - x * cos y) ^ 3

theorem dyF {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (f x) (fy x y) y ∧ HasDerivAt (fy x) (fyy x y) y := by
  have hz : 2 - x * cos y ≠ 0 := by linarith [denom hx y]
  have hd := ((Real.hasDerivAt_cos y).const_mul x).const_sub 2
  have hn := ((Real.hasDerivAt_sin y).const_mul x).neg
  refine ⟨((hasDerivAt_const y (1 : ℝ)).div hd hz).congr_deriv ?_,
    (hn.div (hd.pow 2) (pow_ne_zero _ hz)).congr_deriv ?_⟩
  · simp [fy]
  · simp only [fyy, Pi.neg_apply, Pi.pow_apply]
    field_simp
    ring

theorem dyLayers (c y : ℝ) :
    (HasDerivAt (A c) (fy 1 y) y ∧ HasDerivAt (fy 1) (fyy 1 y) y) ∧
    (HasDerivAt (B c) (0 - fy 1 y / c) y ∧
     HasDerivAt (fun z => 0 - fy 1 z / c) (0 - fyy 1 y / c) y) := by
  obtain ⟨h, h'⟩ := dyF (x := 1) ⟨zero_le_one, le_rfl⟩ y
  have ha : A c = fun z => f 1 z - (1 / 2 : ℝ) / c := by funext z; simp [A, f, g]
  rw [ha]
  refine ⟨⟨h.sub_const _, h'⟩, ⟨?_, ?_⟩⟩
  · exact ((h.div_const c).const_sub 0).congr_deriv (by rw [zero_sub])
  · exact ((h'.div_const c).const_sub 0).congr_deriv (by rw [zero_sub])

theorem dxLayers (ε c x : ℝ) :
    HasDerivAt (E ε c) (E ε c x * (-(√c / ε))) x ∧
    HasDerivAt (fun z => E ε c (1 - z)) (E ε c (1 - x) * (√c / ε)) x := by
  constructor
  · exact ((((hasDerivAt_id' x).const_mul (√c)).div_const ε).neg.exp).congr_deriv
      (by simp [E])
  · exact (((((hasDerivAt_id' x).const_sub 1).const_mul (√c)).div_const ε).neg.exp).congr_deriv
      (by simp [E, neg_div])

def vx (ε c x y : ℝ) : ℝ := cos y / (2 - x * cos y) ^ 2 / c +
  A c y * (E ε c x * (-(√c / ε))) + B c y * (E ε c (1 - x) * (√c / ε))
def vy (ε c x y : ℝ) : ℝ := fy x y / c + fy 1 y * E ε c x + (0 - fy 1 y / c) * E ε c (1 - x)

theorem normalV (ε c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => V ε c z y) (vx ε c x y) x ∧
    HasDerivAt (fun z => vx ε c z y)
      (fxx x y / c + (√c / ε) ^ 2 * (A c y * E ε c x + B c y * E ε c (1 - x))) x := by
  obtain ⟨hf, hf'⟩ := dxF hx y
  obtain ⟨hl, hr⟩ := dxLayers ε c x
  refine ⟨((hf.div_const c).add (hl.const_mul (A c y))).add (hr.const_mul (B c y)), ?_⟩
  exact (((hf'.div_const c).add ((hl.mul_const (-(√c / ε))).const_mul (A c y))).add
    ((hr.mul_const (√c / ε)).const_mul (B c y))).congr_deriv (by unfold fxx; ring)

theorem tangentV (ε c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (V ε c x) (vy ε c x y) y ∧
    HasDerivAt (vy ε c x)
      (fyy x y / c + fyy 1 y * E ε c x + (0 - fyy 1 y / c) * E ε c (1 - x)) y := by
  obtain ⟨hf, hf'⟩ := dyF hx y
  obtain ⟨⟨hl, hl'⟩, ⟨hr, hr'⟩⟩ := dyLayers c y
  exact ⟨((hf.div_const c).add (hl.mul_const (E ε c x))).add (hr.mul_const (E ε c (1 - x))),
    ((hf'.div_const c).add (hl'.mul_const (E ε c x))).add (hr'.mul_const (E ε c (1 - x)))⟩

theorem continuousV (ε c : ℝ) : ContinuousOn (fun p : ℝ × ℝ => V ε c p.1 p.2) unitStrip.closed := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have hz : 2 - p.1 * cos p.2 ≠ 0 := by linarith [denom hp.1 p.2]
  have hg : 2 - cos p.2 ≠ 0 := by linarith [cos_le_one p.2]
  simp only [V, A, B, f, g, E, zero_mul, one_mul, sub_zero]
  fun_prop (disch := assumption)

def jet (ε c : ℝ) : StripEllipticJet2D unitStrip (V ε c) where
  ux := vx ε c
  uxx x y := fxx x y / c + (√c / ε) ^ 2 * (A c y * E ε c x + B c y * E ε c (1 - x))
  uy := vy ε c
  uyy x y := fyy x y / c + fyy 1 y * E ε c x + (0 - fyy 1 y / c) * E ε c (1 - x)
  dx _ y h := (normalV ε c (Ioo_subset_Icc_self h.1) y).1
  dxx _ y h := (normalV ε c (Ioo_subset_Icc_self h.1) y).2
  dy _ y h := (tangentV ε c (Ioo_subset_Icc_self h.1) y).1
  dyy _ y h := (tangentV ε c (Ioo_subset_Icc_self h.1) y).2
  left y := (normalV ε c (x := 0) ⟨le_rfl, zero_le_one⟩ y).1.hasDerivWithinAt
  right y := (normalV ε c (x := 1) ⟨zero_le_one, le_rfl⟩ y).1.hasDerivWithinAt
  continuousOn := continuousV ε c
  periodicY x _ := periodicV ε c x

theorem residual {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (x y : ℝ) :
    (P he c).residualOn (jet ε c).toInteriorJet2D x y =
      -(ε ^ 2) * ((fxx x y + fyy x y) / c + fyy 1 y * E ε c x +
        (0 - fyy 1 y / c) * E ε c (1 - x)) := by
  simpa only [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, P, problem, jet,
    zero_mul, mul_zero, add_zero] using
    residualSlots he hc x y 0 (fxx x y) (fyy x y) (fyy 1 y) (0 - fyy 1 y / c)

theorem divBound {a b H : ℝ} (ha : |a| ≤ H) (hb : 1 ≤ b) : |a / b| ≤ H := by
  have hp := zero_lt_one.trans_le hb
  rw [abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (ha.trans (le_mul_of_one_le_right ((abs_nonneg a).trans ha) hb))

theorem dataBounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    |f x y| ≤ 1 ∧ |fxx x y| ≤ 2 ∧ |fyy x y| ≤ 3 := by
  have hD := denom hx y
  have hcos := abs_cos_le_one y
  have hxc : |x * cos y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right hx.1 hcos).trans hx.2
  have hxs : |x * sin y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right hx.1 (abs_sin_le_one y)).trans hx.2
  have hs {z : ℝ} (hz : |z| ≤ 1) : |2 * z ^ 2| ≤ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (abs_nonneg z) hz)
  refine ⟨divBound (by norm_num) hD, divBound (hs hcos) (one_le_pow₀ hD), ?_⟩
  unfold fyy
  refine (abs_add_le _ _).trans ?_
  have h1 := divBound (a := -(x * cos y)) (by rw [abs_neg]; exact hxc : |-(x * cos y)| ≤ 1)
    (one_le_pow₀ (n := 2) hD)
  have h2 := divBound (hs hxs) (one_le_pow₀ (n := 3) hD)
  linarith

theorem expBound {ε c s : ℝ} (he : 0 < ε) (hs : 0 ≤ s) : |E ε c s| ≤ 1 := by
  rw [E, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sqrt_nonneg _) hs) he.le)

theorem expTail {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) : |E ε c 1| ≤ 2 * ε ^ 2 / c := by
  have ht := Real.pow_div_factorial_le_exp (√c / ε) (by positivity) 2
  rw [div_pow, sq_sqrt hc.le] at ht
  norm_num [Nat.factorial] at ht
  rw [E, mul_one, abs_of_pos (exp_pos _), exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (exp_pos _) hc, one_mul]
  field_simp at ht
  linarith

def K (c : ℝ) : ℝ := 1 + 1 / c
def C (c : ℝ) : ℝ := max ((3 + 8 / c) / c) (2 * K c / c)

theorem Cpos {c : ℝ} (hc : 0 < c) : 0 < C c :=
  lt_of_lt_of_le (by positivity) (le_max_left ((3 + 8 / c) / c) (2 * K c / c))

theorem amplitude {c : ℝ} (hc : 0 < c) (y : ℝ) : |B c y| ≤ K c ∧ |A c y| ≤ K c := by
  have h {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |f x y / c| ≤ 1 / c := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (dataBounds hx y).1 hc.le
  have hg : |g y| ≤ 1 := by
    simpa [f, g] using (dataBounds (x := 1) ⟨zero_le_one, le_rfl⟩ y).1
  constructor
  · rw [B, zero_sub, abs_neg, K]
    exact (h ⟨zero_le_one, le_rfl⟩).trans (le_add_of_nonneg_left zero_le_one)
  · exact (abs_sub _ _).trans (add_le_add hg (h ⟨le_rfl, zero_le_one⟩))

theorem leakBudget {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (y : ℝ) :
    |B c y * E ε c 1| ≤ C c * ε ^ 2 ∧ |A c y * E ε c 1| ≤ C c * ε ^ 2 := by
  have h {z : ℝ} (hz : |z| ≤ K c) : |z * E ε c 1| ≤ C c * ε ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ K c * (2 * ε ^ 2 / c) := mul_le_mul hz (expTail he hc) (abs_nonneg _) ((abs_nonneg _).trans hz)
      _ = 2 * K c / c * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  exact ⟨h (amplitude hc y).1, h (amplitude hc y).2⟩

theorem boundaryBudget {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (y : ℝ) :
    |V ε c 0 y - g y| ≤ C c * ε ^ 2 ∧ |V ε c 1 y - 0| ≤ C c * ε ^ 2 := by
  rw [(traces ε c y).1, sub_zero, (traces ε c y).2]
  exact leakBudget he hc y

theorem residualBudget {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    |(P he c).residualOn (jet ε c).toInteriorJet2D x y| ≤ ε ^ 2 * (3 + 8 / c) := by
  obtain ⟨_, hxx, hyy⟩ := dataBounds hx y
  have hg := (dataBounds (x := 1) ⟨zero_le_one, le_rfl⟩ y).2.2
  have ho : |(fxx x y + fyy x y) / c| ≤ 5 / c := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hc.le
  have ha : |fyy 1 y * E ε c x| ≤ 3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (expBound he hx.1)).trans hg
  have hb : |(0 - fyy 1 y / c) * E ε c (1 - x)| ≤ 3 / c := by
    rw [abs_mul, zero_sub, abs_neg, abs_div, abs_of_pos hc]
    exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hc.le)
      (expBound he (sub_nonneg.mpr hx.2))).trans (div_le_div_of_nonneg_right hg hc.le)
  rw [residual he hc, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ 5 / c + 3 + 3 / c := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ho ha)) hb)
    _ = _ := by ring

theorem comparisonBudget {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (x : ℝ)
    (hx : x ∈ unitStrip.domX.interior) (y : ℝ) :
    |(P he c).residualOn (jet ε c).toInteriorJet2D x y| ≤ c * (C c * ε ^ 2) := by
  have h : (3 + 8 / c) / c ≤ C c := le_max_left _ _
  exact (residualBudget he hc (Ioo_subset_Icc_self hx) y).trans
    ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp h) (sq_nonneg ε)).trans_eq (by ring))

/-- Uniform `O(ε²)` error estimate for any classical solution of `P he c` against `V ε c`. -/
theorem sameSolution {ε c : ℝ} (he : 0 < ε) (hc : 0 < c)
    {u : ℝ → ℝ → ℝ} {U : StripEllipticJet2D unitStrip u}
    (hu : StripEllipticSolution (P he c) L R U) :
    ∀ x ∈ unitStrip.domX.closed, ∀ y, |u x y - V ε c x y| ≤ C c * ε ^ 2 :=
  strip_elliptic_dirichlet_error_bound he hc hu (jet ε c) (comparisonBudget he hc)
    (fun y => (boundaryBudget he hc y).1) (fun y => (boundaryBudget he hc y).2)

def geom (k : ℕ) : ℝ := 2 * (1 / 3 : ℝ) ^ k

theorem geomSum (m : ℕ) : Summable fun k : ℕ => (k : ℝ) ^ m * geom k :=
  ((poly m).mul_left 2).congr fun k => by unfold geom; ring

/-- Cosine channel recovering `f(x, y) = 1 / (2 - x cos y)` and boundary `g(y) = 1 / (2 - cos y)`. -/
def cosineData : Raw where
  src := coeff
  l := fun k => coeff k 1
  r := fun _ => 0
  T := geom
  B := geom
  cont := coeffC
  srcB := coeffB
  leftB := fun k => coeffB k 1 ⟨zero_le_one, le_rfl⟩
  rightB := fun k => by rw [abs_zero]; unfold geom; positivity
  srcSum := by simpa using geomSum 0
  traceSum := ((geomSum 0).add (geomSum 2)).congr fun k => by ring

theorem cosineRecovers : Recovers cosineData silent f g (fun _ => 0) := by
  refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
  · simpa only [cosineData, silent, zero_mul, add_zero] using recover hx y
  · simpa only [cosineData, silent, zero_mul, add_zero] using leftData y
  · simp only [cosineData, silent, zero_mul, add_zero]; exact hasSum_zero

/-- All-positive-parameter (`ε > 0`, `c > 0`) existence, uniqueness, and uniform `O(ε²)`
composite boundary-layer error theorem on `unitStrip`. -/
theorem allPositive {c : ℝ} (hc : 0 < c) :
    ∃ K₀ : ℝ, K₀ = C c ∧ 0 < K₀ ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (P he c) L R (pairJet cosineData silent he hc) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D unitStrip v),
          StripEllipticSolution (P he c) L R J →
            ∀ x ∈ unitStrip.domX.closed, ∀ y, combine cosineData silent ε c x y = v x y) ∧
        (∀ x ∈ unitStrip.domX.closed, ∀ y,
          |combine cosineData silent ε c x y - V ε c x y| ≤ K₀ * ε ^ 2) := by
  refine ⟨C c, rfl, Cpos hc, ?_⟩
  intro ε he
  have hu := StripSeries.solve he hc cosineRecovers
  have huniq := fun v J hv => StripSeries.unique he hc cosineRecovers (v := v) (J := J) hv
  have err := sameSolution he hc hu
  exact ⟨hu, huniq, err⟩

end
end M6a2D.StripAsymptotics
