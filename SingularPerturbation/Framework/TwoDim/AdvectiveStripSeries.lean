/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.DriftDirichlet
import SingularPerturbation.Framework.TwoDim.StripCompositeAsymptotics
import SingularPerturbation.Framework.TwoDim.StripPolyAsymptotics

/-! # Advective periodic-strip comparison and polynomial Fourier series -/

set_option autoImplicit false

namespace M6a2D.AdvectiveStrip

open M6a2D M6a2D.StripSeries M6a2D.StripPoly M7a1D Set Function Real Filter
open scoped Topology ContDiff

noncomputable section

/-- The two-dimensional library operator has residual
`-ν₁*u_xx-ν₂*u_yy+ax*u_x+ay*u_y+c*u-F`. -/
def advectiveProblem (S : Strip2D) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (ax ay c F : ℝ → ℝ → ℝ) : Elliptic2DProblem S.interior where
  a11 _ _ := ν₁
  a22 _ _ := ν₂
  b1 := ax
  b2 := ay
  reaction x y z := c x y * z
  source := F
  ha11_pos _ _ _ := hν₁
  ha22_pos _ _ _ := hν₂

/-- Dirichlet boundary operators on an arbitrary periodic strip. -/
def stripEdge (_S : Strip2D) (G : ℝ → ℝ) : BoundaryOp2D :=
  BoundaryOp2D.dirichlet (fun y _ => G y)

/-- Vertical translation of a classical strip jet. -/
def translate {S : Strip2D} {v : ℝ → ℝ → ℝ} (J : StripEllipticJet2D S v) (r : ℝ) :
    StripEllipticJet2D S (fun x y => v x y + r) where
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

theorem translate_residual {S : Strip2D} {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (ax ay c F : ℝ → ℝ → ℝ) {v : ℝ → ℝ → ℝ} (J : StripEllipticJet2D S v) (r x y : ℝ) :
    (advectiveProblem S hν₁ hν₂ ax ay c F).residualOn (translate J r).toInteriorJet2D x y =
      (advectiveProblem S hν₁ hν₂ ax ay c F).residualOn J.toInteriorJet2D x y + c x y * r := by
  simp only [advectiveProblem, Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual,
    translate]
  ring

/-- Variable-drift, variable-reaction comparison error bound.  No bounded-drift
assumption is needed: the public strip maximum principle only uses monotonicity. -/
theorem strip_advective_dirichlet_error_bound {S : Strip2D} {ν₁ ν₂ c₀ δ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ)
    (ax ay c F : ℝ → ℝ → ℝ) (hc : ∀ x ∈ S.domX.interior, ∀ y, c₀ ≤ c x y)
    {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {U : StripEllipticJet2D S u}
    (hu : StripEllipticSolution (advectiveProblem S hν₁ hν₂ ax ay c F)
      (stripEdge S G) (stripEdge S H) U)
    (J : StripEllipticJet2D S v)
    (hres : ∀ x ∈ S.domX.interior, ∀ y,
      |(advectiveProblem S hν₁ hν₂ ax ay c F).residualOn J.toInteriorJet2D x y| ≤ c₀ * δ)
    (h0 : ∀ y, |v S.domX.a y - G y| ≤ δ) (h1 : ∀ y, |v S.domX.b y - H y| ≤ δ) :
    ∀ x ∈ S.domX.closed, ∀ y, |u x y - v x y| ≤ δ := by
  have hl (y : ℝ) : u S.domX.a y - G y = 0 := by
    simpa [stripEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalLeft] using hu.left y
  have hr (y : ℝ) : u S.domX.b y - H y = 0 := by
    simpa [stripEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalRight] using hu.right y
  have lo : StripEllipticOrder (advectiveProblem S hν₁ hν₂ ax ay c F)
      (stripEdge S G) (stripEdge S H) (translate U (-δ)) J := by
    refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
    · rw [translate_residual, hu.residual x hx y]
      have hr0 := (abs_le.mp (hres x hx y)).1
      have hcδ := mul_le_mul_of_nonneg_right (hc x hx y) hδ
      linarith
    · simp only [stripEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, translate, one_mul, zero_mul, sub_zero]
      linarith [(abs_le.mp (h0 y)).1, hl y]
    · simp only [stripEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, translate, one_mul, zero_mul, add_zero]
      linarith [(abs_le.mp (h1 y)).1, hr y]
  have hi : StripEllipticOrder (advectiveProblem S hν₁ hν₂ ax ay c F)
      (stripEdge S G) (stripEdge S H) J (translate U δ) := by
    refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
    · rw [translate_residual, hu.residual x hx y]
      have hr0 := (abs_le.mp (hres x hx y)).2
      have hcδ := mul_le_mul_of_nonneg_right (hc x hx y) hδ
      linarith
    · simp only [stripEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, translate, one_mul, zero_mul, sub_zero]
      linarith [(abs_le.mp (h0 y)).2, hl y]
    · simp only [stripEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, translate, one_mul, zero_mul, add_zero]
      linarith [(abs_le.mp (h1 y)).2, hr y]
  have mono (x : ℝ) (_ : x ∈ S.domX.interior) (y : ℝ) :
      StrictMono ((advectiveProblem S hν₁ hν₂ ax ay c F).reaction x y) := by
    intro z w hzw
    exact mul_lt_mul_of_pos_left hzw (hc₀.trans_le (hc x ‹_› y))
  have pl : (stripEdge S G).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  have pr : (stripEdge S H).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  intro x hx y
  have hlo := strip_elliptic_comparison _ pl pr lo (fun a ha b h => mono a ha b h) x hx y
  have hhi := strip_elliptic_comparison _ pl pr hi (fun a ha b h => mono a ha b h) x hx y
  change u x y + -δ ≤ v x y at hlo
  change v x y ≤ u x y + δ at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Positive decay rates for `-ν*w''+a*w'+γ*w`. -/
def modalRateL (ν a γ : ℝ) : ℝ := (-a + Real.sqrt (a ^ 2 + 4 * ν * γ)) / (2 * ν)
def modalRateR (ν a γ : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 + 4 * ν * γ)) / (2 * ν)

theorem modal_discriminant_pos {ν a γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ) :
    a ^ 2 < a ^ 2 + 4 * ν * γ := by nlinarith

theorem modalRateL_pos {ν a γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ) : 0 < modalRateL ν a γ := by
  have hs : |a| < Real.sqrt (a ^ 2 + 4 * ν * γ) := by
    apply (sq_lt_sq₀ (abs_nonneg a) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    exact modal_discriminant_pos hν hγ
  unfold modalRateL
  have ha := (abs_lt.mp hs).2
  exact div_pos (by simpa only [sub_eq_add_neg, add_comm] using sub_pos.mpr ha) (by positivity)

theorem modalRateR_pos {ν a γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ) : 0 < modalRateR ν a γ := by
  have hs : |a| < Real.sqrt (a ^ 2 + 4 * ν * γ) := by
    apply (sq_lt_sq₀ (abs_nonneg a) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    exact modal_discriminant_pos hν hγ
  unfold modalRateR
  have ha := (abs_lt.mp hs).1
  exact div_pos (by simpa only [sub_neg_eq_add] using sub_pos.mpr ha) (by positivity)

theorem modalRateL_char {ν a γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ) :
    ν * modalRateL ν a γ ^ 2 + a * modalRateL ν a γ - γ = 0 := by
  let s := Real.sqrt (a ^ 2 + 4 * ν * γ)
  have hs : s ^ 2 = a ^ 2 + 4 * ν * γ := Real.sq_sqrt (by positivity)
  have hν0 := hν.ne'
  unfold modalRateL
  change ν * ((-a + s) / (2 * ν)) ^ 2 + a * ((-a + s) / (2 * ν)) - γ = 0
  field_simp
  nlinarith

theorem modalRateR_char {ν a γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ) :
    ν * modalRateR ν a γ ^ 2 - a * modalRateR ν a γ - γ = 0 := by
  let s := Real.sqrt (a ^ 2 + 4 * ν * γ)
  have hs : s ^ 2 = a ^ 2 + 4 * ν * γ := Real.sq_sqrt (by positivity)
  have hν0 := hν.ne'
  unfold modalRateR
  change ν * ((a + s) / (2 * ν)) ^ 2 - a * ((a + s) / (2 * ν)) - γ = 0
  field_simp
  nlinarith

/-- The chosen public 1D solver uses `-ν*w''-A*w'+γ*w=h`; hence `A=-a`. -/
def advectiveAmp {ν : ℝ} (hν : 0 < ν) (a γ : ℝ) (h : ℝ → ℝ) (l r : ℝ) (hγ : 0 < γ)
    (hh : ContinuousOn h (Icc 0 1)) : ℝ → ℝ :=
  Classical.choose (elliptic_1d_drift_linear_exists_unique
    (D := M7a1D.Domain1D.unit) (ν := ν) (a := fun _ => -a) (b := fun _ => γ)
    (g := h) (ga := l) (gb := r) hν contDiffOn_const continuousOn_const
    (fun _ _ => hγ.le) hh)

/-- The complete closed-side solution certificate supplied by the public solver. -/
theorem advectiveAmp_spec {ν : ℝ} (hν : 0 < ν) (a γ : ℝ) (h : ℝ → ℝ) (l r : ℝ)
    (hγ : 0 < γ) (hh : ContinuousOn h (Icc 0 1)) :
    IsDriftLinearDirichlet M7a1D.Domain1D.unit ν (fun _ => -a) (fun _ => γ) h l r
      (advectiveAmp hν a γ h l r hγ hh) :=
  (Classical.choose_spec (elliptic_1d_drift_linear_exists_unique
    (D := M7a1D.Domain1D.unit) (ν := ν) (a := fun _ => -a) (b := fun _ => γ)
    (g := h) (ga := l) (gb := r) hν contDiffOn_const continuousOn_const
    (fun _ _ => hγ.le) hh)).1

/-- A closed-side `C²` jet of the selected modal solution. -/
def advectiveJet {ν : ℝ} (hν : 0 < ν) (a γ : ℝ) (h : ℝ → ℝ) (l r : ℝ)
    (hγ : 0 < γ) (hh : ContinuousOn h (Icc 0 1)) :
    StrongSpaceC2On M7a1D.Domain1D.unit (advectiveAmp hν a γ h l r hγ hh) :=
  Classical.choose (advectiveAmp_spec hν a γ h l r hγ hh)

theorem advectiveJet_spec {ν : ℝ} (hν : 0 < ν) (a γ : ℝ) (h : ℝ → ℝ) (l r : ℝ)
    (hγ : 0 < γ) (hh : ContinuousOn h (Icc 0 1)) :
    advectiveAmp hν a γ h l r hγ hh 0 = l ∧ advectiveAmp hν a γ h l r hγ hh 1 = r ∧
      ∀ x ∈ M7a1D.Domain1D.unit.interior,
        -ν * (advectiveJet hν a γ h l r hγ hh).fxx x -
          (-a) * (advectiveJet hν a γ h l r hγ hh).fx x +
          γ * advectiveAmp hν a γ h l r hγ hh x = h x :=
  Classical.choose_spec (advectiveAmp_spec hν a γ h l r hγ hh)

theorem advectiveAmp_left {ν : ℝ} (hν : 0 < ν) (a γ : ℝ) (h : ℝ → ℝ) (l r : ℝ)
    (hγ : 0 < γ) (hh : ContinuousOn h (Icc 0 1)) :
    advectiveAmp hν a γ h l r hγ hh 0 = l := (advectiveJet_spec hν a γ h l r hγ hh).1

theorem advectiveAmp_right {ν : ℝ} (hν : 0 < ν) (a γ : ℝ) (h : ℝ → ℝ) (l r : ℝ)
    (hγ : 0 < γ) (hh : ContinuousOn h (Icc 0 1)) :
    advectiveAmp hν a γ h l r hγ hh 1 = r := (advectiveJet_spec hν a γ h l r hγ hh).2.1

theorem advectiveAmp_equation {ν : ℝ} (hν : 0 < ν) (a γ : ℝ) (h : ℝ → ℝ) (l r : ℝ)
    (hγ : 0 < γ) (hh : ContinuousOn h (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    -ν * (advectiveJet hν a γ h l r hγ hh).fxx x +
      a * (advectiveJet hν a γ h l r hγ hh).fx x +
      γ * advectiveAmp hν a γ h l r hγ hh x = h x := by
  have H := (advectiveJet_spec hν a γ h l r hγ hh).2.2 x hx
  linarith

/-- Maximum-principle bound for a modal solution. -/
theorem advectiveAmp_abs_le {ν a γ T : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h (Icc 0 1))
    (hT : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ T) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |advectiveAmp hν a γ h l r hγ hh x| ≤ max |l| |r| + T / γ := by
  let w := advectiveAmp hν a γ h l r hγ hh
  let J := advectiveJet hν a γ h l r hγ hh
  let M := max |l| |r| + T / γ
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (div_nonneg hT0 hγ.le)
  have hsource (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : |h z| ≤ γ * M := by
    have hγM : γ * M = γ * max |l| |r| + T := by
      dsimp [M]
      field_simp [hγ.ne']
    rw [hγM]
    exact (hT z hz).trans (le_add_of_nonneg_left (mul_nonneg hγ.le ((abs_nonneg _).trans (le_max_left _ _))))
  have heq (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      -ν * J.fxx z - (-a) * J.fx z + γ * w z = h z :=
    (advectiveJet_spec hν a γ h l r hγ hh).2.2 z hz
  have hu : IsDriftLinearDirichlet M7a1D.Domain1D.unit ν (fun _ => -a) (fun _ => γ) h l r w :=
    advectiveAmp_spec hν a γ h l r hγ hh
  have hlo : -M ≤ w x := by
    let L := StrongSpaceC2On.constant M7a1D.Domain1D.unit (-M)
    have hc := elliptic_1d_drift_weak_comparison (D := M7a1D.Domain1D.unit)
      (ν := ν) (a := fun _ => -a) (b := fun _ => γ) hν continuousOn_const
      (fun _ _ => hγ.le) L J
      (hends := ⟨by
        change -M ≤ w 0
        change -M ≤ advectiveAmp hν a γ h l r hγ hh 0
        rw [advectiveAmp_left hν a γ h l r hγ hh]
        exact (abs_le.mp ((le_max_left |l| |r|).trans
          (le_add_of_nonneg_right (div_nonneg hT0 hγ.le)))).1,
        by
          change -M ≤ w 1
          change -M ≤ advectiveAmp hν a γ h l r hγ hh 1
          rw [advectiveAmp_right hν a γ h l r hγ hh]
          exact (abs_le.mp ((le_max_right |l| |r|).trans
            (le_add_of_nonneg_right (div_nonneg hT0 hγ.le)))).1⟩)
      (hres := fun z hz => by
        change -ν * (0 : ℝ) - (-a) * (0 : ℝ) + γ * (-M) ≤
          -ν * J.fxx z - (-a) * J.fx z + γ * w z
        simp only [mul_zero, sub_self, zero_add]
        rw [heq z hz]
        linarith [neg_le_abs (h z), hsource z (Ioo_subset_Icc_self hz)])
    exact hc x hx
  have hhi : w x ≤ M := by
    let U := StrongSpaceC2On.constant M7a1D.Domain1D.unit M
    have hc := elliptic_1d_drift_weak_comparison (D := M7a1D.Domain1D.unit)
      (ν := ν) (a := fun _ => -a) (b := fun _ => γ) hν continuousOn_const
      (fun _ _ => hγ.le) J U
      (hends := ⟨by
        change w 0 ≤ M
        change advectiveAmp hν a γ h l r hγ hh 0 ≤ M
        rw [advectiveAmp_left hν a γ h l r hγ hh]
        exact (abs_le.mp ((le_max_left |l| |r|).trans
          (le_add_of_nonneg_right (div_nonneg hT0 hγ.le)))).2,
        by
          change w 1 ≤ M
          change advectiveAmp hν a γ h l r hγ hh 1 ≤ M
          rw [advectiveAmp_right hν a γ h l r hγ hh]
          exact (abs_le.mp ((le_max_right |l| |r|).trans
            (le_add_of_nonneg_right (div_nonneg hT0 hγ.le)))).2⟩)
      (hres := fun z hz => by
        change -ν * J.fxx z - (-a) * J.fx z + γ * w z ≤
          -ν * (0 : ℝ) - (-a) * (0 : ℝ) + γ * M
        simp only [mul_zero, sub_self, zero_add]
        rw [heq z hz]
        exact (le_abs_self (h z)).trans (hsource z (Ioo_subset_Icc_self hz)))
    exact hc x hx
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Second-derivative interpolation on any subinterval of the unit interval. -/
theorem strong_first_derivative_bound {w : ℝ → ℝ} (J : StrongSpaceC2On M7a1D.Domain1D.unit w)
    {a b M₀ M₂ : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h0 : ∀ z ∈ Icc (0 : ℝ) 1, |w z| ≤ M₀)
    (h2 : ∀ z ∈ Icc (0 : ℝ) 1, |J.fxx z| ≤ M₂) {x : ℝ} (hx : x ∈ Icc a b) :
    |J.fx x| ≤ 2 * M₀ / (b - a) + (b - a) * M₂ := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩
  have hi : Ioo a b ⊆ M7a1D.Domain1D.unit.interior := fun z hz =>
    ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope w J.fx hab
    (J.continuousOn.mono hsub) (fun t ht => (J.toSpaceJet2On.interior_deriv t (hi ht)).1)
  have hz0 : z ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hz)
  have hpoint : |J.fx z| ≤ 2 * M₀ / (b - a) := by
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hab)]
    apply (div_le_div_of_nonneg_right _ (sub_pos.mpr hab).le)
    exact (abs_sub _ _).trans (by linarith [h0 b (hsub ⟨hab.le, le_rfl⟩), h0 a (hsub ⟨le_rfl, hab.le⟩)])
  have hdiff : |J.fx x - J.fx z| ≤ M₂ * |x - z| := by
    rcases le_total z x with hzx | hxz
    · have H := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := J.fx) (f' := J.fxx) (a := z) (b := x) (C := M₂)
        (fun t ht => by
          have hd := J.deriv2 t (hsub (Icc_subset_Icc hz.1.le hx.2 ht))
          change HasDerivWithinAt J.fx (J.fxx t) (Icc 0 1) t at hd
          exact hd.mono (Icc_subset_Icc (ha.trans hz.1.le) (hx.2.trans hb)))
        (fun t ht => (Real.norm_eq_abs _).trans_le
          (h2 t (hsub (Icc_subset_Icc hz.1.le hx.2 (Ico_subset_Icc_self ht)))))
        x ⟨hzx, le_rfl⟩
      rw [Real.norm_eq_abs] at H
      calc
        |J.fx x - J.fx z| ≤ M₂ * (x - z) := H
        _ = M₂ * |x - z| := by rw [abs_of_nonneg (sub_nonneg.mpr hzx)]
    · have H := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := J.fx) (f' := J.fxx) (a := x) (b := z) (C := M₂)
        (fun t ht => by
          have hd := J.deriv2 t (hsub (Icc_subset_Icc hx.1 hz.2.le ht))
          change HasDerivWithinAt J.fx (J.fxx t) (Icc 0 1) t at hd
          exact hd.mono (Icc_subset_Icc (ha.trans hx.1) (hz.2.le.trans hb)))
        (fun t ht => (Real.norm_eq_abs _).trans_le
          (h2 t (hsub (Icc_subset_Icc hx.1 hz.2.le (Ico_subset_Icc_self ht)))))
        z ⟨hxz, le_rfl⟩
      rw [Real.norm_eq_abs] at H
      calc
        |J.fx x - J.fx z| = |J.fx z - J.fx x| := abs_sub_comm _ _
        _ ≤ M₂ * (z - x) := H
        _ = M₂ * |x - z| := by rw [abs_of_nonpos (sub_nonpos.mpr hxz)]; ring
  have hlen : |x - z| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩
  calc
    |J.fx x| ≤ |J.fx z| + |J.fx x - J.fx z| := by
      calc
        |J.fx x| = |J.fx z + (J.fx x - J.fx z)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * M₀ / (b - a) + M₂ * |x - z| := add_le_add hpoint hdiff
    _ ≤ 2 * M₀ / (b - a) + (b - a) * M₂ := by
      have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (h2 x (hsub hx))
      nlinarith

/-- The short-interval version used to absorb arbitrary constant drift. -/
theorem strong_first_derivative_bound_short {w : ℝ → ℝ}
    (J : StrongSpaceC2On M7a1D.Domain1D.unit w) {η M₀ M₂ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1)
    (h0 : ∀ z ∈ Icc (0 : ℝ) 1, |w z| ≤ M₀)
    (h2 : ∀ z ∈ Icc (0 : ℝ) 1, |J.fxx z| ≤ M₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |J.fx x| ≤ 2 * M₀ / η + η * M₂ := by
  by_cases h : x ≤ 1 - η
  · have H := strong_first_derivative_bound J (a := x) (b := x + η) (by linarith) hx.1
      (by linarith) h0 h2 (x := x) ⟨le_rfl, by linarith⟩
    simpa only [add_sub_cancel_left] using H
  · have hx' : 1 - η ≤ x := by linarith
    have H := strong_first_derivative_bound J (a := 1 - η) (b := 1) (by linarith)
      (by linarith) le_rfl h0 h2 (x := x) ⟨hx', hx.2⟩
    have he : 1 - (1 - η) = η := by ring
    rw [he] at H
    exact H

/-- Short length chosen so that the drift absorbs at most half the diffusion. -/
def modalEta (ν a : ℝ) : ℝ := min 1 (ν / (2 * (|a| + 1)))

theorem modalEta_pos {ν a : ℝ} (hν : 0 < ν) : 0 < modalEta ν a :=
  lt_min zero_lt_one (div_pos hν (by positivity))

theorem modalEta_le_one (ν a : ℝ) : modalEta ν a ≤ 1 := min_le_left _ _

theorem modalEta_drift {ν a : ℝ} (hν : 0 < ν) : |a| * modalEta ν a ≤ ν / 2 := by
  have hden : 0 < 2 * (|a| + 1) := by positivity
  calc
    |a| * modalEta ν a ≤ |a| * (ν / (2 * (|a| + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg a)
    _ = (|a| / (|a| + 1)) * (ν / 2) := by field_simp
    _ ≤ 1 * (ν / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_one (by positivity)).mpr (by linarith [abs_nonneg a])
    _ = ν / 2 := one_mul _

theorem advectiveAmp_equation_closed {ν a γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -ν * (advectiveJet hν a γ h l r hγ hh).fxx x +
      a * (advectiveJet hν a γ h l r hγ hh).fx x +
      γ * advectiveAmp hν a γ h l r hγ hh x = h x := by
  let J := advectiveJet hν a γ h l r hγ hh
  let w := advectiveAmp hν a γ h l r hγ hh
  let R := fun z => -ν * J.fxx z + a * J.fx z + γ * w z
  have hR : ContinuousOn R (Icc (0 : ℝ) 1) := by
    dsimp only [R]
    have h1 : ContinuousOn (fun z => -ν * J.fxx z) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul J.continuous_fxx
    have h2 : ContinuousOn (fun z => a * J.fx z) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul J.continuousOn_fx
    have h3 : ContinuousOn (fun z => γ * w z) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul J.continuousOn
    exact (h1.add h2).add h3
  have heq (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : R z = h z :=
    advectiveAmp_equation hν a γ h l r hγ hh hz
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 := closure_Ioo zero_ne_one
  apply le_antisymm
  · exact le_on_closure (fun z hz => (heq z hz).le) (hcl ▸ hR) (hcl ▸ hh) (hcl ▸ hx)
  · exact le_on_closure (fun z hz => (heq z hz).ge) (hcl ▸ hh) (hcl ▸ hR) (hcl ▸ hx)

/-- Joint modal value, first-derivative and second-derivative envelopes.  The
constants contain only rational functions of `ν,a,γ`; no positive exponential
of `|a|/ν` occurs. -/
theorem advectiveAmp_derivative_bounds {ν a γ T B : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h (Icc 0 1))
    (hT : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ T) (hB : max |l| |r| ≤ B) :
    let J := advectiveJet hν a γ h l r hγ hh
    let M₀ := B + T / γ
    let η := modalEta ν a
    let K := 2 * |a| / η
    let M₁ := 2 * M₀ / η + η * (2 / ν * ((γ + K) * M₀ + T))
    let M₂ := 2 / ν * ((γ + K) * M₀ + T)
    (∀ x ∈ Icc (0 : ℝ) 1, |J.fx x| ≤ M₁) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |J.fxx x| ≤ M₂) := by
  let w := advectiveAmp hν a γ h l r hγ hh
  let J := advectiveJet hν a γ h l r hγ hh
  let M₀ := B + T / γ
  let η := modalEta ν a
  let K := 2 * |a| / η
  let M₂ := 2 / ν * ((γ + K) * M₀ + T)
  have hη : 0 < η := modalEta_pos hν
  have hη1 : η ≤ 1 := modalEta_le_one ν a
  have h0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |w x| ≤ M₀ :=
    (advectiveAmp_abs_le hν hγ h l r hh hT hx).trans (add_le_add hB le_rfl)
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (f := fun x => |J.fxx x|) ⟨0, le_rfl, zero_le_one⟩ J.continuous_fxx.abs
  let Z := |J.fxx z|
  have hZ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |J.fxx x| ≤ Z := hmax hx
  have hQ : |J.fx z| ≤ 2 * M₀ / η + η * Z :=
    strong_first_derivative_bound_short J hη hη1 h0 hZ hz
  have heq := advectiveAmp_equation_closed (a := a) hν hγ h l r hh hz
  have hmain : ν * Z = |a * J.fx z + γ * w z - h z| := by
    have heq' : ν * J.fxx z = a * J.fx z + γ * w z - h z := by
      dsimp only [J, w]
      linarith [heq]
    calc
      ν * Z = |ν * J.fxx z| := by dsimp [Z]; rw [abs_mul, abs_of_pos hν]
      _ = |a * J.fx z + γ * w z - h z| := congrArg abs heq'
  have hraw : ν * Z ≤ |a| * |J.fx z| + γ * |w z| + T := by
    rw [hmain]
    calc
      |a * J.fx z + γ * w z - h z| ≤ |a * J.fx z| + |γ * w z| + |h z| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |a| * |J.fx z| + γ * |w z| + |h z| := by
        rw [abs_mul, abs_mul, abs_of_pos hγ]
      _ ≤ _ := add_le_add le_rfl (hT z hz)
  have hraw2 : ν * Z ≤ γ * M₀ + |a| * (2 * M₀ / η + η * Z) + T := by
    calc
      _ ≤ |a| * |J.fx z| + γ * |w z| + T := hraw
      _ ≤ |a| * (2 * M₀ / η + η * Z) + γ * M₀ + T := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQ (abs_nonneg a))
          (mul_le_mul_of_nonneg_left (h0 z hz) hγ.le)) le_rfl
      _ = _ := by ring
  have hηa := modalEta_drift (a := a) hν
  have hid : |a| * (2 * M₀ / η + η * Z) = K * M₀ + |a| * η * Z := by
    dsimp [K]
    field_simp [hη.ne']
  rw [hid] at hraw2
  have hηZ := mul_le_mul_of_nonneg_right hηa (abs_nonneg (J.fxx z))
  have hZ2 : Z ≤ M₂ := by
    dsimp [M₂]
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    nlinarith [hraw2, hηZ]
  constructor
  · intro x hx
    exact strong_first_derivative_bound_short J hη hη1 h0 (fun t ht => (hZ t ht).trans hZ2) hx
  · intro x hx
    exact (hZ x hx).trans hZ2

section Bounds

variable (D : Raw)

def rate (ε c : ℝ) (k : ℕ) : ℝ := c + ε ^ 2 * (k : ℝ) ^ 2

def w (ε a c : ℝ) (he : 0 < ε) (hc : 0 < c) (k : ℕ) : ℝ → ℝ :=
  advectiveAmp (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
    (by unfold rate; positivity) (D.cont k)

def M₀ (ε _a c : ℝ) (k : ℕ) := D.B k + D.T k / rate ε c k

def M₂ (ε a c : ℝ) (k : ℕ) :=
  2 / ε ^ 2 * ((rate ε c k + 2 * |a| / modalEta (ε ^ 2) a) * M₀ D ε a c k + D.T k)

def M₁ (ε a c : ℝ) (k : ℕ) :=
  2 * M₀ D ε a c k / modalEta (ε ^ 2) a + modalEta (ε ^ 2) a * M₂ D ε a c k

theorem posT (k : ℕ) : 0 ≤ D.T k := (abs_nonneg _).trans (D.srcB k 0 ⟨le_rfl, zero_le_one⟩)
theorem posB (k : ℕ) : 0 ≤ D.B k := (abs_nonneg _).trans (D.leftB k)

theorem rate_pos {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (k : ℕ) : 0 < rate ε c k := by
  unfold rate
  positivity

variable {ε a c : ℝ} (he : 0 < ε) (hc : 0 < c)
include he hc

def wx (ε a c : ℝ) (he : 0 < ε) (hc : 0 < c) (k : ℕ) : ℝ → ℝ :=
  (advectiveJet (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
    (rate_pos he hc k) (D.cont k)).fx

def wxx (ε a c : ℝ) (he : 0 < ε) (hc : 0 < c) (k : ℕ) : ℝ → ℝ :=
  (advectiveJet (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
    (rate_pos he hc k) (D.cont k)).fxx

theorem b0 (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |w D ε a c he hc k x| ≤ M₀ D ε a c k := by
  have H := advectiveAmp_abs_le (a := a) (pow_pos he 2) (rate_pos he hc k) (D.src k) (D.l k) (D.r k)
    (D.cont k) (D.srcB k) hx
  exact H.trans (add_le_add (max_le (D.leftB k) (D.rightB k)) le_rfl)

theorem b1 (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |wx D ε a c he hc k x| ≤ M₁ D ε a c k := by
  have H := advectiveAmp_derivative_bounds (a := a) (pow_pos he 2) (rate_pos he hc k)
    (D.src k) (D.l k) (D.r k) (D.cont k) (D.srcB k) (max_le (D.leftB k) (D.rightB k))
  simpa only [wx, M₁, M₀, M₂] using H.1 x hx

theorem b2 (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |wxx D ε a c he hc k x| ≤ M₂ D ε a c k := by
  have H := advectiveAmp_derivative_bounds (a := a) (pow_pos he 2) (rate_pos he hc k)
    (D.src k) (D.l k) (D.r k) (D.cont k) (D.srcB k) (max_le (D.leftB k) (D.rightB k))
  simpa only [wxx, M₂, M₀] using H.2 x hx

theorem M₂_expand (k : ℕ) :
    M₂ D ε a c k = 2 / ε ^ 2 *
      ((rate ε c k + 2 * |a| / modalEta (ε ^ 2) a) * D.B k + 2 * D.T k +
        (2 * |a| / modalEta (ε ^ 2) a) * D.T k / rate ε c k) := by
  unfold M₂ M₀
  have hν := (pow_pos he 2).ne'
  have hγ := (rate_pos he hc k).ne'
  field_simp
  ring

theorem mass0 (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (ht : Summable fun k => v k * D.T k)
    (hb : Summable fun k : ℕ => v k * ((1 + (k : ℝ) ^ 2) * D.B k)) :
    Summable (fun k => v k * M₀ D ε a c k) ∧
      Summable (fun k : ℕ => v k * ((k : ℝ) ^ 2 * M₀ D ε a c k)) := by
  have hmain : Summable (fun k : ℕ => v k * ((1 + (k : ℝ) ^ 2) * M₀ D ε a c k)) := by
    refine Summable.of_norm_bounded (hb.add (ht.mul_left (1 / c + 1 / ε ^ 2))) fun k => ?_
    have hγ := rate_pos he hc k
    have hM0 : 0 ≤ M₀ D ε a c k := add_nonneg (posB D k) (div_nonneg (posT D k) hγ.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hv k) (mul_nonneg (by positivity) hM0))]
    have hr : (1 + (k : ℝ) ^ 2) / rate ε c k ≤ 1 / c + 1 / ε ^ 2 := by
      rw [add_div]
      refine add_le_add (div_le_div_of_nonneg_left zero_le_one hc
        (le_add_of_nonneg_right (by positivity))) ?_
      rw [div_le_div_iff₀ hγ (pow_pos he 2)]
      unfold rate
      linarith
    calc
      v k * ((1 + (k : ℝ) ^ 2) * M₀ D ε a c k) =
          v k * ((1 + (k : ℝ) ^ 2) * D.B k) +
            v k * D.T k * ((1 + (k : ℝ) ^ 2) / rate ε c k) := by
        unfold M₀
        ring
      _ ≤ v k * ((1 + (k : ℝ) ^ 2) * D.B k) + (1 / c + 1 / ε ^ 2) * (v k * D.T k) := by
        apply add_le_add le_rfl
        rw [mul_comm (1 / c + 1 / ε ^ 2)]
        exact mul_le_mul_of_nonneg_left hr (mul_nonneg (hv k) (posT D k))
  have h0 : Summable (fun k => v k * M₀ D ε a c k) := by
    refine Summable.of_norm_bounded hmain fun k => ?_
    have hM0 : 0 ≤ M₀ D ε a c k := add_nonneg (posB D k) (div_nonneg (posT D k) (rate_pos he hc k).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hv k) hM0)]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hM0 (le_add_of_nonneg_right (sq_nonneg _))) (hv k)
  exact ⟨h0, (hmain.sub h0).congr fun k => by ring⟩

theorem mass (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (ht : Summable fun k => v k * D.T k)
    (hb : Summable fun k : ℕ => v k * ((1 + (k : ℝ) ^ 2) * D.B k)) :
    Summable (fun k => v k * M₀ D ε a c k) ∧
      Summable (fun k : ℕ => v k * ((k : ℝ) ^ 2 * M₀ D ε a c k)) ∧
      Summable (fun k => v k * M₁ D ε a c k) ∧ Summable (fun k => v k * M₂ D ε a c k) := by
  let K := 2 * |a| / modalEta (ε ^ 2) a
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (abs_nonneg a)) (modalEta_pos (pow_pos he 2)).le
  have hB : Summable fun k => v k * ((rate ε c k + K) * D.B k) := by
    refine Summable.of_norm_bounded (hb.mul_left (c + K + ε ^ 2)) fun k => ?_
    have hnonneg : 0 ≤ v k * ((rate ε c k + K) * D.B k) :=
      mul_nonneg (hv k) (mul_nonneg (add_nonneg (rate_pos he hc k).le hK) (posB D k))
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hk : (k : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by linarith
    have hkv := mul_le_mul_of_nonneg_left hk (mul_nonneg (hv k)
      (mul_nonneg (sq_nonneg (ε : ℝ)) (posB D k)))
    unfold rate
    nlinarith [mul_nonneg (hv k) (mul_nonneg (add_nonneg hc.le hK) (posB D k))]
  have hT : Summable fun k => v k * (2 * D.T k + K * D.T k / rate ε c k) := by
    refine Summable.of_norm_bounded (ht.mul_left (2 + K / c)) fun k => ?_
    have hnonneg : 0 ≤ v k * (2 * D.T k + K * D.T k / rate ε c k) :=
      mul_nonneg (hv k) (add_nonneg (mul_nonneg (by norm_num) (posT D k))
        (div_nonneg (mul_nonneg hK (posT D k)) (rate_pos he hc k).le))
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hr : D.T k / rate ε c k ≤ D.T k / c :=
      div_le_div_of_nonneg_left (posT D k) hc (le_add_of_nonneg_right (by positivity))
    have hr' := mul_le_mul_of_nonneg_left hr hK
    have hr'' := mul_le_mul_of_nonneg_left hr' (hv k)
    calc
      v k * (2 * D.T k + K * D.T k / rate ε c k) =
          2 * (v k * D.T k) + v k * (K * (D.T k / rate ε c k)) := by ring
      _ ≤ 2 * (v k * D.T k) + v k * (K * (D.T k / c)) := add_le_add le_rfl hr''
      _ = (2 + K / c) * (v k * D.T k) := by ring
  have h2 : Summable (fun k => v k * M₂ D ε a c k) := by
    have H := (hB.add hT).mul_left (2 / ε ^ 2)
    refine H.congr fun k => ?_
    rw [M₂_expand D he hc]
    dsimp [K]
    ring
  obtain ⟨h0, hk0⟩ := mass0 D he hc v hv ht hb
  have h1 : Summable (fun k => v k * M₁ D ε a c k) := by
    exact ((h0.mul_left (2 / modalEta (ε ^ 2) a)).add (h2.mul_left (modalEta (ε ^ 2) a))).congr
      fun k => by unfold M₁; ring
  exact ⟨h0, hk0, h1, h2⟩

theorem pureMass : Summable (M₀ D ε a c) ∧ Summable (fun k : ℕ => (k : ℝ) ^ 2 * M₀ D ε a c k) ∧
    Summable (M₁ D ε a c) ∧ Summable (M₂ D ε a c) := by
  simpa only [one_mul] using mass D he hc (fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [one_mul] using D.srcSum) (by simpa only [one_mul] using D.traceSum)

theorem firstMass : Summable (fun k : ℕ => (k : ℝ) * M₀ D ε a c k) := by
  obtain ⟨h, t, _⟩ := pureMass D he hc
  refine Summable.of_norm_bounded (h.add t) fun k => ?_
  have p : 0 ≤ M₀ D ε a c k := (abs_nonneg _).trans (b0 D he hc k 0 ⟨le_rfl, zero_le_one⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) p), ← one_mul (M₀ D ε a c k)]
  nlinarith [mul_le_mul_of_nonneg_right
    (show (k : ℝ) ≤ 1 + (k : ℝ) ^ 2 by nlinarith [sq_nonneg ((k : ℝ) - 1)]) p]

end Bounds

section Jet

theorem csDxOn (δ : ℝ) {a b : ℕ → ℝ → ℝ} {N : ℕ → ℝ} (hN : Summable N)
    (hb : ∀ k x, x ∈ Icc (0 : ℝ) 1 → |b k x| ≤ N k)
    (hd : ∀ k x, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt (a k) (b k x) x)
    {M : ℕ → ℝ} (hM : Summable M) (ha : ∀ k x, x ∈ Icc (0 : ℝ) 1 → |a k x| ≤ M k)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => StripSeries.cs δ a z y) (StripSeries.cs δ b x y) x :=
  StripSeries.normal (fun k z => a k z * cos (k * y - δ)) (fun k z => b k z * cos (k * y - δ))
    N hN (fun k z hz => (hd k z hz).mul_const _)
    (fun k z hz => (StripSeries.cosBound _ _).trans (hb k z (Ioo_subset_Icc_self hz))) hx
    (StripSeries.csSum δ (a := a) hM (fun k => ha k x (Ioo_subset_Icc_self hx)) y)

theorem csCOn (δ : ℝ) {a : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (ha : ∀ k x, x ∈ Icc (0 : ℝ) 1 → |a k x| ≤ M k)
    (ht : ∀ k, ContinuousOn (a k) (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p : ℝ × ℝ => StripSeries.cs δ a p.1 p.2) unitStrip.closed := by
  refine continuousOn_tsum (f := fun k (p : ℝ × ℝ) => a k p.1 * cos (k * p.2 - δ))
    (fun k => (((ht k).comp continuousOn_fst (fun _ hp => hp.1)).mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).sub continuous_const)).continuousOn))
    hM (fun k p hp => ?_)
  exact (Real.norm_eq_abs _).trans_le ((StripSeries.cosBound _ _).trans (ha k _ hp.1))

variable (δ : ℝ) (D : Raw)

def wyy (ε a c : ℝ) (he : 0 < ε) (hc : 0 < c) (k : ℕ) (x : ℝ) :=
  -(k : ℝ) ^ 2 * w D ε a c he hc k x

def u (ε a c : ℝ) (he : 0 < ε) (hc : 0 < c) :=
  StripSeries.cs δ (w D ε a c he hc)

variable {ε a c : ℝ} (he : 0 < ε) (hc : 0 < c)
include he hc

theorem dx {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => u δ D ε a c he hc z y) (StripSeries.cs δ (wx D ε a c he hc) x y) x :=
  csDxOn δ (pureMass D he hc).2.2.1 (b1 D he hc)
    (fun k z hz => ((advectiveJet (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
      (rate_pos he hc k) (D.cont k)).toSpaceJet2On.interior_deriv z hz).1)
    (pureMass D he hc).1 (b0 D he hc) hx y

theorem dxx {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => StripSeries.cs δ (wx D ε a c he hc) z y)
      (StripSeries.cs δ (wxx D ε a c he hc) x y) x :=
  csDxOn δ (pureMass D he hc).2.2.2 (b2 D he hc)
    (fun k z hz => ((advectiveJet (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
      (rate_pos he hc k) (D.cont k)).toSpaceJet2On.interior_deriv z hz).2)
    (pureMass D he hc).2.2.1 (b1 D he hc) hx y

theorem dy {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (u δ D ε a c he hc x) (StripSeries.sy δ (w D ε a c he hc) x y) y :=
  StripSeries.csDy δ (a := w D ε a c he hc) (pureMass D he hc).1 (firstMass D he hc)
    (fun k => b0 D he hc k x hx) y

theorem yyBound (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |wyy D ε a c he hc k x| ≤ (k : ℝ) ^ 2 * M₀ D ε a c k := by
  rw [wyy, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b0 D he hc k x hx) (sq_nonneg _)

theorem dy2 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (StripSeries.sy δ (w D ε a c he hc) x)
      (StripSeries.cs δ (wyy D ε a c he hc) x y) y := by
  refine hasDerivAt_tsum (g := fun k z => w D ε a c he hc k x * (-sin (k * z - δ) * k))
    (g' := fun k z => wyy D ε a c he hc k x * cos (k * z - δ)) (y₀ := 0)
    (pureMass D he hc).2.1 (fun k z => ?_)
    (fun k z => (Real.norm_eq_abs _).trans_le
      ((StripSeries.cosBound _ _).trans (yyBound D he hc k x hx)))
    (Summable.of_norm_bounded (firstMass D he hc) fun k => (Real.norm_eq_abs _).trans_le
      (StripSeries.sinBound δ k 0 (b0 D he hc k x hx))) y
  exact (((((hasDerivAt_id' z).const_mul (k : ℝ)).sub_const δ).sin.neg.mul_const (k : ℝ)).const_mul
    (w D ε a c he hc k x)).congr_deriv (by unfold wyy; ring)

theorem uC : ContinuousOn (fun p : ℝ × ℝ => u δ D ε a c he hc p.1 p.2) unitStrip.closed :=
  csCOn δ (pureMass D he hc).1 (b0 D he hc) (fun k =>
    (advectiveJet (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
      (rate_pos he hc k) (D.cont k)).continuousOn)

theorem uxC : ContinuousOn (fun p : ℝ × ℝ =>
    StripSeries.cs δ (wx D ε a c he hc) p.1 p.2) unitStrip.closed :=
  csCOn δ (pureMass D he hc).2.2.1 (b1 D he hc) (fun k =>
    (advectiveJet (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
      (rate_pos he hc k) (D.cont k)).continuousOn_fx)

theorem tracesDx (y : ℝ) :
    HasDerivWithinAt (fun z => u δ D ε a c he hc z y)
      (StripSeries.cs δ (wx D ε a c he hc) 0 y) (Icc 0 1) 0 ∧
    HasDerivWithinAt (fun z => u δ D ε a c he hc z y)
      (StripSeries.cs δ (wx D ε a c he hc) 1 y) (Icc 0 1) 1 :=
  StripSeries.ends (a := fun z => u δ D ε a c he hc z y)
    (b := fun z => StripSeries.cs δ (wx D ε a c he hc) z y)
    (StripSeries.sliceC (v := u δ D ε a c he hc) (uC δ D he hc) y)
    (StripSeries.sliceC (v := StripSeries.cs δ (wx D ε a c he hc)) (uxC δ D he hc) y)
    (fun _ hx => dx δ D he hc hx y)

def jet : StripEllipticJet2D unitStrip (u δ D ε a c he hc) where
  ux := StripSeries.cs δ (wx D ε a c he hc)
  uxx := StripSeries.cs δ (wxx D ε a c he hc)
  uy := StripSeries.sy δ (w D ε a c he hc)
  uyy := StripSeries.cs δ (wyy D ε a c he hc)
  dx _ y h := dx δ D he hc h.1 y
  dxx _ y h := dxx δ D he hc h.1 y
  dy _ y h := dy δ D he hc (Ioo_subset_Icc_self h.1) y
  dyy _ y h := dy2 δ D he hc (Ioo_subset_Icc_self h.1) y
  left y := (tracesDx δ D he hc y).1
  right y := (tracesDx δ D he hc y).2
  continuousOn := uC δ D he hc
  periodicY x _ := StripSeries.csPeriodic δ _ x

end Jet

section Solution

/-- The advective strip problem in the public `+b1*u_x` sign convention. -/
def problem {ε : ℝ} (he : 0 < ε) (a c : ℝ) (F : ℝ → ℝ → ℝ) :=
  advectiveProblem unitStrip (pow_pos he 2) (pow_pos he 2) (fun _ _ => a) (fun _ _ => 0)
    (fun _ _ => c) F

def combine (C N : Raw) (ε a c : ℝ) (he : 0 < ε) (hc : 0 < c) (x y : ℝ) : ℝ :=
  u 0 C ε a c he hc x y + u (π / 2) N ε a c he hc x y

def pairJet (C N : Raw) {ε a c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    StripEllipticJet2D unitStrip (combine C N ε a c he hc) :=
  let U := jet 0 C he hc
  let V := jet (π / 2) N he hc
  { ux := fun x y => U.ux x y + V.ux x y
    uxx := fun x y => U.uxx x y + V.uxx x y
    uy := fun x y => U.uy x y + V.uy x y
    uyy := fun x y => U.uyy x y + V.uyy x y
    dx := fun x y h => (U.dx x y h).add (V.dx x y h)
    dxx := fun x y h => (U.dxx x y h).add (V.dxx x y h)
    dy := fun x y h => (U.dy x y h).add (V.dy x y h)
    dyy := fun x y h => (U.dyy x y h).add (V.dyy x y h)
    left := fun y => (U.left y).add (V.left y)
    right := fun y => (U.right y).add (V.right y)
    continuousOn := U.continuousOn.add V.continuousOn
    periodicY := fun x hx y => congrArg₂ (· + ·) (U.periodicY x hx y) (V.periodicY x hx y) }

variable {ε a c : ℝ} (he : 0 < ε) (hc : 0 < c)
include he hc

theorem modalEquation (δ : ℝ) (D : Raw) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasSum (fun k : ℕ => D.src k x * cos (k * y - δ))
      (-ε ^ 2 * StripSeries.cs δ (wxx D ε a c he hc) x y +
        a * StripSeries.cs δ (wx D ε a c he hc) x y -
        ε ^ 2 * StripSeries.cs δ (wyy D ε a c he hc) x y + c * u δ D ε a c he hc x y) := by
  obtain ⟨h, hy, h1, h2⟩ := pureMass D he hc
  have hxx := StripSeries.csSum δ (a := wxx D ε a c he hc) h2 (fun k => b2 D he hc k x (Ioo_subset_Icc_self hx)) y
  have hyy := StripSeries.csSum δ (a := wyy D ε a c he hc) hy
    (fun k => yyBound D he hc k x (Ioo_subset_Icc_self hx)) y
  have h0 := StripSeries.csSum δ (a := w D ε a c he hc) h
    (fun k => b0 D he hc k x (Ioo_subset_Icc_self hx)) y
  have hx1 := StripSeries.csSum δ (a := wx D ε a c he hc) h1
    (fun k => b1 D he hc k x (Ioo_subset_Icc_self hx)) y
  have t := (((hxx.hasSum.mul_left (-ε ^ 2)).add (hx1.hasSum.mul_left a)).sub
    (hyy.hasSum.mul_left (ε ^ 2))).add (h0.hasSum.mul_left c)
  refine t.congr_fun fun k => ?_
  have ode := advectiveAmp_equation (a := a) (pow_pos he 2) (rate ε c k)
    (D.src k) (D.l k) (D.r k) (rate_pos he hc k) (D.cont k) hx
  change -ε ^ 2 * wxx D ε a c he hc k x + a * wx D ε a c he hc k x +
    rate ε c k * w D ε a c he hc k x = D.src k x at ode
  rw [← ode]
  unfold wyy rate
  ring

theorem modalTraces (δ : ℝ) (D : Raw) (y : ℝ) :
    HasSum (fun k : ℕ => D.l k * cos (k * y - δ)) (u δ D ε a c he hc 0 y) ∧
    HasSum (fun k : ℕ => D.r k * cos (k * y - δ)) (u δ D ε a c he hc 1 y) := by
  have t (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :=
    (StripSeries.csSum δ (a := w D ε a c he hc) (pureMass D he hc).1
      (fun k => b0 D he hc k x hx) y).hasSum
  have l (k : ℕ) : w D ε a c he hc k 0 = D.l k := by
    exact advectiveAmp_left (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
      (rate_pos he hc k) (D.cont k)
  have r (k : ℕ) : w D ε a c he hc k 1 = D.r k := by
    exact advectiveAmp_right (pow_pos he 2) a (rate ε c k) (D.src k) (D.l k) (D.r k)
      (rate_pos he hc k) (D.cont k)
  constructor
  · convert t 0 ⟨le_rfl, zero_le_one⟩ using 1
    funext k
    rw [l]
    rfl
  · convert t 1 ⟨zero_le_one, le_rfl⟩ using 1
    funext k
    rw [r]
    rfl

variable {C N : Raw} {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} (data : Recovers C N F G H)
include data

theorem equation {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    let J := pairJet C N (a := a) he hc;
    -ε ^ 2 * J.uxx x y - ε ^ 2 * J.uyy x y + a * J.ux x y + c * combine C N ε a c he hc x y = F x y := by
  have t := (modalEquation (a := a) he hc 0 C hx y).add (modalEquation (a := a) he hc (π / 2) N hx y)
  simp only [sub_zero, Real.cos_sub_pi_div_two] at t
  rw [← t.unique (data.1 x (Ioo_subset_Icc_self hx) y)]
  simp only [pairJet, jet, combine]
  ring

theorem traceValues (y : ℝ) : combine C N ε a c he hc 0 y = G y ∧
    combine C N ε a c he hc 1 y = H y := by
  obtain ⟨l, r⟩ := modalTraces he hc 0 C y
  obtain ⟨s, t⟩ := modalTraces he hc (π / 2) N y
  simp only [sub_zero, Real.cos_sub_pi_div_two] at l r s t
  exact ⟨(l.add s).unique (data.2.1 y), (r.add t).unique (data.2.2 y)⟩

/-- Existence of a classical advective strip solution from recovered Fourier data. -/
theorem advective_strip_solve : StripEllipticSolution (problem he a c F) (StripSeries.edge G)
    (StripSeries.edge H) (pairJet C N (a := a) he hc) := by
  let J := pairJet C N (a := a) he hc
  refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
  · change -ε ^ 2 * J.uxx x y - ε ^ 2 * J.uyy x y + a * J.ux x y + 0 * J.uy x y +
      c * combine C N ε a c he hc x y - F x y = 0
    rw [zero_mul, add_zero]
    exact sub_eq_zero.mpr (equation he hc data hx y)
  · simpa [StripSeries.edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalLeft, unitStrip] using sub_eq_zero.mpr (traceValues he hc data y).1
  · simpa [StripSeries.edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalRight, unitStrip] using sub_eq_zero.mpr (traceValues he hc data y).2

/-- Closed-strip uniqueness among arbitrary classical jets, with no Fourier
expansion imposed on the competitor. -/
theorem advective_strip_unique {v : ℝ → ℝ → ℝ} {J : StripEllipticJet2D unitStrip v}
    (hv : StripEllipticSolution (problem he a c F) (StripSeries.edge G) (StripSeries.edge H) J) :
    ∀ x ∈ unitStrip.domX.closed, ∀ y, combine C N ε a c he hc x y = v x y := by
  have hu := advective_strip_solve (a := a) he hc data
  refine strip_elliptic_uniqueness (problem he a c F) (Bl := StripSeries.edge G)
    (Br := StripSeries.edge H) ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩
    (U := pairJet C N (a := a) he hc) (V := J) ?_ ?_ (fun _ _ _ _ _ h => mul_lt_mul_of_pos_left h hc)
  · exact ⟨fun x hx y => ((hu.residual x hx y).trans (hv.residual x hx y).symm).le,
      fun y => ((hu.left y).trans (hv.left y).symm).le,
      fun y => ((hu.right y).trans (hv.right y).symm).le⟩
  · exact ⟨fun x hx y => ((hv.residual x hx y).trans (hu.residual x hx y).symm).le,
      fun y => ((hv.left y).trans (hu.left y).symm).le,
      fun y => ((hv.right y).trans (hu.right y).symm).le⟩

end Solution

theorem PolyDecay.advective_solve (D N : PolyDecay) {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ}
    {ε a c : ℝ} (he : 0 < ε) (hc : 0 < c) (data : Recovers D.raw N.raw F G H) :
    StripEllipticSolution (problem he a c F) (StripSeries.edge G) (StripSeries.edge H)
      (pairJet D.raw N.raw (a := a) he hc) :=
  advective_strip_solve (a := a) he hc data

theorem PolyDecay.advective_unique (D N : PolyDecay) {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ}
    {ε a c : ℝ} (he : 0 < ε) (hc : 0 < c) (data : Recovers D.raw N.raw F G H)
    {v : ℝ → ℝ → ℝ} {J : StripEllipticJet2D unitStrip v}
    (hv : StripEllipticSolution (problem he a c F) (StripSeries.edge G) (StripSeries.edge H) J) :
    ∀ x ∈ unitStrip.domX.closed, ∀ y, combine D.raw N.raw ε a c he hc x y = v x y :=
  advective_strip_unique (a := a) he hc data hv

end
end M6a2D.AdvectiveStrip
