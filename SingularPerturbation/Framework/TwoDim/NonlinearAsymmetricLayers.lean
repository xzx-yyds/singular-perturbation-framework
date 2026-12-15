/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.TwoDim.NonlinearComparison
import SingularPerturbation.Framework.TwoDim.WeightedFourierAlgebra

/-!
# Nonlinear asymmetric boundary layers on a periodic strip

The file proves the balanced two-sided nonlinear layer theorem, the
strong-advection outflow layer theorem, and the quasilinear barrier error
theorem from raw analytic layer data and the `Wq`-based semilinear existence
engine.  All residual estimates, boundary leaks, exponential barriers, and
comparison inequalities are proved inside this module.
-/

set_option autoImplicit false

namespace M6a2D.Nonlinear2D

open M6a2D M7a1D Set Function Real
open scoped Topology ContDiff BigOperators

noncomputable section

/-- Sum of two classical strip jets. -/
def stripJetAdd {S : Strip2D} {u v : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D S u) (V : StripEllipticJet2D S v) :
    StripEllipticJet2D S (fun x y => u x y + v x y) where
  ux x y := U.ux x y + V.ux x y
  uxx x y := U.uxx x y + V.uxx x y
  uy x y := U.uy x y + V.uy x y
  uyy x y := U.uyy x y + V.uyy x y
  dx x y h := (U.dx x y h).add (V.dx x y h)
  dxx x y h := (U.dxx x y h).add (V.dxx x y h)
  dy x y h := (U.dy x y h).add (V.dy x y h)
  dyy x y h := (U.dyy x y h).add (V.dyy x y h)
  left y := (U.left y).add (V.left y)
  right y := (U.right y).add (V.right y)
  continuousOn := U.continuousOn.add V.continuousOn
  periodicY x hx y := congrArg₂ (· + ·) (U.periodicY x hx y) (V.periodicY x hx y)

/-- Negation of a classical strip jet. -/
def stripJetNeg {S : Strip2D} {u : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D S u) :
    StripEllipticJet2D S (fun x y => -u x y) where
  ux x y := -U.ux x y
  uxx x y := -U.uxx x y
  uy x y := -U.uy x y
  uyy x y := -U.uyy x y
  dx x y h := (U.dx x y h).neg
  dxx x y h := (U.dxx x y h).neg
  dy x y h := (U.dy x y h).neg
  dyy x y h := (U.dyy x y h).neg
  left y := (U.left y).neg
  right y := (U.right y).neg
  continuousOn := U.continuousOn.neg
  periodicY x hx y := congrArg Neg.neg (U.periodicY x hx y)

/-- Difference of two classical strip jets. -/
def stripJetSub {S : Strip2D} {u v : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D S u) (V : StripEllipticJet2D S v) :
    StripEllipticJet2D S (fun x y => u x y - v x y) :=
  stripJetAdd U (stripJetNeg V)

/-- Classical strip jet for a function depending only on `x`. -/
def stripJetOfX {S : Strip2D} (f f' f'' : ℝ → ℝ)
    (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) :
    StripEllipticJet2D S (fun x _ => f x) where
  ux x _ := f' x
  uxx x _ := f'' x
  uy _ _ := 0
  uyy _ _ := 0
  dx x y _ := h1 x
  dxx x y _ := h2 x
  dy x y _ := hasDerivAt_const y (f x)
  dyy x y _ := hasDerivAt_const y (0 : ℝ)
  left y := (h1 S.domX.a).hasDerivWithinAt
  right y := (h1 S.domX.b).hasDerivWithinAt
  continuousOn := by
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
    exact (hf.comp continuous_fst).continuousOn
  periodicY _ _ _ := rfl

/-- Uniform semilinear strip data with contraction ball data and reaction
monotonicity/non-degeneracy. -/
structure SemilinearStripData (D : Domain1D) (q : ℕ) where
  c : ℝ
  c0 : ℝ
  hc : 0 < c
  hc0 : 0 < c0
  drift : ℝ → ℝ
  hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)
  F : Wq q D
  B : BoundaryModes q D
  N : Wq q D → Wq q D
  N_pt : ℝ → ℝ → ℝ → ℝ
  hN_eval : ∀ (u : Wq q D) (x y : ℝ), eval (N u) x y = N_pt x y (eval u x y)
  R : ℝ
  M : ℝ
  L : ℝ
  hR : 0 ≤ R
  hM : 0 ≤ M
  hL : 0 ≤ L
  hN_bound : ∀ u : Wq q D, ‖u‖ ≤ R → ‖N u‖ ≤ M
  hN_lip : ∀ u v : Wq q D, ‖u‖ ≤ R → ‖v‖ ≤ R →
    ‖N u - N v‖ ≤ L * ‖u - v‖
  hLinBase : bdyNorm B + (1 / c) * ‖F‖ + (1 / c) * M ≤ R
  hLc : L / c < 1
  hmono : ∀ x ∈ D.interior, ∀ y, ∀ z w : ℝ, z < w →
    c * z + N_pt x y z < c * w + N_pt x y w
  hBlower : ∀ x ∈ D.interior, ∀ y, ∀ z w : ℝ, w ≤ z →
    c0 * (z - w) ≤ (c * z + N_pt x y z) - (c * w + N_pt x y w)

/-- Total nonlinear reaction `c z + N_pt`. -/
def totalB {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (x y z : ℝ) : ℝ :=
  SD.c * z + SD.N_pt x y z

/-- Pointwise source function. -/
def totalF {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q) (x y : ℝ) : ℝ :=
  eval SD.F x y

/-- Balanced-operator residual at diffusion scaling `ε²` and drift `ε a(x)`. -/
def balancedResidual {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (ε : ℝ) (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D (stripOfDomain D) v)
    (x y : ℝ) : ℝ :=
  semilinearResidual (ν₁ := ε ^ 2) (ν₂ := ε ^ 2)
    (fun x _ => ε * SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD) v J x y

/-- Elementary exponential estimates used in layer and barrier bounds. -/
private theorem exp_neg_le_inv {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 1 / u := by
  have h : u ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    linarith
  have hmul : u * Real.exp (-u) ≤ 1 := by
    calc
      u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (u + -u) := (Real.exp_add u (-u)).symm
      _ = 1 := by simp
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hu h

private theorem exp_neg_le_two_div_sq {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 2 / u ^ 2 := by
  have h := Real.pow_div_factorial_le_exp u hu.le 2
  have h2 : u ^ 2 / 2 ≤ Real.exp u := by
    simpa only [Nat.factorial_two, Nat.cast_ofNat] using h
  have hpos : 0 < u ^ 2 := sq_pos_of_pos hu
  have hexp : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hexp hpos]
  have h2' : u ^ 2 ≤ 2 * Real.exp u := by
    have := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  simpa using h2' 

private theorem mul_exp_le_inv_exp {δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : 0 ≤ u) :
    u * Real.exp (-δ * u) ≤ 1 / (δ * Real.exp 1) := by
  let v : ℝ := δ * u
  have hv : 0 ≤ v := mul_nonneg hδ.le hu
  have h1 : v ≤ Real.exp (v - 1) := by
    have h := Real.add_one_le_exp (v - 1)
    linarith
  have h2 : Real.exp (v - 1) = Real.exp v * Real.exp (-1) := by
    rw [show v - 1 = v + -1 by ring, Real.exp_add]
  have h3 : v * Real.exp (-v) ≤ Real.exp (-1) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-v)).le
    calc
      v * Real.exp (-v) ≤ Real.exp (v - 1) * Real.exp (-v) := hmul
      _ = Real.exp v * Real.exp (-1) * Real.exp (-v) := by rw [h2]
      _ = Real.exp (-1) * (Real.exp v * Real.exp (-v)) := by ring
      _ = Real.exp (-1) := by
        rw [show Real.exp v * Real.exp (-v) = Real.exp (v + -v) by
          rw [Real.exp_add]]
        simp
  have h4 : u * Real.exp (-δ * u) = (1 / δ) * (v * Real.exp (-v)) := by
    dsimp only [v]
    field_simp [hδ.ne']
  rw [h4]
  calc
    (1 / δ) * (v * Real.exp (-v)) ≤ (1 / δ) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 1 / (δ * Real.exp 1) := by
      rw [Real.exp_neg 1]
      field_simp [hδ.ne']

/-- Raw analytic data for the balanced two-sided nonlinear layer theorem.
No residual estimate, boundary defect, or composite jet is an input field. -/
structure BalancedNonlinearLayerData {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) where
  u0 : ℝ → ℝ → ℝ
  u0Jet : StripEllipticJet2D (stripOfDomain D) u0
  houter : ∀ x ∈ D.closed, ∀ y, totalB SD x y (u0 x y) = totalF SD x y
  M_u0 : ℝ
  M_ux : ℝ
  M_uxx : ℝ
  M_uyy : ℝ
  hM_u0 : 0 ≤ M_u0
  hM_ux : 0 ≤ M_ux
  hM_uxx : 0 ≤ M_uxx
  hM_uyy : 0 ≤ M_uyy
  hu0_bound : ∀ x ∈ D.closed, ∀ y, |u0 x y| ≤ M_u0
  hux_bound : ∀ x ∈ D.closed, ∀ y, |u0Jet.ux x y| ≤ M_ux
  huxx_bound : ∀ x ∈ D.closed, ∀ y, |u0Jet.uxx x y| ≤ M_uxx
  huyy_bound : ∀ x ∈ D.closed, ∀ y, |u0Jet.uyy x y| ≤ M_uyy
  PIL : ℝ → ℝ → ℝ
  PILx : ℝ → ℝ → ℝ
  PILxx : ℝ → ℝ → ℝ
  PILy : ℝ → ℝ → ℝ
  PILyy : ℝ → ℝ → ℝ
  hPIL_dx : ∀ ξ y, 0 ≤ ξ → HasDerivAt (fun z => PIL z y) (PILx ξ y) ξ
  hPIL_dxx : ∀ ξ y, 0 ≤ ξ → HasDerivAt (fun z => PILx z y) (PILxx ξ y) ξ
  hPIL_dy : ∀ ξ y, 0 ≤ ξ → HasDerivAt (PIL ξ) (PILy ξ y) y
  hPIL_dyy : ∀ ξ y, 0 ≤ ξ → HasDerivAt (PILy ξ) (PILyy ξ y) y
  hPIL_cont : ContinuousOn (fun p : ℝ × ℝ => PIL p.1 p.2) (Set.Ici 0 ×ˢ univ)
  hPIL_periodic : ∀ ξ, Periodic (PIL ξ) (2 * Real.pi)
  hPIL_zero : ∀ y, PIL 0 y = bdyLeftFun SD.B y - u0 D.a y
  hPIL_ode : ∀ ξ y, 0 ≤ ξ →
    -PILxx ξ y + SD.drift D.a * PILx ξ y +
      totalB SD D.a y (u0 D.a y + PIL ξ y) -
      totalB SD D.a y (u0 D.a y) = 0
  PIR : ℝ → ℝ → ℝ
  PIRx : ℝ → ℝ → ℝ
  PIRxx : ℝ → ℝ → ℝ
  PIRy : ℝ → ℝ → ℝ
  PIRyy : ℝ → ℝ → ℝ
  hPIR_dx : ∀ η y, 0 ≤ η → HasDerivAt (fun z => PIR z y) (PIRx η y) η
  hPIR_dxx : ∀ η y, 0 ≤ η → HasDerivAt (fun z => PIRx z y) (PIRxx η y) η
  hPIR_dy : ∀ η y, 0 ≤ η → HasDerivAt (PIR η) (PIRy η y) y
  hPIR_dyy : ∀ η y, 0 ≤ η → HasDerivAt (PIRy η) (PIRyy η y) y
  hPIR_cont : ContinuousOn (fun p : ℝ × ℝ => PIR p.1 p.2) (Set.Ici 0 ×ˢ univ)
  hPIR_periodic : ∀ η, Periodic (PIR η) (2 * Real.pi)
  hPIR_zero : ∀ y, PIR 0 y = bdyRightFun SD.B y - u0 D.b y
  hPIR_ode : ∀ η y, 0 ≤ η →
    -PIRxx η y - SD.drift D.b * PIRx η y +
      totalB SD D.b y (u0 D.b y + PIR η y) -
      totalB SD D.b y (u0 D.b y) = 0
  κL : ℝ
  κR : ℝ
  ML : ℝ
  MR : ℝ
  hκL : 0 < κL
  hκR : 0 < κR
  hML : 0 ≤ ML
  hMR : 0 ≤ MR
  hPIL_decay : ∀ ξ y, 0 ≤ ξ → |PIL ξ y| ≤ ML * Real.exp (-κL * ξ)
  hPILx_decay : ∀ ξ y, 0 ≤ ξ → |PILx ξ y| ≤ ML * Real.exp (-κL * ξ)
  hPILyy_decay : ∀ ξ y, 0 ≤ ξ → |PILyy ξ y| ≤ ML * Real.exp (-κL * ξ)
  hPIR_decay : ∀ η y, 0 ≤ η → |PIR η y| ≤ MR * Real.exp (-κR * η)
  hPIRx_decay : ∀ η y, 0 ≤ η → |PIRx η y| ≤ MR * Real.exp (-κR * η)
  hPIRyy_decay : ∀ η y, 0 ≤ η → |PIRyy η y| ≤ MR * Real.exp (-κR * η)
  L_a : ℝ
  hL_a : 0 ≤ L_a
  hdrift_left : ∀ x ∈ D.closed, |SD.drift x - SD.drift D.a| ≤ L_a * (x - D.a)
  hdrift_right : ∀ x ∈ D.closed, |SD.drift x - SD.drift D.b| ≤ L_a * (D.b - x)
  M_a : ℝ
  hM_a : 0 ≤ M_a
  hdrift_bound : ∀ x ∈ D.closed, |SD.drift x| ≤ M_a
  R_B : ℝ
  hR_B : 0 ≤ R_B
  hRB_u0 : M_u0 ≤ R_B
  hRB_L : ML ≤ R_B
  hRB_R : MR ≤ R_B
  hRB_sum : M_u0 + ML + MR ≤ R_B
  L_Bu : ℝ
  L_mix : ℝ
  hL_Bu : 0 ≤ L_Bu
  hL_mix : 0 ≤ L_mix
  hB_lip : ∀ x ∈ D.closed, ∀ y, ∀ z1 z2 : ℝ,
    |z1| ≤ R_B → |z2| ≤ R_B →
      |totalB SD x y z1 - totalB SD x y z2| ≤ L_Bu * |z1 - z2|
  hB_mix_left : ∀ x ∈ D.closed, ∀ y, ∀ p : ℝ, |p| ≤ R_B →
    |(totalB SD x y (u0 x y + p) - totalB SD x y (u0 x y)) -
        (totalB SD D.a y (u0 D.a y + p) - totalB SD D.a y (u0 D.a y))| ≤
      L_mix * (x - D.a) * |p|
  hB_mix_right : ∀ x ∈ D.closed, ∀ y, ∀ p : ℝ, |p| ≤ R_B →
    |(totalB SD x y (u0 x y + p) - totalB SD x y (u0 x y)) -
        (totalB SD D.b y (u0 D.b y + p) - totalB SD D.b y (u0 D.b y))| ≤
      L_mix * (D.b - x) * |p|

/-- Explicit balanced composite approximation. -/
def balancedComposite {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : BalancedNonlinearLayerData SD) (ε : ℝ) (x y : ℝ) : ℝ :=
  CD.u0 x y + CD.PIL ((x - D.a) / ε) y + CD.PIR ((D.b - x) / ε) y

def balancedUx {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : BalancedNonlinearLayerData SD) (ε : ℝ) (x y : ℝ) : ℝ :=
  CD.u0Jet.ux x y + (1 / ε) * CD.PILx ((x - D.a) / ε) y -
    (1 / ε) * CD.PIRx ((D.b - x) / ε) y

def balancedUxx {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : BalancedNonlinearLayerData SD) (ε : ℝ) (x y : ℝ) : ℝ :=
  CD.u0Jet.uxx x y + (1 / ε ^ 2) * CD.PILxx ((x - D.a) / ε) y +
    (1 / ε ^ 2) * CD.PIRxx ((D.b - x) / ε) y

def balancedUy {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : BalancedNonlinearLayerData SD) (ε : ℝ) (x y : ℝ) : ℝ :=
  CD.u0Jet.uy x y + CD.PILy ((x - D.a) / ε) y + CD.PIRy ((D.b - x) / ε) y

def balancedUyy {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : BalancedNonlinearLayerData SD) (ε : ℝ) (x y : ℝ) : ℝ :=
  CD.u0Jet.uyy x y + CD.PILyy ((x - D.a) / ε) y + CD.PIRyy ((D.b - x) / ε) y

private lemma hasDerivAt_affine_left {a ε x : ℝ} :
    HasDerivAt (fun z : ℝ => (z - a) / ε) (1 / ε) x := by
  have h := ((hasDerivAt_id' x).sub_const a).div_const ε
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_affine_right {b ε x : ℝ} :
    HasDerivAt (fun z : ℝ => (b - z) / ε) (-(1 / ε)) x := by
  have h := ((hasDerivAt_id' x).const_sub b).div_const ε
  exact h.congr_deriv (by ring)

private theorem balanced_normal {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    HasDerivAt (fun z => balancedComposite SD CD ε z y) (balancedUx SD CD ε x y) x ∧
      HasDerivAt (fun z => balancedUx SD CD ε z y) (balancedUxx SD CD ε x y) x := by
  have hxI : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  have hxint : (x, y) ∈ (stripOfDomain D).interior := ⟨hx, mem_univ _⟩
  have hξ0 : 0 ≤ (x - D.a) / ε := div_nonneg (sub_nonneg.mpr hxI.1) hε.le
  have hη0 : 0 ≤ (D.b - x) / ε := div_nonneg (sub_nonneg.mpr hxI.2) hε.le
  have hL : HasDerivAt (fun z => CD.PIL ((z - D.a) / ε) y)
      (CD.PILx ((x - D.a) / ε) y * (1 / ε)) x := by
    have hcomp := (CD.hPIL_dx ((x - D.a) / ε) y hξ0).comp x
      (hasDerivAt_affine_left (a := D.a) (ε := ε) (x := x))
    exact hcomp
  have hR : HasDerivAt (fun z => CD.PIR ((D.b - z) / ε) y)
      (CD.PIRx ((D.b - x) / ε) y * (-(1 / ε))) x := by
    have hcomp := (CD.hPIR_dx ((D.b - x) / ε) y hη0).comp x
      (hasDerivAt_affine_right (b := D.b) (ε := ε) (x := x))
    exact hcomp
  have h0 := (CD.u0Jet.dx x y hxint)
  constructor
  · have hsum := (h0.add hL).add hR
    have hfun : (fun z => balancedComposite SD CD ε z y) =
        (fun z => CD.u0 z y + CD.PIL ((z - D.a) / ε) y +
          CD.PIR ((D.b - z) / ε) y) := rfl
    rw [hfun]
    convert hsum using 1
    dsimp only [balancedUx]
    field_simp [hε.ne']
    ring
  · -- second derivative in x
    have hu0xx := CD.u0Jet.dxx x y hxint
    have hLx : HasDerivAt (fun z => CD.PILx ((z - D.a) / ε) y)
        (CD.PILxx ((x - D.a) / ε) y * (1 / ε)) x := by
      have hcomp := (CD.hPIL_dxx ((x - D.a) / ε) y hξ0).comp x
        (hasDerivAt_affine_left (a := D.a) (ε := ε) (x := x))
      exact hcomp
    have hRx : HasDerivAt (fun z => CD.PIRx ((D.b - z) / ε) y)
        (CD.PIRxx ((D.b - x) / ε) y * (-(1 / ε))) x := by
      have hcomp := (CD.hPIR_dxx ((D.b - x) / ε) y hη0).comp x
        (hasDerivAt_affine_right (b := D.b) (ε := ε) (x := x))
      exact hcomp
    have hLscale : HasDerivAt (fun z => (1 / ε) * CD.PILx ((z - D.a) / ε) y)
        ((1 / ε) * (CD.PILxx ((x - D.a) / ε) y * (1 / ε))) x := hLx.const_mul (1 / ε)
    have hRscale : HasDerivAt (fun z => (1 / ε) * CD.PIRx ((D.b - z) / ε) y)
        ((1 / ε) * (CD.PIRxx ((D.b - x) / ε) y * (-(1 / ε)))) x := hRx.const_mul (1 / ε)
    have hsum := (hu0xx.add hLscale).sub hRscale
    have hfun : (fun z => balancedUx SD CD ε z y) =
        (((fun z => CD.u0Jet.ux z y) +
          fun z => (1 / ε) * CD.PILx ((z - D.a) / ε) y) -
          fun z => (1 / ε) * CD.PIRx ((D.b - z) / ε) y) := by
      funext z
      rfl
    rw [hfun]
    convert hsum using 1
    dsimp only [balancedUxx]
    field_simp [hε.ne']
    ring

private theorem balanced_tangent {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    HasDerivAt (balancedComposite SD CD ε x) (balancedUy SD CD ε x y) y ∧
      HasDerivAt (balancedUy SD CD ε x) (balancedUyy SD CD ε x y) y := by
  have hxI : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  have hxint : (x, y) ∈ (stripOfDomain D).interior := ⟨hx, mem_univ _⟩
  have hξ0 : 0 ≤ (x - D.a) / ε := div_nonneg (sub_nonneg.mpr hxI.1) hε.le
  have hη0 : 0 ≤ (D.b - x) / ε := div_nonneg (sub_nonneg.mpr hxI.2) hε.le
  have h0 := CD.u0Jet.dy x y hxint
  have hL := CD.hPIL_dy ((x - D.a) / ε) y hξ0
  have hR := CD.hPIR_dy ((D.b - x) / ε) y hη0
  constructor
  · have hsum := (h0.add hL).add hR
    have hfun : balancedComposite SD CD ε x =
        ((fun z => CD.u0 x z + CD.PIL ((x - D.a) / ε) z) +
          fun z => CD.PIR ((D.b - x) / ε) z) := by
      funext z
      rfl
    rw [hfun]
    convert hsum using 1
    dsimp only [balancedUy]
  · have h0' := CD.u0Jet.dyy x y hxint
    have hL' := CD.hPIL_dyy ((x - D.a) / ε) y hξ0
    have hR' := CD.hPIR_dyy ((D.b - x) / ε) y hη0
    have hsum := (h0'.add hL').add hR'
    have hfun : balancedUy SD CD ε x =
        ((fun z => CD.u0Jet.uy x z + CD.PILy ((x - D.a) / ε) z) +
          fun z => CD.PIRy ((D.b - x) / ε) z) := by
      funext z
      rfl
    rw [hfun]
    convert hsum using 1
    dsimp only [balancedUyy]

private theorem balanced_continuous {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD)
    {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ => balancedComposite SD CD ε p.1 p.2)
      (stripOfDomain D).closed := by
  have hu0 := CD.u0Jet.continuousOn
  have hmapL : Continuous (fun p : ℝ × ℝ => ((p.1 - D.a) / ε, p.2)) := by fun_prop
  have hmapR : Continuous (fun p : ℝ × ℝ => ((D.b - p.1) / ε, p.2)) := by fun_prop
  have hL : ContinuousOn (fun p : ℝ × ℝ => CD.PIL ((p.1 - D.a) / ε) p.2)
      (stripOfDomain D).closed := by
    refine CD.hPIL_cont.comp hmapL.continuousOn ?_
    intro p hp
    refine ⟨?_, mem_univ _⟩
    exact div_nonneg (sub_nonneg.mpr hp.1.1) hε.le
  have hR : ContinuousOn (fun p : ℝ × ℝ => CD.PIR ((D.b - p.1) / ε) p.2)
      (stripOfDomain D).closed := by
    refine CD.hPIR_cont.comp hmapR.continuousOn ?_
    intro p hp
    refine ⟨?_, mem_univ _⟩
    exact div_nonneg (sub_nonneg.mpr hp.1.2) hε.le
  exact (hu0.add hL).add hR

private theorem balanced_periodic {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD)
    (ε : ℝ) {x : ℝ} (hx : x ∈ D.closed) :
    Periodic (balancedComposite SD CD ε x) (stripOfDomain D).periodY := by
  intro y
  change balancedComposite SD CD ε x (y + 2 * Real.pi) =
    balancedComposite SD CD ε x y
  dsimp only [balancedComposite]
  have h0 : CD.u0 x (y + 2 * Real.pi) = CD.u0 x y := by
    simpa only [stripOfDomain] using CD.u0Jet.periodicY x hx y
  rw [h0, CD.hPIL_periodic ((x - D.a) / ε) y,
    CD.hPIR_periodic ((D.b - x) / ε) y]

/-- Explicit composite jet for the balanced approximation. -/
def balancedCompositeJet {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD)
    (ε : ℝ) (hε : 0 < ε) :
    StripEllipticJet2D (stripOfDomain D) (balancedComposite SD CD ε) where
  ux := balancedUx SD CD ε
  uxx := balancedUxx SD CD ε
  uy := balancedUy SD CD ε
  uyy := balancedUyy SD CD ε
  dx x y hx := (balanced_normal SD CD hε hx.1 y).1
  dxx x y hx := (balanced_normal SD CD hε hx.1 y).2
  dy x y hx := (balanced_tangent SD CD hε hx.1 y).1
  dyy x y hx := (balanced_tangent SD CD hε hx.1 y).2
  left y := by
    have hξ0 : 0 ≤ (D.a - D.a) / ε := div_nonneg (by linarith [D.hab]) hε.le
    have hη0 : 0 ≤ (D.b - D.a) / ε :=
      div_nonneg (sub_nonneg.mpr D.hab.le) hε.le
    have hu0 : HasDerivWithinAt (fun z => CD.u0 z y) (CD.u0Jet.ux D.a y)
        D.closed D.a := by simpa only [stripOfDomain] using CD.u0Jet.left y
    have hL : HasDerivWithinAt (fun z => CD.PIL ((z - D.a) / ε) y)
        (CD.PILx ((D.a - D.a) / ε) y * (1 / ε)) D.closed D.a := by
      have hinner : HasDerivWithinAt (fun z => (z - D.a) / ε) (1 / ε)
          D.closed D.a := by
        have h := ((hasDerivAt_id' D.a).sub_const D.a).div_const ε
        exact h.congr_deriv (by ring_nf) |>.hasDerivWithinAt
      exact (CD.hPIL_dx ((D.a - D.a) / ε) y hξ0).comp_hasDerivWithinAt D.a hinner
    have hR : HasDerivWithinAt (fun z => CD.PIR ((D.b - z) / ε) y)
        (CD.PIRx ((D.b - D.a) / ε) y * (-(1 / ε))) D.closed D.a := by
      have hinner : HasDerivWithinAt (fun z => (D.b - z) / ε) (-(1 / ε))
          D.closed D.a := by
        have h := ((hasDerivAt_id' D.a).const_sub D.b).div_const ε
        exact h.congr_deriv (by ring_nf) |>.hasDerivWithinAt
      exact (CD.hPIR_dx ((D.b - D.a) / ε) y hη0).comp_hasDerivWithinAt D.a hinner
    have hsum := (hu0.add hL).add hR
    have hfun : (fun z => balancedComposite SD CD ε z y) =
        ((fun z => CD.u0 z y) + fun z => CD.PIL ((z - D.a) / ε) y) +
          fun z => CD.PIR ((D.b - z) / ε) y := rfl
    rw [hfun]
    change HasDerivWithinAt (fun z => CD.u0 z y + CD.PIL ((z - D.a) / ε) y +
        CD.PIR ((D.b - z) / ε) y) (balancedUx SD CD ε D.a y) D.closed D.a
    convert hsum using 1
    dsimp only [balancedUx]
    ring_nf
  right y := by
    have hξ0 : 0 ≤ (D.b - D.a) / ε :=
      div_nonneg (sub_nonneg.mpr D.hab.le) hε.le
    have hη0 : 0 ≤ (D.b - D.b) / ε := div_nonneg (by linarith [D.hab]) hε.le
    have hu0 : HasDerivWithinAt (fun z => CD.u0 z y) (CD.u0Jet.ux D.b y)
        D.closed D.b := by simpa only [stripOfDomain] using CD.u0Jet.right y
    have hL : HasDerivWithinAt (fun z => CD.PIL ((z - D.a) / ε) y)
        (CD.PILx ((D.b - D.a) / ε) y * (1 / ε)) D.closed D.b := by
      have hinner : HasDerivWithinAt (fun z => (z - D.a) / ε) (1 / ε)
          D.closed D.b := by
        have h := ((hasDerivAt_id' D.b).sub_const D.a).div_const ε
        exact h.congr_deriv (by ring_nf) |>.hasDerivWithinAt
      exact (CD.hPIL_dx ((D.b - D.a) / ε) y hξ0).comp_hasDerivWithinAt D.b hinner
    have hR : HasDerivWithinAt (fun z => CD.PIR ((D.b - z) / ε) y)
        (CD.PIRx ((D.b - D.b) / ε) y * (-(1 / ε))) D.closed D.b := by
      have hinner : HasDerivWithinAt (fun z => (D.b - z) / ε) (-(1 / ε))
          D.closed D.b := by
        have h := ((hasDerivAt_id' D.b).const_sub D.b).div_const ε
        exact h.congr_deriv (by ring_nf) |>.hasDerivWithinAt
      exact (CD.hPIR_dx ((D.b - D.b) / ε) y hη0).comp_hasDerivWithinAt D.b hinner
    have hsum := (hu0.add hL).add hR
    have hfun : (fun z => balancedComposite SD CD ε z y) =
        ((fun z => CD.u0 z y) + fun z => CD.PIL ((z - D.a) / ε) y) +
          fun z => CD.PIR ((D.b - z) / ε) y := rfl
    rw [hfun]
    change HasDerivWithinAt (fun z => CD.u0 z y + CD.PIL ((z - D.a) / ε) y +
        CD.PIR ((D.b - z) / ε) y) (balancedUx SD CD ε D.b y) D.closed D.b
    convert hsum using 1
    dsimp only [balancedUx]
    ring_nf
  continuousOn := balanced_continuous SD CD hε
  periodicY x hx := balanced_periodic SD CD ε hx

private theorem abs_sub_le_sum (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc
    |a - b| = |a + (-b)| := by rw [sub_eq_add_neg]
    _ ≤ |a| + |-b| := abs_add_le a (-b)
    _ = |a| + |b| := by rw [abs_neg]

private theorem abs_sub_add_five_le (a b c d e f g : ℝ) :
    |a - b + c + d + e + f + g| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  have h0 : |a - b| ≤ |a| + |b| := abs_sub_le_sum a b
  have h1 : |a - b + c| ≤ |a - b| + |c| := abs_add_le (a - b) c
  have h2 : |a - b + c + d| ≤ |a - b + c| + |d| := abs_add_le ((a - b) + c) d
  have h3 : |a - b + c + d + e| ≤ |a - b + c + d| + |e| :=
    abs_add_le (((a - b) + c) + d) e
  have h4 : |a - b + c + d + e + f| ≤ |a - b + c + d + e| + |f| :=
    abs_add_le ((((a - b) + c) + d) + e) f
  have h5 : |a - b + c + d + e + f + g| ≤ |a - b + c + d + e + f| + |g| :=
    abs_add_le (((((a - b) + c) + d) + e) + f) g
  linarith

private theorem abs_sub_add_six_le (a b c d e f g h : ℝ) :
    |a - b + c + d + e + f + g + h| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| := by
  have h0 : |a - b| ≤ |a| + |b| := abs_sub_le_sum a b
  have h1 : |a - b + c| ≤ |a - b| + |c| := abs_add_le (a - b) c
  have h2 : |a - b + c + d| ≤ |a - b + c| + |d| := abs_add_le ((a - b) + c) d
  have h3 : |a - b + c + d + e| ≤ |a - b + c + d| + |e| :=
    abs_add_le (((a - b) + c) + d) e
  have h4 : |a - b + c + d + e + f| ≤ |a - b + c + d + e| + |f| :=
    abs_add_le ((((a - b) + c) + d) + e) f
  have h5 : |a - b + c + d + e + f + g| ≤ |a - b + c + d + e + f| + |g| :=
    abs_add_le (((((a - b) + c) + d) + e) + f) g
  have h6 : |a - b + c + d + e + f + g + h| ≤ |a - b + c + d + e + f + g| + |h| :=
    abs_add_le ((((((a - b) + c) + d) + e) + f) + g) h
  linarith

/-- Explicit linear residual constant for the balanced theorem. -/
def balancedK1 {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : BalancedNonlinearLayerData SD) : ℝ :=
  (CD.M_a * CD.M_ux +
    CD.L_a * CD.ML / (CD.κL * Real.exp 1) +
    CD.L_a * CD.MR / (CD.κR * Real.exp 1) +
    CD.L_mix * CD.ML / (CD.κL * Real.exp 1) +
    CD.L_mix * CD.MR / (CD.κR * Real.exp 1)) / SD.c0

/-- Explicit quadratic residual and boundary-leak constant. -/
def balancedK2 {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : BalancedNonlinearLayerData SD) : ℝ :=
  ((CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
      16 * CD.L_Bu * max
        (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
        (CD.ML / (CD.κL * (D.b - D.a)) ^ 2)) / SD.c0 +
    2 * CD.ML / (CD.κL * (D.b - D.a)) ^ 2 +
    2 * CD.MR / (CD.κR * (D.b - D.a)) ^ 2 + 1

private theorem balancedK1_nonneg {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD) :
    0 ≤ balancedK1 SD CD := by
  unfold balancedK1
  apply div_nonneg
  · have h1 : 0 ≤ CD.L_a * CD.ML / (CD.κL * Real.exp 1) :=
      div_nonneg (mul_nonneg CD.hL_a CD.hML)
        (mul_pos CD.hκL (Real.exp_pos 1)).le
    have h2 : 0 ≤ CD.L_a * CD.MR / (CD.κR * Real.exp 1) :=
      div_nonneg (mul_nonneg CD.hL_a CD.hMR)
        (mul_pos CD.hκR (Real.exp_pos 1)).le
    have h3 : 0 ≤ CD.L_mix * CD.ML / (CD.κL * Real.exp 1) :=
      div_nonneg (mul_nonneg CD.hL_mix CD.hML)
        (mul_pos CD.hκL (Real.exp_pos 1)).le
    have h4 : 0 ≤ CD.L_mix * CD.MR / (CD.κR * Real.exp 1) :=
      div_nonneg (mul_nonneg CD.hL_mix CD.hMR)
        (mul_pos CD.hκR (Real.exp_pos 1)).le
    have h0 : 0 ≤ CD.M_a * CD.M_ux := mul_nonneg CD.hM_a CD.hM_ux
    linarith
  · exact SD.hc0.le

private theorem balancedK2_pos {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD) :
    0 < balancedK2 SD CD := by
  have hLpos : 0 < D.b - D.a := sub_pos.mpr D.hab
  unfold balancedK2
  have h1 : 0 ≤ (CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) := by
    linarith [CD.hM_uxx, CD.hM_uyy, CD.hML, CD.hMR]
  have hRterm : 0 ≤ CD.MR / (CD.κR * (D.b - D.a)) ^ 2 :=
    div_nonneg CD.hMR (sq_nonneg _)
  have hLterm : 0 ≤ CD.ML / (CD.κL * (D.b - D.a)) ^ 2 :=
    div_nonneg CD.hML (sq_nonneg _)
  have hmax : 0 ≤ max (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
      (CD.ML / (CD.κL * (D.b - D.a)) ^ 2) :=
    le_trans hRterm (le_max_left _ _)
  have h2 : 0 ≤ 16 * CD.L_Bu * max
      (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
      (CD.ML / (CD.κL * (D.b - D.a)) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) CD.hL_Bu) hmax
  have h3 : 0 ≤ 2 * CD.ML / (CD.κL * (D.b - D.a)) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) CD.hML) (sq_nonneg _)
  have h4 : 0 ≤ 2 * CD.MR / (CD.κR * (D.b - D.a)) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) CD.hMR) (sq_nonneg _)
  have h5 : 0 ≤ ((CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
      16 * CD.L_Bu * max
        (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
        (CD.ML / (CD.κL * (D.b - D.a)) ^ 2)) / SD.c0 :=
    div_nonneg (by linarith) SD.hc0.le
  linarith

private lemma balanced_residual_identity {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    balancedResidual SD ε (balancedComposite SD CD ε)
        (balancedCompositeJet SD CD ε hε) x y =
      -ε ^ 2 * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y) -
        ε ^ 2 * (CD.PILyy ((x - D.a) / ε) y + CD.PIRyy ((D.b - x) / ε) y) +
        ε * SD.drift x * CD.u0Jet.ux x y +
        (SD.drift x - SD.drift D.a) * CD.PILx ((x - D.a) / ε) y +
        (SD.drift D.b - SD.drift x) * CD.PIRx ((D.b - x) / ε) y +
        ((totalB SD x y (CD.u0 x y + CD.PIL ((x - D.a) / ε) y) -
            totalB SD x y (CD.u0 x y)) -
          (totalB SD D.a y (CD.u0 D.a y + CD.PIL ((x - D.a) / ε) y) -
            totalB SD D.a y (CD.u0 D.a y))) +
        ((totalB SD x y (CD.u0 x y + CD.PIR ((D.b - x) / ε) y) -
            totalB SD x y (CD.u0 x y)) -
          (totalB SD D.b y (CD.u0 D.b y + CD.PIR ((D.b - x) / ε) y) -
            totalB SD D.b y (CD.u0 D.b y))) +
        (totalB SD x y (CD.u0 x y + CD.PIL ((x - D.a) / ε) y +
              CD.PIR ((D.b - x) / ε) y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ((x - D.a) / ε) y) -
            totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR ((D.b - x) / ε) y) -
            totalB SD x y (CD.u0 x y))) := by
  have hxcl : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  have hξ0 : 0 ≤ (x - D.a) / ε := div_nonneg (sub_nonneg.mpr hxcl.1) hε.le
  have hη0 : 0 ≤ (D.b - x) / ε := div_nonneg (sub_nonneg.mpr hxcl.2) hε.le
  have hPL := CD.hPIL_ode ((x - D.a) / ε) y hξ0
  have hPR := CD.hPIR_ode ((D.b - x) / ε) y hη0
  have hout := CD.houter x hxcl y
  have hPL' : -CD.PILxx ((x - D.a) / ε) y =
      -SD.drift D.a * CD.PILx ((x - D.a) / ε) y -
        (totalB SD D.a y (CD.u0 D.a y + CD.PIL ((x - D.a) / ε) y) -
          totalB SD D.a y (CD.u0 D.a y)) := by linarith [hPL]
  have hPR' : -CD.PIRxx ((D.b - x) / ε) y =
      SD.drift D.b * CD.PIRx ((D.b - x) / ε) y -
        (totalB SD D.b y (CD.u0 D.b y + CD.PIR ((D.b - x) / ε) y) -
          totalB SD D.b y (CD.u0 D.b y)) := by linarith [hPR]
  have hout' : totalF SD x y = totalB SD x y (CD.u0 x y) := hout.symm
  have hJuxx : (balancedCompositeJet SD CD ε hε).uxx x y =
      CD.u0Jet.uxx x y + (1 / ε ^ 2) * CD.PILxx ((x - D.a) / ε) y +
        (1 / ε ^ 2) * CD.PIRxx ((D.b - x) / ε) y := rfl
  have hJuyy : (balancedCompositeJet SD CD ε hε).uyy x y =
      CD.u0Jet.uyy x y + CD.PILyy ((x - D.a) / ε) y +
        CD.PIRyy ((D.b - x) / ε) y := rfl
  have hJux : (balancedCompositeJet SD CD ε hε).ux x y =
      CD.u0Jet.ux x y + (1 / ε) * CD.PILx ((x - D.a) / ε) y -
        (1 / ε) * CD.PIRx ((D.b - x) / ε) y := rfl
  unfold balancedResidual semilinearResidual
  rw [hJuxx, hJuyy, hJux]
  simp only [balancedComposite]
  field_simp [hε.ne']
  rw [hout']
  linear_combination hPL + hPR

private lemma balanced_residual_abs_aux {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    |balancedResidual SD ε (balancedComposite SD CD ε)
        (balancedCompositeJet SD CD ε hε) x y| ≤
      SD.c0 * (balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2) := by
  have hxcl : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  let L : ℝ := D.b - D.a
  have hLpos : 0 < L := by dsimp [L]; exact sub_pos.mpr D.hab
  let ξ : ℝ := (x - D.a) / ε
  let η : ℝ := (D.b - x) / ε
  have hξ0 : 0 ≤ ξ := div_nonneg (sub_nonneg.mpr hxcl.1) hε.le
  have hη0 : 0 ≤ η := div_nonneg (sub_nonneg.mpr hxcl.2) hε.le
  have hxEq : x - D.a = ε * ξ := by
    dsimp [ξ]; field_simp [hε.ne']
  have hbxEq : D.b - x = ε * η := by
    dsimp [η]; field_simp [hε.ne']
  have heL : Real.exp (-CD.κL * ξ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ CD.κL * ξ := mul_nonneg CD.hκL.le hξ0
    linarith
  have heR : Real.exp (-CD.κR * η) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ CD.κR * η := mul_nonneg CD.hκR.le hη0
    linarith
  have hpL_bd : |CD.PIL ξ y| ≤ CD.ML := by
    calc
      |CD.PIL ξ y| ≤ CD.ML * Real.exp (-CD.κL * ξ) := CD.hPIL_decay ξ y hξ0
      _ ≤ CD.ML * 1 := mul_le_mul_of_nonneg_left heL CD.hML
      _ = CD.ML := by ring
  have hpR_bd : |CD.PIR η y| ≤ CD.MR := by
    calc
      |CD.PIR η y| ≤ CD.MR * Real.exp (-CD.κR * η) := CD.hPIR_decay η y hη0
      _ ≤ CD.MR * 1 := mul_le_mul_of_nonneg_left heR CD.hMR
      _ = CD.MR := by ring
  have hpLx_bd : |CD.PILx ξ y| ≤ CD.ML := by
    calc
      |CD.PILx ξ y| ≤ CD.ML * Real.exp (-CD.κL * ξ) := CD.hPILx_decay ξ y hξ0
      _ ≤ CD.ML * 1 := mul_le_mul_of_nonneg_left heL CD.hML
      _ = CD.ML := by ring
  have hpRx_bd : |CD.PIRx η y| ≤ CD.MR := by
    calc
      |CD.PIRx η y| ≤ CD.MR * Real.exp (-CD.κR * η) := CD.hPIRx_decay η y hη0
      _ ≤ CD.MR * 1 := mul_le_mul_of_nonneg_left heR CD.hMR
      _ = CD.MR := by ring
  have hpLyy_bd : |CD.PILyy ξ y| ≤ CD.ML := by
    calc
      |CD.PILyy ξ y| ≤ CD.ML * Real.exp (-CD.κL * ξ) := CD.hPILyy_decay ξ y hξ0
      _ ≤ CD.ML * 1 := mul_le_mul_of_nonneg_left heL CD.hML
      _ = CD.ML := by ring
  have hpRyy_bd : |CD.PIRyy η y| ≤ CD.MR := by
    calc
      |CD.PIRyy η y| ≤ CD.MR * Real.exp (-CD.κR * η) := CD.hPIRyy_decay η y hη0
      _ ≤ CD.MR * 1 := mul_le_mul_of_nonneg_left heR CD.hMR
      _ = CD.MR := by ring
  have hpL_RB : |CD.PIL ξ y| ≤ CD.R_B := hpL_bd.trans CD.hRB_L
  have hpR_RB : |CD.PIR η y| ≤ CD.R_B := hpR_bd.trans CD.hRB_R
  have hu0_bd : |CD.u0 x y| ≤ CD.M_u0 := CD.hu0_bound x hxcl y
  have hu0_RB : |CD.u0 x y| ≤ CD.R_B := hu0_bd.trans CD.hRB_u0
  have hsum_RB : CD.M_u0 + CD.ML + CD.MR ≤ CD.R_B := CD.hRB_sum
  have h_u0pL : |CD.u0 x y + CD.PIL ξ y| ≤ CD.R_B := by
    have h := (abs_add_le (CD.u0 x y) (CD.PIL ξ y)).trans
      (add_le_add hu0_bd hpL_bd)
    linarith [CD.hMR]
  have h_u0pR : |CD.u0 x y + CD.PIR η y| ≤ CD.R_B := by
    have h := (abs_add_le (CD.u0 x y) (CD.PIR η y)).trans
      (add_le_add hu0_bd hpR_bd)
    linarith [CD.hML]
  have h_u0pLR : |CD.u0 x y + CD.PIL ξ y + CD.PIR η y| ≤ CD.R_B := by
    have h0 : |CD.u0 x y + CD.PIL ξ y| ≤ CD.M_u0 + CD.ML :=
      (abs_add_le _ _).trans (add_le_add hu0_bd hpL_bd)
    have h1 : |CD.u0 x y + CD.PIL ξ y + CD.PIR η y| ≤
        CD.M_u0 + CD.ML + CD.MR :=
      (abs_add_le _ _).trans (add_le_add h0 hpR_bd)
    linarith [CD.hRB_sum]
  have hu0_RB' : |CD.u0 x y| ≤ CD.R_B := hu0_RB
  -- term estimates
  have ht1 : |-ε ^ 2 * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)| ≤
      ε ^ 2 * (CD.M_uxx + CD.M_uyy) := by
    rw [abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hε)]
    have hsum : |CD.u0Jet.uxx x y + CD.u0Jet.uyy x y| ≤
        CD.M_uxx + CD.M_uyy :=
      (abs_add_le _ _).trans (add_le_add (CD.huxx_bound x hxcl y) (CD.huyy_bound x hxcl y))
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg ε)
  have ht2 : |ε ^ 2 * (CD.PILyy ξ y + CD.PIRyy η y)| ≤
      ε ^ 2 * (CD.ML + CD.MR) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hε)]
    have hsum : |CD.PILyy ξ y + CD.PIRyy η y| ≤ CD.ML + CD.MR :=
      (abs_add_le _ _).trans (add_le_add hpLyy_bd hpRyy_bd)
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg ε)
  have ht0 : |ε * SD.drift x * CD.u0Jet.ux x y| ≤
      ε * (CD.M_a * CD.M_ux) := by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    have hdrift := CD.hdrift_bound x hxcl
    have hux := CD.hux_bound x hxcl y
    have hprod := mul_le_mul hdrift hux (abs_nonneg _) CD.hM_a
    have hstep := mul_le_mul_of_nonneg_left hprod hε.le
    simpa only [mul_assoc] using hstep
  have hdriftL : |(SD.drift x - SD.drift D.a) * CD.PILx ξ y| ≤
      ε * (CD.L_a * CD.ML / (CD.κL * Real.exp 1)) := by
    rw [abs_mul]
    have h1 := CD.hdrift_left x hxcl
    calc
      |SD.drift x - SD.drift D.a| * |CD.PILx ξ y|
          ≤ (CD.L_a * (x - D.a)) * (CD.ML * Real.exp (-CD.κL * ξ)) :=
        mul_le_mul h1 (CD.hPILx_decay ξ y hξ0) (abs_nonneg _)
          (mul_nonneg CD.hL_a (sub_nonneg.mpr hxcl.1))
      _ = CD.L_a * CD.ML * ε * (ξ * Real.exp (-CD.κL * ξ)) := by
        rw [hxEq]; ring
      _ ≤ CD.L_a * CD.ML * ε * (1 / (CD.κL * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (mul_exp_le_inv_exp CD.hκL hξ0)
          (mul_nonneg (mul_nonneg CD.hL_a CD.hML) hε.le)
      _ = ε * (CD.L_a * CD.ML / (CD.κL * Real.exp 1)) := by ring
  have hdriftR : |(SD.drift D.b - SD.drift x) * CD.PIRx η y| ≤
      ε * (CD.L_a * CD.MR / (CD.κR * Real.exp 1)) := by
    rw [abs_mul]
    have h1 := CD.hdrift_right x hxcl
    have h1' : |SD.drift D.b - SD.drift x| ≤ CD.L_a * (D.b - x) := by
      simpa only [abs_sub_comm] using h1
    calc
      |SD.drift D.b - SD.drift x| * |CD.PIRx η y|
          ≤ (CD.L_a * (D.b - x)) * (CD.MR * Real.exp (-CD.κR * η)) :=
        mul_le_mul h1' (CD.hPIRx_decay η y hη0) (abs_nonneg _)
          (mul_nonneg CD.hL_a (sub_nonneg.mpr hxcl.2))
      _ = CD.L_a * CD.MR * ε * (η * Real.exp (-CD.κR * η)) := by
        rw [hbxEq]; ring
      _ ≤ CD.L_a * CD.MR * ε * (1 / (CD.κR * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (mul_exp_le_inv_exp CD.hκR hη0)
          (mul_nonneg (mul_nonneg CD.hL_a CD.hMR) hε.le)
      _ = ε * (CD.L_a * CD.MR / (CD.κR * Real.exp 1)) := by ring
  have hmixL : |(totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
        (totalB SD D.a y (CD.u0 D.a y + CD.PIL ξ y) - totalB SD D.a y (CD.u0 D.a y))| ≤
      ε * (CD.L_mix * CD.ML / (CD.κL * Real.exp 1)) := by
    have hm := CD.hB_mix_left x hxcl y (CD.PIL ξ y) hpL_RB
    calc
      _ ≤ CD.L_mix * (x - D.a) * |CD.PIL ξ y| := hm
      _ ≤ CD.L_mix * (x - D.a) * (CD.ML * Real.exp (-CD.κL * ξ)) :=
        mul_le_mul_of_nonneg_left (CD.hPIL_decay ξ y hξ0)
          (mul_nonneg CD.hL_mix (sub_nonneg.mpr hxcl.1))
      _ = CD.L_mix * CD.ML * ε * (ξ * Real.exp (-CD.κL * ξ)) := by
        rw [hxEq]; ring
      _ ≤ CD.L_mix * CD.ML * ε * (1 / (CD.κL * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (mul_exp_le_inv_exp CD.hκL hξ0)
          (mul_nonneg (mul_nonneg CD.hL_mix CD.hML) hε.le)
      _ = ε * (CD.L_mix * CD.ML / (CD.κL * Real.exp 1)) := by ring
  have hmixR : |(totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)) -
        (totalB SD D.b y (CD.u0 D.b y + CD.PIR η y) - totalB SD D.b y (CD.u0 D.b y))| ≤
      ε * (CD.L_mix * CD.MR / (CD.κR * Real.exp 1)) := by
    have hm := CD.hB_mix_right x hxcl y (CD.PIR η y) hpR_RB
    calc
      _ ≤ CD.L_mix * (D.b - x) * |CD.PIR η y| := hm
      _ ≤ CD.L_mix * (D.b - x) * (CD.MR * Real.exp (-CD.κR * η)) :=
        mul_le_mul_of_nonneg_left (CD.hPIR_decay η y hη0)
          (mul_nonneg CD.hL_mix (sub_nonneg.mpr hxcl.2))
      _ = CD.L_mix * CD.MR * ε * (η * Real.exp (-CD.κR * η)) := by
        rw [hbxEq]; ring
      _ ≤ CD.L_mix * CD.MR * ε * (1 / (CD.κR * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (mul_exp_le_inv_exp CD.hκR hη0)
          (mul_nonneg (mul_nonneg CD.hL_mix CD.hMR) hε.le)
      _ = ε * (CD.L_mix * CD.MR / (CD.κR * Real.exp 1)) := by ring
  -- cross term
  have hcrossdef : (totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y))) =
      (totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y + CD.PIL ξ y)) -
        (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)) := by
    ring
  have hcross_R : |(totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)))| ≤
      2 * CD.L_Bu * |CD.PIR η y| := by
    rw [hcrossdef]
    have h1 : |totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
        totalB SD x y (CD.u0 x y + CD.PIL ξ y)| ≤ CD.L_Bu * |CD.PIR η y| := by
      have hb := CD.hB_lip x hxcl y
        (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) (CD.u0 x y + CD.PIL ξ y)
        h_u0pLR h_u0pL
      have hdiff : (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          (CD.u0 x y + CD.PIL ξ y) = CD.PIR η y := by ring
      simpa only [hdiff] using hb
    have h2 : |totalB SD x y (CD.u0 x y + CD.PIR η y) -
        totalB SD x y (CD.u0 x y)| ≤ CD.L_Bu * |CD.PIR η y| := by
      have hb := CD.hB_lip x hxcl y
        (CD.u0 x y + CD.PIR η y) (CD.u0 x y) h_u0pR hu0_RB'
      have hdiff : (CD.u0 x y + CD.PIR η y) - CD.u0 x y = CD.PIR η y := by ring
      simpa only [hdiff] using hb
    calc
      _ ≤ |totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
            totalB SD x y (CD.u0 x y + CD.PIL ξ y)| +
          |totalB SD x y (CD.u0 x y + CD.PIR η y) -
            totalB SD x y (CD.u0 x y)| := abs_sub_le_sum _ _
      _ ≤ CD.L_Bu * |CD.PIR η y| + CD.L_Bu * |CD.PIR η y| := add_le_add h1 h2
      _ = 2 * CD.L_Bu * |CD.PIR η y| := by ring
  have hcross_L : |(totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)))| ≤
      2 * CD.L_Bu * |CD.PIL ξ y| := by
    have hcrossdef2 : (totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y))) =
      (totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y + CD.PIR η y)) -
        (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) := by
      ring
    rw [hcrossdef2]
    have h1 : |totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
        totalB SD x y (CD.u0 x y + CD.PIR η y)| ≤ CD.L_Bu * |CD.PIL ξ y| := by
      have hb := CD.hB_lip x hxcl y
        (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) (CD.u0 x y + CD.PIR η y)
        h_u0pLR h_u0pR
      have hdiff : (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          (CD.u0 x y + CD.PIR η y) = CD.PIL ξ y := by ring
      simpa only [hdiff] using hb
    have h2 : |totalB SD x y (CD.u0 x y + CD.PIL ξ y) -
        totalB SD x y (CD.u0 x y)| ≤ CD.L_Bu * |CD.PIL ξ y| := by
      have hb := CD.hB_lip x hxcl y
        (CD.u0 x y + CD.PIL ξ y) (CD.u0 x y) h_u0pL hu0_RB'
      have hdiff : (CD.u0 x y + CD.PIL ξ y) - CD.u0 x y = CD.PIL ξ y := by ring
      simpa only [hdiff] using hb
    calc
      _ ≤ |totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
            totalB SD x y (CD.u0 x y + CD.PIR η y)| +
          |totalB SD x y (CD.u0 x y + CD.PIL ξ y) -
            totalB SD x y (CD.u0 x y)| := abs_sub_le_sum _ _
      _ ≤ CD.L_Bu * |CD.PIL ξ y| + CD.L_Bu * |CD.PIL ξ y| := add_le_add h1 h2
      _ = 2 * CD.L_Bu * |CD.PIL ξ y| := by ring
  -- exponential midpoint bounds
  let m : ℝ := (D.a + D.b) / 2
  have hcross_bd : |(totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)))| ≤
      16 * CD.L_Bu * max
        (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) * ε ^ 2 := by
    by_cases hxle : x ≤ m
    · have hxle' : x ≤ (D.a + D.b) / 2 := by simpa only [m] using hxle
      have hη_ge : L / (2 * ε) ≤ η := by
        dsimp only [η, L]
        rw [div_le_div_iff₀ (by positivity : 0 < 2 * ε) hε]
        nlinarith [D.hab, hxle']
      have hposu : 0 < CD.κR * L / (2 * ε) :=
        div_pos (mul_pos CD.hκR hLpos) (by positivity)
      have hexpR : Real.exp (-CD.κR * η) ≤ 2 / (CD.κR * L / (2 * ε)) ^ 2 := by
        have harg : -CD.κR * η ≤ -(CD.κR * L / (2 * ε)) := by
          have : CD.κR * (L / (2 * ε)) ≤ CD.κR * η :=
            mul_le_mul_of_nonneg_left hη_ge CD.hκR.le
          have heq : CD.κR * (L / (2 * ε)) = CD.κR * L / (2 * ε) := by ring
          linarith
        calc
          Real.exp (-CD.κR * η) ≤ Real.exp (-(CD.κR * L / (2 * ε))) :=
            Real.exp_le_exp.mpr harg
          _ ≤ 2 / (CD.κR * L / (2 * ε)) ^ 2 := exp_neg_le_two_div_sq hposu
      have hden : (CD.κR * L / (2 * ε)) ^ 2 = (CD.κR * L) ^ 2 / (4 * ε ^ 2) := by
        field_simp [hε.ne']; ring
      have hconv : 2 / (CD.κR * L / (2 * ε)) ^ 2 = 8 * ε ^ 2 / (CD.κR * L) ^ 2 := by
        rw [hden]
        field_simp [hε.ne', hLpos.ne', CD.hκR.ne']
        ring
      have hRbd : |CD.PIR η y| ≤ CD.MR * (8 * ε ^ 2 / (CD.κR * L) ^ 2) := by
        calc
          |CD.PIR η y| ≤ CD.MR * Real.exp (-CD.κR * η) := CD.hPIR_decay η y hη0
          _ ≤ CD.MR * (8 * ε ^ 2 / (CD.κR * L) ^ 2) := by
            rw [← hconv]
            exact mul_le_mul_of_nonneg_left hexpR CD.hMR
      have hR' : CD.MR * (8 * ε ^ 2 / (CD.κR * L) ^ 2) =
          8 * CD.MR / (CD.κR * L) ^ 2 * ε ^ 2 := by ring
      have hR'' : |CD.PIR η y| ≤ 8 * CD.MR / (CD.κR * L) ^ 2 * ε ^ 2 := by
        simpa only [hR'] using hRbd
      have hmaxle : CD.MR / (CD.κR * L) ^ 2 ≤
          max (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) := le_max_left _ _
      have hstep1 : 2 * CD.L_Bu * |CD.PIR η y| ≤
          2 * CD.L_Bu * (8 * CD.MR / (CD.κR * L) ^ 2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hR'' (mul_nonneg (by norm_num) CD.hL_Bu)
      have hfac : 0 ≤ 16 * CD.L_Bu * ε ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) CD.hL_Bu) (sq_nonneg ε)
      have hstep2 : 2 * CD.L_Bu * (8 * CD.MR / (CD.κR * L) ^ 2 * ε ^ 2) =
          (16 * CD.L_Bu * ε ^ 2) * (CD.MR / (CD.κR * L) ^ 2) := by ring
      have hstep3 : (16 * CD.L_Bu * ε ^ 2) * (CD.MR / (CD.κR * L) ^ 2) ≤
          (16 * CD.L_Bu * ε ^ 2) *
            max (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) :=
        mul_le_mul_of_nonneg_left hmaxle hfac
      have hstep4 : (16 * CD.L_Bu * ε ^ 2) *
            max (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) =
          16 * CD.L_Bu * max (CD.MR / (CD.κR * L) ^ 2)
            (CD.ML / (CD.κL * L) ^ 2) * ε ^ 2 := by ring
      have hrest : 2 * CD.L_Bu * (8 * CD.MR / (CD.κR * L) ^ 2 * ε ^ 2) ≤
          16 * CD.L_Bu * max (CD.MR / (CD.κR * L) ^ 2)
            (CD.ML / (CD.κL * L) ^ 2) * ε ^ 2 := by
        rw [hstep2]
        exact hstep3.trans (le_of_eq hstep4)
      exact hcross_R.trans (hstep1.trans hrest)
    · have hxge : m < x := lt_of_not_ge hxle
      have hxge' : (D.a + D.b) / 2 < x := by simpa only [m] using hxge
      have hξ_ge : L / (2 * ε) ≤ ξ := by
        dsimp only [ξ, L]
        rw [div_le_div_iff₀ (by positivity : 0 < 2 * ε) hε]
        nlinarith [D.hab, hxge']
      have hposu : 0 < CD.κL * L / (2 * ε) :=
        div_pos (mul_pos CD.hκL hLpos) (by positivity)
      have hexpL : Real.exp (-CD.κL * ξ) ≤ 2 / (CD.κL * L / (2 * ε)) ^ 2 := by
        have harg : -CD.κL * ξ ≤ -(CD.κL * L / (2 * ε)) := by
          have : CD.κL * (L / (2 * ε)) ≤ CD.κL * ξ :=
            mul_le_mul_of_nonneg_left hξ_ge CD.hκL.le
          have heq : CD.κL * (L / (2 * ε)) = CD.κL * L / (2 * ε) := by ring
          linarith
        calc
          Real.exp (-CD.κL * ξ) ≤ Real.exp (-(CD.κL * L / (2 * ε))) :=
            Real.exp_le_exp.mpr harg
          _ ≤ 2 / (CD.κL * L / (2 * ε)) ^ 2 := exp_neg_le_two_div_sq hposu
      have hden : (CD.κL * L / (2 * ε)) ^ 2 = (CD.κL * L) ^ 2 / (4 * ε ^ 2) := by
        field_simp [hε.ne']; ring
      have hconv : 2 / (CD.κL * L / (2 * ε)) ^ 2 = 8 * ε ^ 2 / (CD.κL * L) ^ 2 := by
        rw [hden]
        field_simp [hε.ne', hLpos.ne', CD.hκL.ne']
        ring
      have hLbd : |CD.PIL ξ y| ≤ 8 * CD.ML / (CD.κL * L) ^ 2 * ε ^ 2 := by
        calc
          |CD.PIL ξ y| ≤ CD.ML * Real.exp (-CD.κL * ξ) := CD.hPIL_decay ξ y hξ0
          _ ≤ CD.ML * (8 * ε ^ 2 / (CD.κL * L) ^ 2) := by
            rw [← hconv]
            exact mul_le_mul_of_nonneg_left hexpL CD.hML
          _ = 8 * CD.ML / (CD.κL * L) ^ 2 * ε ^ 2 := by ring
      have hmaxle : CD.ML / (CD.κL * L) ^ 2 ≤
          max (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) := le_max_right _ _
      have hstep1 : 2 * CD.L_Bu * |CD.PIL ξ y| ≤
          2 * CD.L_Bu * (8 * CD.ML / (CD.κL * L) ^ 2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hLbd (mul_nonneg (by norm_num) CD.hL_Bu)
      have hfac : 0 ≤ 16 * CD.L_Bu * ε ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) CD.hL_Bu) (sq_nonneg ε)
      have hstep2 : 2 * CD.L_Bu * (8 * CD.ML / (CD.κL * L) ^ 2 * ε ^ 2) =
          (16 * CD.L_Bu * ε ^ 2) * (CD.ML / (CD.κL * L) ^ 2) := by ring
      have hstep3 : (16 * CD.L_Bu * ε ^ 2) * (CD.ML / (CD.κL * L) ^ 2) ≤
          (16 * CD.L_Bu * ε ^ 2) *
            max (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) :=
        mul_le_mul_of_nonneg_left hmaxle hfac
      have hstep4 : (16 * CD.L_Bu * ε ^ 2) *
            max (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) =
          16 * CD.L_Bu * max (CD.MR / (CD.κR * L) ^ 2)
            (CD.ML / (CD.κL * L) ^ 2) * ε ^ 2 := by ring
      have hrest : 2 * CD.L_Bu * (8 * CD.ML / (CD.κL * L) ^ 2 * ε ^ 2) ≤
          16 * CD.L_Bu * max (CD.MR / (CD.κR * L) ^ 2)
            (CD.ML / (CD.κL * L) ^ 2) * ε ^ 2 := by
        rw [hstep2]
        exact hstep3.trans (le_of_eq hstep4)
      exact hcross_L.trans (hstep1.trans hrest)
  -- assemble via residual identity and absolute-value triangle
  rw [balanced_residual_identity SD CD hε hx y]
  have hcoeff :
      (CD.M_a * CD.M_ux +
          CD.L_a * CD.ML / (CD.κL * Real.exp 1) +
          CD.L_a * CD.MR / (CD.κR * Real.exp 1) +
          CD.L_mix * CD.ML / (CD.κL * Real.exp 1) +
          CD.L_mix * CD.MR / (CD.κR * Real.exp 1)) = SD.c0 * balancedK1 SD CD := by
    unfold balancedK1
    field_simp [SD.hc0.ne']
  have hK2ge :
      (CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
          16 * CD.L_Bu * max
            (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) ≤
        SD.c0 * balancedK2 SD CD := by
    unfold balancedK2
    have hleak1 : 0 ≤ 2 * CD.ML / (CD.κL * (D.b - D.a)) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) CD.hML) (sq_nonneg _)
    have hleak2 : 0 ≤ 2 * CD.MR / (CD.κR * (D.b - D.a)) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) CD.hMR) (sq_nonneg _)
    have hc0pos := SD.hc0
    have hterm : ((CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
          16 * CD.L_Bu * max
            (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
            (CD.ML / (CD.κL * (D.b - D.a)) ^ 2)) / SD.c0 ≤
        balancedK2 SD CD := by
      dsimp [balancedK2]
      have : 0 ≤ 2 * CD.ML / (CD.κL * (D.b - D.a)) ^ 2 +
          2 * CD.MR / (CD.κR * (D.b - D.a)) ^ 2 := add_nonneg hleak1 hleak2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hterm SD.hc0.le
    have hcancel : SD.c0 * (((CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
          16 * CD.L_Bu * max
            (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
            (CD.ML / (CD.κL * (D.b - D.a)) ^ 2)) / SD.c0) =
        (CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
          16 * CD.L_Bu * max
            (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
            (CD.ML / (CD.κL * (D.b - D.a)) ^ 2) := by
      field_simp [SD.hc0.ne']
    rw [hcancel] at hmul
    simpa only [balancedK2, L] using hmul
  have hsum_abs :
      |(-ε ^ 2 * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y) -
        ε ^ 2 * (CD.PILyy ξ y + CD.PIRyy η y) +
        ε * SD.drift x * CD.u0Jet.ux x y +
        (SD.drift x - SD.drift D.a) * CD.PILx ξ y +
        (SD.drift D.b - SD.drift x) * CD.PIRx η y +
        ((totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD D.a y (CD.u0 D.a y + CD.PIL ξ y) - totalB SD D.a y (CD.u0 D.a y))) +
        ((totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD D.b y (CD.u0 D.b y + CD.PIR η y) - totalB SD D.b y (CD.u0 D.b y))) +
        (totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y))))| ≤
      ε ^ 2 * (CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
        (ε * (CD.M_a * CD.M_ux) +
          ε * (CD.L_a * CD.ML / (CD.κL * Real.exp 1)) +
          ε * (CD.L_a * CD.MR / (CD.κR * Real.exp 1)) +
          ε * (CD.L_mix * CD.ML / (CD.κL * Real.exp 1)) +
          ε * (CD.L_mix * CD.MR / (CD.κR * Real.exp 1))) +
        16 * CD.L_Bu * max
          (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) * ε ^ 2 := by
    -- repeated triangle inequality
    have htri7 : |(-ε ^ 2 * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y) -
        ε ^ 2 * (CD.PILyy ξ y + CD.PIRyy η y) +
        ε * SD.drift x * CD.u0Jet.ux x y +
        (SD.drift x - SD.drift D.a) * CD.PILx ξ y +
        (SD.drift D.b - SD.drift x) * CD.PIRx η y +
        ((totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD D.a y (CD.u0 D.a y + CD.PIL ξ y) - totalB SD D.a y (CD.u0 D.a y))) +
        ((totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD D.b y (CD.u0 D.b y + CD.PIR η y) - totalB SD D.b y (CD.u0 D.b y))) +
        (totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y))))| ≤
        |-ε ^ 2 * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)| +
        |ε ^ 2 * (CD.PILyy ξ y + CD.PIRyy η y)| +
        |ε * SD.drift x * CD.u0Jet.ux x y| +
        |(SD.drift x - SD.drift D.a) * CD.PILx ξ y| +
        |(SD.drift D.b - SD.drift x) * CD.PIRx η y| +
        |(totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD D.a y (CD.u0 D.a y + CD.PIL ξ y) - totalB SD D.a y (CD.u0 D.a y))| +
        |(totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD D.b y (CD.u0 D.b y + CD.PIR η y) - totalB SD D.b y (CD.u0 D.b y))| +
        |(totalB SD x y (CD.u0 x y + CD.PIL ξ y + CD.PIR η y) -
          totalB SD x y (CD.u0 x y) -
          (totalB SD x y (CD.u0 x y + CD.PIL ξ y) - totalB SD x y (CD.u0 x y)) -
          (totalB SD x y (CD.u0 x y + CD.PIR η y) - totalB SD x y (CD.u0 x y)))| :=
      abs_sub_add_six_le _ _ _ _ _ _ _ _
    calc
      _ ≤ _ := htri7
      _ ≤ ε ^ 2 * (CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
          (ε * (CD.M_a * CD.M_ux) +
            ε * (CD.L_a * CD.ML / (CD.κL * Real.exp 1)) +
            ε * (CD.L_a * CD.MR / (CD.κR * Real.exp 1)) +
            ε * (CD.L_mix * CD.ML / (CD.κL * Real.exp 1)) +
            ε * (CD.L_mix * CD.MR / (CD.κR * Real.exp 1))) +
          16 * CD.L_Bu * max
            (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) * ε ^ 2 := by
        have hsum1 := add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add (add_le_add ht1 ht2) ht0) hdriftL) hdriftR) hmixL) hmixR
        have hsum2 := add_le_add hsum1 hcross_bd
        refine hsum2.trans (le_of_eq ?_)
        ring_nf
  have hgoal : ε ^ 2 * (CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
        (ε * (CD.M_a * CD.M_ux) +
          ε * (CD.L_a * CD.ML / (CD.κL * Real.exp 1)) +
          ε * (CD.L_a * CD.MR / (CD.κR * Real.exp 1)) +
          ε * (CD.L_mix * CD.ML / (CD.κL * Real.exp 1)) +
          ε * (CD.L_mix * CD.MR / (CD.κR * Real.exp 1))) +
        16 * CD.L_Bu * max
          (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2) * ε ^ 2 ≤
      SD.c0 * (balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2) := by
    have hlin : (ε * (CD.M_a * CD.M_ux) +
          ε * (CD.L_a * CD.ML / (CD.κL * Real.exp 1)) +
          ε * (CD.L_a * CD.MR / (CD.κR * Real.exp 1)) +
          ε * (CD.L_mix * CD.ML / (CD.κL * Real.exp 1)) +
          ε * (CD.L_mix * CD.MR / (CD.κR * Real.exp 1))) =
        SD.c0 * balancedK1 SD CD * ε := by
      have hfac : ε * (CD.M_a * CD.M_ux) +
          ε * (CD.L_a * CD.ML / (CD.κL * Real.exp 1)) +
          ε * (CD.L_a * CD.MR / (CD.κR * Real.exp 1)) +
          ε * (CD.L_mix * CD.ML / (CD.κL * Real.exp 1)) +
          ε * (CD.L_mix * CD.MR / (CD.κR * Real.exp 1)) =
          (CD.M_a * CD.M_ux +
            CD.L_a * CD.ML / (CD.κL * Real.exp 1) +
            CD.L_a * CD.MR / (CD.κR * Real.exp 1) +
            CD.L_mix * CD.ML / (CD.κL * Real.exp 1) +
            CD.L_mix * CD.MR / (CD.κR * Real.exp 1)) * ε := by ring
      rw [hfac, hcoeff]
    have hquad := mul_le_mul_of_nonneg_right hK2ge (sq_nonneg ε)
    calc
      _ = SD.c0 * balancedK1 SD CD * ε +
          ((CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
            16 * CD.L_Bu * max
              (CD.MR / (CD.κR * L) ^ 2) (CD.ML / (CD.κL * L) ^ 2)) * ε ^ 2 := by
        rw [hlin]; ring
      _ ≤ SD.c0 * balancedK1 SD CD * ε + (SD.c0 * balancedK2 SD CD) * ε ^ 2 := by
        gcongr
      _ = SD.c0 * (balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2) := by ring
  have hsum_abs' := by
    simpa only [show ξ = (x - D.a) / ε from rfl,
      show η = (D.b - x) / ε from rfl] using hsum_abs
  exact hsum_abs'.trans hgoal

private theorem balanced_boundary_leaks {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ y, |balancedComposite SD CD ε D.a y - bdyLeftFun SD.B y| ≤
        balancedK2 SD CD * ε ^ 2) ∧
      (∀ y, |balancedComposite SD CD ε D.b y - bdyRightFun SD.B y| ≤
        balancedK2 SD CD * ε ^ 2) := by
  let L : ℝ := D.b - D.a
  have hLpos : 0 < L := by dsimp [L]; exact sub_pos.mpr D.hab
  have hK2_leakL : 2 * CD.ML / (CD.κL * (D.b - D.a)) ^ 2 ≤ balancedK2 SD CD := by
    unfold balancedK2
    have hbase : 0 ≤ (CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) := by
      linarith [CD.hM_uxx, CD.hM_uyy, CD.hML, CD.hMR]
    have hRterm : 0 ≤ CD.MR / (CD.κR * (D.b - D.a)) ^ 2 :=
      div_nonneg CD.hMR (sq_nonneg _)
    have hLterm : 0 ≤ CD.ML / (CD.κL * (D.b - D.a)) ^ 2 :=
      div_nonneg CD.hML (sq_nonneg _)
    have hmax : 0 ≤ max (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
        (CD.ML / (CD.κL * (D.b - D.a)) ^ 2) :=
      le_trans hRterm (le_max_left _ _)
    have hcross : 0 ≤ 16 * CD.L_Bu * max
        (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
        (CD.ML / (CD.κL * (D.b - D.a)) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) CD.hL_Bu) hmax
    have h1 : 0 ≤ ((CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
        16 * CD.L_Bu * max
          (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
          (CD.ML / (CD.κL * (D.b - D.a)) ^ 2)) / SD.c0 :=
      div_nonneg (by linarith) SD.hc0.le
    have h2 : 0 ≤ 2 * CD.MR / (CD.κR * (D.b - D.a)) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) CD.hMR) (sq_nonneg _)
    linarith
  have hK2_leakR : 2 * CD.MR / (CD.κR * (D.b - D.a)) ^ 2 ≤ balancedK2 SD CD := by
    unfold balancedK2
    have hbase : 0 ≤ (CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) := by
      linarith [CD.hM_uxx, CD.hM_uyy, CD.hML, CD.hMR]
    have hRterm : 0 ≤ CD.MR / (CD.κR * (D.b - D.a)) ^ 2 :=
      div_nonneg CD.hMR (sq_nonneg _)
    have hLterm : 0 ≤ CD.ML / (CD.κL * (D.b - D.a)) ^ 2 :=
      div_nonneg CD.hML (sq_nonneg _)
    have hmax : 0 ≤ max (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
        (CD.ML / (CD.κL * (D.b - D.a)) ^ 2) :=
      le_trans hRterm (le_max_left _ _)
    have hcross : 0 ≤ 16 * CD.L_Bu * max
        (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
        (CD.ML / (CD.κL * (D.b - D.a)) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) CD.hL_Bu) hmax
    have h1 : 0 ≤ ((CD.M_uxx + CD.M_uyy + CD.ML + CD.MR) +
        16 * CD.L_Bu * max
          (CD.MR / (CD.κR * (D.b - D.a)) ^ 2)
          (CD.ML / (CD.κL * (D.b - D.a)) ^ 2)) / SD.c0 :=
      div_nonneg (by linarith) SD.hc0.le
    have h3 : 0 ≤ 2 * CD.ML / (CD.κL * (D.b - D.a)) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) CD.hML) (sq_nonneg _)
    linarith
  constructor
  · intro y
    have hval : balancedComposite SD CD ε D.a y - bdyLeftFun SD.B y =
        CD.PIR (L / ε) y := by
      dsimp only [balancedComposite, L]
      rw [sub_self, zero_div, CD.hPIL_zero y]
      ring
    rw [hval]
    have hη0 : 0 ≤ L / ε := div_nonneg hLpos.le hε.le
    have hposu : 0 < CD.κR * L / ε :=
      div_pos (mul_pos CD.hκR hLpos) hε
    have hper : |CD.PIR (L / ε) y| ≤
        CD.MR * (2 / (CD.κR * L / ε) ^ 2) := by
      have hexp : Real.exp (-CD.κR * (L / ε)) ≤ 2 / (CD.κR * L / ε) ^ 2 := by
        have harg : -CD.κR * (L / ε) = -(CD.κR * L / ε) := by ring
        rw [harg]
        exact exp_neg_le_two_div_sq hposu
      calc
        |CD.PIR (L / ε) y| ≤ CD.MR * Real.exp (-CD.κR * (L / ε)) :=
          CD.hPIR_decay (L / ε) y hη0
        _ ≤ CD.MR * (2 / (CD.κR * L / ε) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp CD.hMR
    have hconv : 2 / (CD.κR * L / ε) ^ 2 = 2 * ε ^ 2 / (CD.κR * L) ^ 2 := by
      field_simp [hε.ne', hLpos.ne', CD.hκR.ne']
    have hbd : |CD.PIR (L / ε) y| ≤
        2 * CD.MR / (CD.κR * L) ^ 2 * ε ^ 2 := by
      calc
        _ ≤ CD.MR * (2 / (CD.κR * L / ε) ^ 2) := hper
        _ = 2 * CD.MR / (CD.κR * L) ^ 2 * ε ^ 2 := by rw [hconv]; ring
    have hL2 := hK2_leakR
    have hnonneg_le : 0 ≤ balancedK2 SD CD - 2 * CD.MR / (CD.κR * L) ^ 2 := by
      linarith
    calc
      |CD.PIR (L / ε) y| ≤ 2 * CD.MR / (CD.κR * L) ^ 2 * ε ^ 2 := hbd
      _ ≤ balancedK2 SD CD * ε ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hL2 (sq_nonneg ε)
        simpa only [mul_assoc] using hmul
  · intro y
    have hval : balancedComposite SD CD ε D.b y - bdyRightFun SD.B y =
        CD.PIL (L / ε) y := by
      dsimp only [balancedComposite, L]
      rw [sub_self, zero_div, CD.hPIR_zero y]
      ring
    rw [hval]
    have hξ0 : 0 ≤ L / ε := div_nonneg hLpos.le hε.le
    have hposu : 0 < CD.κL * L / ε :=
      div_pos (mul_pos CD.hκL hLpos) hε
    have hper : |CD.PIL (L / ε) y| ≤
        CD.ML * (2 / (CD.κL * L / ε) ^ 2) := by
      have hexp : Real.exp (-CD.κL * (L / ε)) ≤ 2 / (CD.κL * L / ε) ^ 2 := by
        have harg : -CD.κL * (L / ε) = -(CD.κL * L / ε) := by ring
        rw [harg]
        exact exp_neg_le_two_div_sq hposu
      calc
        |CD.PIL (L / ε) y| ≤ CD.ML * Real.exp (-CD.κL * (L / ε)) :=
          CD.hPIL_decay (L / ε) y hξ0
        _ ≤ CD.ML * (2 / (CD.κL * L / ε) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp CD.hML
    have hconv : 2 / (CD.κL * L / ε) ^ 2 = 2 * ε ^ 2 / (CD.κL * L) ^ 2 := by
      field_simp [hε.ne', hLpos.ne', CD.hκL.ne']
    have hbd : |CD.PIL (L / ε) y| ≤
        2 * CD.ML / (CD.κL * L) ^ 2 * ε ^ 2 := by
      calc
        _ ≤ CD.ML * (2 / (CD.κL * L / ε) ^ 2) := hper
        _ = 2 * CD.ML / (CD.κL * L) ^ 2 * ε ^ 2 := by rw [hconv]; ring
    calc
      |CD.PIL (L / ε) y| ≤ 2 * CD.ML / (CD.κL * L) ^ 2 * ε ^ 2 := hbd
      _ ≤ balancedK2 SD CD * ε ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hK2_leakL (sq_nonneg ε)
        simpa only [mul_assoc] using hmul

private theorem hdrift_scaled {D : Domain1D} {drift : ℝ → ℝ}
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (ε : ℝ) :
    ContDiffOn ℝ 1 (fun x => ε * drift x) (Set.Icc D.a D.b) := by
  have h := hdrift.const_smul ε
  simpa only [smul_eq_mul] using h

private theorem strictMono_of_lower {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q) :
    ∀ x ∈ D.interior, ∀ y, ∀ z w : ℝ, z < w → totalB SD x y z < totalB SD x y w := by
  intro x hx y z w hzw
  have h := SD.hBlower x hx y w z hzw.le
  have hpos : 0 < SD.c0 * (w - z) := mul_pos SD.hc0 (sub_pos.mpr hzw)
  dsimp only [totalB]
  linarith

private theorem Rmap_of_data {D : Domain1D} {q : ℕ} {ν : ℝ} (hν : 0 < ν)
    (SD : SemilinearStripData D q) {drift : ℝ → ℝ}
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) :
    ‖linSolution hν SD.hc drift hdrift SD.F SD.B‖ + (1 / SD.c) * SD.M ≤ SD.R := by
  have h := norm_linSolution_le hν SD.hc drift hdrift SD.F SD.B
  linarith [SD.hLinBase]

/-- Theorem I: balanced nonlinear two-sided asymmetric layers, with all
residual and boundary estimates derived from the raw analytic data. -/
theorem nonlinear_balanced_allPositive {D : Domain1D} {q : ℕ} (hq : 2 ≤ q)
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD) :
    ∃ K1 K2 : ℝ, K1 = balancedK1 SD CD ∧ K2 = balancedK2 SD CD ∧
      0 ≤ K1 ∧ 0 < K2 ∧
      ∀ ε : ℝ, ∀ _hε : 0 < ε,
        ∃ uStar : Wq q D,
          ∃ J : StripEllipticJet2D (stripOfDomain D) (modeFunction uStar),
            (∀ x ∈ D.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
            (∀ x ∈ D.interior, ∀ y,
              -ε ^ 2 * J.uxx x y - ε ^ 2 * J.uyy x y +
                ε * SD.drift x * J.ux x y + SD.c * modeFunction uStar x y +
                SD.N_pt x y (modeFunction uStar x y) = eval SD.F x y) ∧
            (∀ y, modeFunction uStar D.a y = bdyLeftFun SD.B y) ∧
            (∀ y, modeFunction uStar D.b y = bdyRightFun SD.B y) ∧
            (∀ (v : ℝ → ℝ → ℝ) (Jv : StripEllipticJet2D (stripOfDomain D) v),
              (∀ x ∈ D.interior, ∀ y,
                -ε ^ 2 * Jv.uxx x y - ε ^ 2 * Jv.uyy x y +
                  ε * SD.drift x * Jv.ux x y + SD.c * v x y +
                  SD.N_pt x y (v x y) = eval SD.F x y) →
              (∀ y, v D.a y = bdyLeftFun SD.B y) →
              (∀ y, v D.b y = bdyRightFun SD.B y) →
              ∀ x ∈ D.closed, ∀ y, modeFunction uStar x y = v x y) ∧
            (∀ x ∈ D.closed, ∀ y,
              |modeFunction uStar x y - balancedComposite SD CD ε x y| ≤
                K1 * ε + K2 * ε ^ 2) := by
  refine ⟨balancedK1 SD CD, balancedK2 SD CD, rfl, rfl,
    balancedK1_nonneg SD CD, balancedK2_pos SD CD, ?_⟩
  intro ε hε
  have hν : 0 < ε ^ 2 := by positivity
  let driftE : ℝ → ℝ := fun x => ε * SD.drift x
  have hdriftE : ContDiffOn ℝ 1 driftE (Set.Icc D.a D.b) := hdrift_scaled SD.hdrift ε
  have hRmap := Rmap_of_data hν SD hdriftE
  obtain ⟨uStar, huStar_norm, hfix, huniq, J, heval, hpde, hleft, hright⟩ :=
    semilinear_strip_exists_unique hq hν SD.hc driftE hdriftE SD.F SD.B
      SD.N SD.N_pt SD.hN_eval SD.hR SD.hM SD.hL SD.hN_bound SD.hN_lip hRmap SD.hLc
  refine ⟨uStar, J, heval, ?_, hleft, hright, ?_, ?_⟩
  · intro x hx y
    simpa only [driftE, totalB, totalF] using hpde x hx y
  · intro v Jv hvPDE hvleft hvright
    have hunc := semilinear_strip_classical_uniqueness (D := D) (q := q) (ν := ε ^ 2)
      (c := SD.c) hν driftE SD.F SD.B SD.N_pt (uStar := uStar) (J := J)
      hpde hleft hright (v := v) (Jv := Jv)
      (by simpa only [driftE, totalB, totalF] using hvPDE)
      (by simpa only [driftE] using hvleft) (by simpa only [driftE] using hvright) SD.hmono
    exact hunc
  · have hδ : 0 ≤ balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2 := by
      have h2 : 0 ≤ balancedK2 SD CD * ε ^ 2 :=
        mul_nonneg (balancedK2_pos SD CD).le (sq_nonneg ε)
      have h1 : 0 ≤ balancedK1 SD CD * ε :=
        mul_nonneg (balancedK1_nonneg SD CD) hε.le
      linarith
    let uClass : NonlinearStripSolution (stripOfDomain D) (ε ^ 2) (ε ^ 2)
        (fun x _ _ => driftE x) (fun _ _ _ => 0) (totalB SD) (totalF SD)
        (bdyLeftFun SD.B) (bdyRightFun SD.B) (modeFunction uStar) :=
      { jet := J
        residual := by
          intro x hx y
          have h := hpde x hx y
          dsimp only [driftE, totalB, totalF] at h ⊢
          linarith
        left := hleft
        right := hright }
    have hres : ∀ x ∈ D.interior, ∀ y,
        |semilinearResidual (ν₁ := ε ^ 2) (ν₂ := ε ^ 2)
          (fun x _ => driftE x) (fun _ _ => 0) (totalB SD) (totalF SD)
          (balancedComposite SD CD ε) (balancedCompositeJet SD CD ε hε) x y| ≤
          SD.c0 * (balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2) := by
      intro x hx y
      have h := balanced_residual_abs_aux SD CD hε hx y
      simpa only [balancedResidual, driftE, semilinearResidual] using h
    have hB : ∀ x ∈ D.interior, ∀ y, ∀ z w : ℝ, w ≤ z →
        SD.c0 * (z - w) ≤ totalB SD x y z - totalB SD x y w := by
      intro x hx y z w hw
      exact SD.hBlower x hx y z w hw
    have hleak := balanced_boundary_leaks SD CD hε
    have h0 : ∀ y, |balancedComposite SD CD ε D.a y - bdyLeftFun SD.B y| ≤
        balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2 := by
      intro y
      have h := (hleak.1 y).trans (le_refl _)
      have hle : balancedK2 SD CD * ε ^ 2 ≤
          balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2 := by
        have := mul_nonneg (balancedK1_nonneg SD CD) hε.le
        linarith
      exact h.trans hle
    have h1 : ∀ y, |balancedComposite SD CD ε D.b y - bdyRightFun SD.B y| ≤
        balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2 := by
      intro y
      have h := (hleak.2 y).trans (le_refl _)
      have hle : balancedK2 SD CD * ε ^ 2 ≤
          balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2 := by
        have := mul_nonneg (balancedK1_nonneg SD CD) hε.le
        linarith
      exact h.trans hle
    have herr := semilinear_strip_dirichlet_error_bound hν hν SD.hc0 hδ uClass
      (balancedCompositeJet SD CD ε hε) hB hres h0 h1
    intro x hx y
    exact herr x hx y

/-- Theorem I on `0 < ε ≤ 1`: a genuine uniform `O(ε)` bound. -/
theorem nonlinear_balanced_smallEpsilon {D : Domain1D} {q : ℕ} (hq : 2 ≤ q)
    (SD : SemilinearStripData D q) (CD : BalancedNonlinearLayerData SD) :
    ∃ K : ℝ, K = balancedK1 SD CD + balancedK2 SD CD ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ _hε : 0 < ε, ε ≤ 1 →
        ∃ uStar : Wq q D,
          ∃ J : StripEllipticJet2D (stripOfDomain D) (modeFunction uStar),
            (∀ x ∈ D.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
            (∀ x ∈ D.interior, ∀ y,
              -ε ^ 2 * J.uxx x y - ε ^ 2 * J.uyy x y +
                ε * SD.drift x * J.ux x y + SD.c * modeFunction uStar x y +
                SD.N_pt x y (modeFunction uStar x y) = eval SD.F x y) ∧
            (∀ y, modeFunction uStar D.a y = bdyLeftFun SD.B y) ∧
            (∀ y, modeFunction uStar D.b y = bdyRightFun SD.B y) ∧
            (∀ x ∈ D.closed, ∀ y,
              |modeFunction uStar x y - balancedComposite SD CD ε x y| ≤ K * ε) := by
  have hKpos : 0 < balancedK1 SD CD + balancedK2 SD CD := by
    linarith [balancedK1_nonneg SD CD, balancedK2_pos SD CD]
  refine ⟨balancedK1 SD CD + balancedK2 SD CD, rfl, hKpos, ?_⟩
  intro ε hε hε1
  obtain ⟨K1, K2, hK1, hK2, _h1, _h2, Hall⟩ := nonlinear_balanced_allPositive hq SD CD
  obtain ⟨uStar, J, heval, hpde, hleft, hright, _huniq, herr⟩ := Hall ε hε
  refine ⟨uStar, J, heval, hpde, hleft, hright, ?_⟩
  intro x hx y
  have h := herr x hx y
  rw [hK1, hK2] at h
  have h2le : balancedK2 SD CD * ε ^ 2 ≤ balancedK2 SD CD * ε := by
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_left hε2 (balancedK2_pos SD CD).le
  calc
    |modeFunction uStar x y - balancedComposite SD CD ε x y|
        ≤ balancedK1 SD CD * ε + balancedK2 SD CD * ε ^ 2 := h
    _ ≤ balancedK1 SD CD * ε + balancedK2 SD CD * ε := by linarith
    _ = (balancedK1 SD CD + balancedK2 SD CD) * ε := by ring

/-- Raw analytic data for the strong outflow layer theorem. -/
structure StrongOutflowData {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) where
  a0 : ℝ
  ha0_pos : 0 < a0
  ha0 : ∀ x ∈ D.closed, a0 ≤ SD.drift x
  L_a : ℝ
  hL_a : 0 ≤ L_a
  haLip : ∀ x ∈ D.closed, |SD.drift x - SD.drift D.b| ≤ L_a * (D.b - x)
  u0 : ℝ → ℝ → ℝ
  u0Jet : StripEllipticJet2D (stripOfDomain D) u0
  houter : ∀ x ∈ D.closed, ∀ y,
    SD.drift x * u0Jet.ux x y + totalB SD x y (u0 x y) = totalF SD x y
  hleft_in : ∀ y, u0 D.a y = bdyLeftFun SD.B y
  M_u0 : ℝ
  hM_u0 : 0 ≤ M_u0
  hu0_bound : ∀ x ∈ D.closed, ∀ y, |u0 x y| ≤ M_u0
  M_uxx : ℝ
  M_uyy : ℝ
  hM_uxx : 0 ≤ M_uxx
  hM_uyy : 0 ≤ M_uyy
  huxx_bound : ∀ x ∈ D.closed, ∀ y, |u0Jet.uxx x y| ≤ M_uxx
  huyy_bound : ∀ x ∈ D.closed, ∀ y, |u0Jet.uyy x y| ≤ M_uyy
  hR : ℝ → ℝ
  hR_y : ℝ → ℝ
  hR_yy : ℝ → ℝ
  hR_def : ∀ y, hR y = bdyRightFun SD.B y - u0 D.b y
  hhR_deriv : ∀ y, HasDerivAt hR (hR_y y) y
  hhR_deriv2 : ∀ y, HasDerivAt hR_y (hR_yy y) y
  M_jump : ℝ
  M_jump2 : ℝ
  hM_jump : 0 ≤ M_jump
  hM_jump2 : 0 ≤ M_jump2
  hhR_bound : ∀ y, |hR y| ≤ M_jump
  hhR_yy_bound : ∀ y, |hR_yy y| ≤ M_jump2
  R_B : ℝ
  hR_B : 0 ≤ R_B
  hRB_u0 : M_u0 ≤ R_B
  hRB_jump : M_jump ≤ R_B
  hRB_sum : M_u0 + M_jump ≤ R_B
  L_Bu : ℝ
  hL_Bu : 0 ≤ L_Bu
  hB_lip : ∀ x ∈ D.closed, ∀ y, ∀ z1 z2 : ℝ,
    |z1| ≤ R_B → |z2| ≤ R_B →
      |totalB SD x y z1 - totalB SD x y z2| ≤ L_Bu * |z1 - z2|

/-- Barrier decay rate `γ = a₀/2`. -/
def strongGamma {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : StrongOutflowData SD) : ℝ := CD.a0 / 2

def strongJ1 {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : StrongOutflowData SD) : ℝ :=
  CD.M_jump * CD.L_a * SD.drift D.b / (strongGamma SD CD * Real.exp 1)

def strongJ2 {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : StrongOutflowData SD) : ℝ := CD.L_Bu * CD.M_jump

def strongM0 {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : StrongOutflowData SD) : ℝ :=
  (CD.M_uxx + CD.M_uyy + CD.M_jump2) / SD.c0 +
    CD.M_jump / (CD.a0 * (D.b - D.a)) + 1

def strongM1 {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : StrongOutflowData SD) : ℝ :=
  (strongJ1 SD CD + strongJ2 SD CD) * 4 / CD.a0 ^ 2 + 1

/-- Explicit exponential barrier `ε M₀ + ε M₁ exp(-γ(b-x)/ε)`. -/
def strongBarrier {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : StrongOutflowData SD) (ε x : ℝ) : ℝ :=
  ε * strongM0 SD CD +
    ε * strongM1 SD CD * Real.exp (-strongGamma SD CD * (D.b - x) / ε)

/-- Explicit outflow composite approximation. -/
def strongComposite {D : Domain1D} {q : ℕ} (SD : SemilinearStripData D q)
    (CD : StrongOutflowData SD) (ε : ℝ) (x y : ℝ) : ℝ :=
  CD.u0 x y + CD.hR y * Real.exp (-SD.drift D.b * (D.b - x) / ε)

private lemma strong_exp_deriv {a b ε x : ℝ} :
    HasDerivAt (fun z => Real.exp (-a * (b - z) / ε))
      (Real.exp (-a * (b - x) / ε) * (a / ε)) x := by
  have hbase : HasDerivAt (fun z : ℝ => -a * (b - z) / ε) (a / ε) x := by
    have h1 : HasDerivAt (fun z : ℝ => b - z) (-1) x := by
      simpa only [zero_sub] using (hasDerivAt_id' x).const_sub b
    have h2 := (h1.const_mul (-a)).div_const ε
    convert h2 using 1
    ring
  have hexp := hbase.exp
  exact hexp.congr_deriv (by ring)

private lemma strong_barrier_normal {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun z => strongBarrier SD CD ε z)
      (strongM1 SD CD * strongGamma SD CD *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε)) x ∧
    HasDerivAt (fun z => strongM1 SD CD * strongGamma SD CD *
        Real.exp (-strongGamma SD CD * (D.b - z) / ε))
      (strongM1 SD CD * strongGamma SD CD ^ 2 / ε *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε)) x := by
  have hexp : HasDerivAt (fun z => Real.exp (-strongGamma SD CD * (D.b - z) / ε))
      (Real.exp (-strongGamma SD CD * (D.b - x) / ε) *
        (strongGamma SD CD / ε)) x :=
    strong_exp_deriv (a := strongGamma SD CD) (b := D.b) (ε := ε) (x := x)
  have hmul := (hexp.const_mul (ε * strongM1 SD CD)).const_add (ε * strongM0 SD CD)
  constructor
  · have hfun : (fun z => strongBarrier SD CD ε z) =
        (fun z => ε * strongM0 SD CD +
          ε * strongM1 SD CD * Real.exp (-strongGamma SD CD * (D.b - z) / ε)) := rfl
    rw [hfun]
    refine hmul.congr_deriv ?_
    field_simp [hε.ne']
  · have h2 := hexp.const_mul (strongM1 SD CD * strongGamma SD CD)
    refine h2.congr_deriv ?_
    field_simp [hε.ne']

private theorem strong_normal {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    HasDerivAt (fun z => strongComposite SD CD ε z y)
      (CD.u0Jet.ux x y + CD.hR y *
        ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - x) / ε))) x ∧
    HasDerivAt (fun z => CD.u0Jet.ux z y + CD.hR y *
        ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - z) / ε)))
      (CD.u0Jet.uxx x y + CD.hR y *
        ((SD.drift D.b / ε) ^ 2 * Real.exp (-SD.drift D.b * (D.b - x) / ε))) x := by
  have hxint : (x, y) ∈ (stripOfDomain D).interior := ⟨hx, mem_univ _⟩
  have h0 := CD.u0Jet.dx x y hxint
  have he := strong_exp_deriv (a := SD.drift D.b) (b := D.b) (ε := ε) (x := x)
  have hL : HasDerivAt (fun z => CD.hR y *
      Real.exp (-SD.drift D.b * (D.b - z) / ε))
      (CD.hR y * (Real.exp (-SD.drift D.b * (D.b - x) / ε) * (SD.drift D.b / ε))) x :=
    he.const_mul (CD.hR y)
  constructor
  · have hsum := h0.add hL
    have hfun : (fun z => strongComposite SD CD ε z y) =
        (fun z => CD.u0 z y + CD.hR y *
          Real.exp (-SD.drift D.b * (D.b - z) / ε)) := rfl
    rw [hfun]
    convert hsum using 1
    ring
  · have h0xx := CD.u0Jet.dxx x y hxint
    have hLx : HasDerivAt (fun z => CD.hR y *
        ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - z) / ε)))
        (CD.hR y * ((SD.drift D.b / ε) *
          (Real.exp (-SD.drift D.b * (D.b - x) / ε) * (SD.drift D.b / ε)))) x :=
      (he.const_mul (SD.drift D.b / ε)).const_mul (CD.hR y)
    have hsum := h0xx.add hLx
    convert hsum using 1
    field_simp [hε.ne']

private theorem strong_tangent {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (_hε : 0 < ε) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    HasDerivAt (strongComposite SD CD ε x)
      (CD.u0Jet.uy x y + CD.hR_y y *
        Real.exp (-SD.drift D.b * (D.b - x) / ε)) y ∧
    HasDerivAt (fun z => CD.u0Jet.uy x z + CD.hR_y z *
        Real.exp (-SD.drift D.b * (D.b - x) / ε))
      (CD.u0Jet.uyy x y + CD.hR_yy y *
        Real.exp (-SD.drift D.b * (D.b - x) / ε)) y := by
  have hxint : (x, y) ∈ (stripOfDomain D).interior := ⟨hx, mem_univ _⟩
  have h0 := CD.u0Jet.dy x y hxint
  have hL := (CD.hhR_deriv y).mul_const
    (Real.exp (-SD.drift D.b * (D.b - x) / ε))
  constructor
  · have hsum := h0.add hL
    have hfun : strongComposite SD CD ε x =
        (fun z => CD.u0 x z + CD.hR z *
          Real.exp (-SD.drift D.b * (D.b - x) / ε)) := rfl
    rw [hfun]
    convert hsum using 1
  · have h0y := CD.u0Jet.dyy x y hxint
    have hLy := (CD.hhR_deriv2 y).mul_const
      (Real.exp (-SD.drift D.b * (D.b - x) / ε))
    have hsum := h0y.add hLy
    convert hsum using 1

private theorem strong_continuous {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (_hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ => strongComposite SD CD ε p.1 p.2)
      (stripOfDomain D).closed := by
  have hu0 := CD.u0Jet.continuousOn
  have hRcont : Continuous CD.hR :=
    continuous_iff_continuousAt.mpr fun y => (CD.hhR_deriv y).continuousAt
  have hexp : Continuous (fun p : ℝ × ℝ =>
      Real.exp (-SD.drift D.b * (D.b - p.1) / ε)) := by
    fun_prop
  have hprod : ContinuousOn (fun p : ℝ × ℝ =>
      CD.hR p.2 * Real.exp (-SD.drift D.b * (D.b - p.1) / ε))
      (stripOfDomain D).closed :=
    ((hRcont.comp continuous_snd).mul hexp).continuousOn
  exact hu0.add hprod

private theorem strong_periodic {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    (ε : ℝ) {x : ℝ} (hx : x ∈ D.closed) :
    Periodic (strongComposite SD CD ε x) (stripOfDomain D).periodY := by
  intro y
  change strongComposite SD CD ε x (y + 2 * Real.pi) =
    strongComposite SD CD ε x y
  dsimp only [strongComposite]
  have hu := CD.u0Jet.periodicY x hx y
  have hu' : CD.u0 x (y + 2 * Real.pi) = CD.u0 x y := by
    simpa only [stripOfDomain] using hu
  have hRper : CD.hR (y + 2 * Real.pi) = CD.hR y := by
    rw [CD.hR_def, CD.hR_def]
    have hb := bdyRightFun_periodic SD.B y
    have hub := CD.u0Jet.periodicY D.b ⟨D.hab.le, le_rfl⟩ y
    have hub' : CD.u0 D.b (y + 2 * Real.pi) = CD.u0 D.b y := by
      simpa only [stripOfDomain] using hub
    rw [hb, hub']
  rw [hu', hRper]

/-- Explicit composite jet for the strong outflow approximation. -/
def strongCompositeJet {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    (ε : ℝ) (hε : 0 < ε) :
    StripEllipticJet2D (stripOfDomain D) (strongComposite SD CD ε) where
  ux x y := CD.u0Jet.ux x y + CD.hR y *
    ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - x) / ε))
  uxx x y := CD.u0Jet.uxx x y + CD.hR y *
    ((SD.drift D.b / ε) ^ 2 * Real.exp (-SD.drift D.b * (D.b - x) / ε))
  uy x y := CD.u0Jet.uy x y + CD.hR_y y *
    Real.exp (-SD.drift D.b * (D.b - x) / ε)
  uyy x y := CD.u0Jet.uyy x y + CD.hR_yy y *
    Real.exp (-SD.drift D.b * (D.b - x) / ε)
  dx x y hx := (strong_normal SD CD hε hx.1 y).1
  dxx x y hx := (strong_normal SD CD hε hx.1 y).2
  dy x y hx := (strong_tangent SD CD hε hx.1 y).1
  dyy x y hx := (strong_tangent SD CD hε hx.1 y).2
  left y := by
    have h0 : HasDerivWithinAt (fun z => CD.u0 z y) (CD.u0Jet.ux D.a y)
        D.closed D.a := by simpa only [stripOfDomain] using CD.u0Jet.left y
    have he : HasDerivWithinAt (fun z => Real.exp (-SD.drift D.b * (D.b - z) / ε))
        (Real.exp (-SD.drift D.b * (D.b - D.a) / ε) * (SD.drift D.b / ε))
        D.closed D.a := (strong_exp_deriv (x := D.a)).hasDerivWithinAt
    have hL : HasDerivWithinAt (fun z => CD.hR y *
        Real.exp (-SD.drift D.b * (D.b - z) / ε))
        (CD.hR y * (Real.exp (-SD.drift D.b * (D.b - D.a) / ε) *
          (SD.drift D.b / ε))) D.closed D.a := he.const_mul _
    have hsum := h0.add hL
    have hfun : (fun z => strongComposite SD CD ε z y) =
        (fun z => CD.u0 z y + CD.hR y *
          Real.exp (-SD.drift D.b * (D.b - z) / ε)) := rfl
    rw [hfun]
    change HasDerivWithinAt (fun z => CD.u0 z y + CD.hR y *
        Real.exp (-SD.drift D.b * (D.b - z) / ε))
      (CD.u0Jet.ux D.a y + CD.hR y *
        ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - D.a) / ε)))
      D.closed D.a
    have hval : CD.u0Jet.ux D.a y + CD.hR y *
        (Real.exp (-SD.drift D.b * (D.b - D.a) / ε) * (SD.drift D.b / ε)) =
        CD.u0Jet.ux D.a y + CD.hR y *
          ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - D.a) / ε)) := by
      ring
    exact hsum.congr_deriv hval
  right y := by
    have h0 : HasDerivWithinAt (fun z => CD.u0 z y) (CD.u0Jet.ux D.b y)
        D.closed D.b := by simpa only [stripOfDomain] using CD.u0Jet.right y
    have he : HasDerivWithinAt (fun z => Real.exp (-SD.drift D.b * (D.b - z) / ε))
        (Real.exp (-SD.drift D.b * (D.b - D.b) / ε) * (SD.drift D.b / ε))
        D.closed D.b := (strong_exp_deriv (x := D.b)).hasDerivWithinAt
    have hL : HasDerivWithinAt (fun z => CD.hR y *
        Real.exp (-SD.drift D.b * (D.b - z) / ε))
        (CD.hR y * (Real.exp (-SD.drift D.b * (D.b - D.b) / ε) *
          (SD.drift D.b / ε))) D.closed D.b := he.const_mul _
    have hsum := h0.add hL
    have hfun : (fun z => strongComposite SD CD ε z y) =
        (fun z => CD.u0 z y + CD.hR y *
          Real.exp (-SD.drift D.b * (D.b - z) / ε)) := rfl
    rw [hfun]
    change HasDerivWithinAt (fun z => CD.u0 z y + CD.hR y *
        Real.exp (-SD.drift D.b * (D.b - z) / ε))
      (CD.u0Jet.ux D.b y + CD.hR y *
        ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - D.b) / ε)))
      D.closed D.b
    have hval : CD.u0Jet.ux D.b y + CD.hR y *
        (Real.exp (-SD.drift D.b * (D.b - D.b) / ε) * (SD.drift D.b / ε)) =
        CD.u0Jet.ux D.b y + CD.hR y *
          ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - D.b) / ε)) := by
      ring
    exact hsum.congr_deriv hval
  continuousOn := strong_continuous SD CD hε
  periodicY x hx := strong_periodic SD CD ε hx

/-- Explicit exponential barrier jet. -/
def strongBarrierJet {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    (ε : ℝ) (hε : 0 < ε) :
    StripEllipticJet2D (stripOfDomain D) (fun x _ => strongBarrier SD CD ε x) :=
  stripJetOfX (f := fun x => strongBarrier SD CD ε x)
    (f' := fun x => strongM1 SD CD * strongGamma SD CD *
      Real.exp (-strongGamma SD CD * (D.b - x) / ε))
    (f'' := fun x => strongM1 SD CD * strongGamma SD CD ^ 2 / ε *
      Real.exp (-strongGamma SD CD * (D.b - x) / ε))
    (fun x => (strong_barrier_normal SD CD hε x).1)
    (fun x => (strong_barrier_normal SD CD hε x).2)

private theorem strongJ1_nonneg {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD) :
    0 ≤ strongJ1 SD CD := by
  have hab : CD.a0 ≤ SD.drift D.b := CD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hγpos : 0 < strongGamma SD CD := by
    unfold strongGamma; linarith [CD.ha0_pos]
  unfold strongJ1
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg CD.hM_jump CD.hL_a)
      (by linarith [CD.ha0_pos, hab])
  · exact (mul_pos hγpos (Real.exp_pos 1)).le

private theorem strongJ2_nonneg {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD) :
    0 ≤ strongJ2 SD CD := by
  unfold strongJ2
  exact mul_nonneg CD.hL_Bu CD.hM_jump

private theorem strongM0_pos {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD) :
    0 < strongM0 SD CD := by
  have hLpos : 0 < D.b - D.a := sub_pos.mpr D.hab
  unfold strongM0
  have h1 : 0 ≤ (CD.M_uxx + CD.M_uyy + CD.M_jump2) / SD.c0 :=
    div_nonneg (by linarith [CD.hM_uxx, CD.hM_uyy, CD.hM_jump2]) SD.hc0.le
  have h2 : 0 ≤ CD.M_jump / (CD.a0 * (D.b - D.a)) :=
    div_nonneg CD.hM_jump (mul_pos CD.ha0_pos hLpos).le
  linarith

private theorem strongM1_pos {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD) :
    0 < strongM1 SD CD := by
  have hLpos : 0 < D.b - D.a := sub_pos.mpr D.hab
  unfold strongM1
  have hsum : 0 ≤ (strongJ1 SD CD + strongJ2 SD CD) * 4 / CD.a0 ^ 2 :=
    div_nonneg (mul_nonneg (add_nonneg (strongJ1_nonneg SD CD) (strongJ2_nonneg SD CD))
      (by norm_num)) (sq_nonneg _)
  linarith

private lemma strong_mismatch_le {a_b γ t ε : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hγ : 0 < γ) (hδ : γ ≤ a_b - γ) :
    (t / ε) * Real.exp (-a_b * (t / ε)) ≤
      (1 / (γ * Real.exp 1)) * Real.exp (-γ * (t / ε)) := by
  have hu : 0 ≤ t / ε := div_nonneg ht hε.le
  have hδpos : 0 < a_b - γ := lt_of_lt_of_le hγ hδ
  let u := t / ε
  have hsplit : Real.exp (-a_b * u) =
      Real.exp (-(a_b - γ) * u) * Real.exp (-γ * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (t / ε) * Real.exp (-a_b * (t / ε)) = u * Real.exp (-a_b * u) := by rfl
    _ = u * Real.exp (-(a_b - γ) * u) * Real.exp (-γ * u) := by
      rw [hsplit]; ring
    _ ≤ (1 / ((a_b - γ) * Real.exp 1)) * Real.exp (-γ * u) := by
      exact mul_le_mul_of_nonneg_right (mul_exp_le_inv_exp hδpos hu) (Real.exp_pos _).le
    _ ≤ (1 / (γ * Real.exp 1)) * Real.exp (-γ * (t / ε)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply one_div_le_one_div_of_le (mul_pos hγ (Real.exp_pos 1))
      exact mul_le_mul_of_nonneg_right hδ (Real.exp_pos 1).le

private lemma strong_layer_abs_le_one {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.closed) :
    Real.exp (-SD.drift D.b * (D.b - x) / ε) ≤ 1 ∧
    0 < Real.exp (-SD.drift D.b * (D.b - x) / ε) := by
  have hb : CD.a0 ≤ SD.drift D.b := CD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hdx : 0 ≤ D.b - x := sub_nonneg.mpr hx.2
  have hnonneg : 0 ≤ SD.drift D.b * (D.b - x) / ε :=
    div_nonneg (mul_nonneg (by linarith [CD.ha0_pos]) hdx) hε.le
  constructor
  · rw [Real.exp_le_one_iff]
    have harg : -SD.drift D.b * (D.b - x) / ε = -(SD.drift D.b * (D.b - x) / ε) := by ring
    rw [harg]
    linarith
  · exact Real.exp_pos _

private lemma strong_residual_abs_le {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.closed) (y : ℝ) :
    |semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y| ≤
    ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
      (strongJ1 SD CD + strongJ2 SD CD) *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε) := by
  let t : ℝ := D.b - x
  have ht : 0 ≤ t := by dsimp [t]; exact sub_nonneg.mpr hx.2
  let Eb : ℝ := Real.exp (-SD.drift D.b * t / ε)
  let E : ℝ := Real.exp (-strongGamma SD CD * t / ε)
  have hb : CD.a0 ≤ SD.drift D.b := CD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hγpos : 0 < strongGamma SD CD := by
    unfold strongGamma
    have := CD.ha0_pos
    linarith
  have hab_ge : 0 < SD.drift D.b := lt_of_lt_of_le CD.ha0_pos hb
  have hEb_pos : 0 < Eb := Real.exp_pos _
  have hEb_one : Eb ≤ 1 := by
    dsimp [Eb]
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ SD.drift D.b * t / ε :=
      div_nonneg (mul_nonneg hab_ge.le ht) hε.le
    have harg : -SD.drift D.b * t / ε = -(SD.drift D.b * t / ε) := by ring
    rw [harg]; linarith
  have hEpos : 0 < E := Real.exp_pos _
  have hEb_le_E : Eb ≤ E := by
    dsimp [Eb, E]
    apply Real.exp_le_exp.mpr
    have hγ_le : strongGamma SD CD ≤ SD.drift D.b := by
      unfold strongGamma
      linarith [CD.ha0_pos, hb]
    have hdiv : strongGamma SD CD * t / ε ≤ SD.drift D.b * t / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_le ht) hε.le
    have harg1 : -SD.drift D.b * t / ε = -(SD.drift D.b * t / ε) := by ring
    have harg2 : -strongGamma SD CD * t / ε = -(strongGamma SD CD * t / ε) := by ring
    rw [harg1, harg2]
    linarith
  have hJux : (strongCompositeJet SD CD ε hε).ux x y =
      CD.u0Jet.ux x y + CD.hR y *
        ((SD.drift D.b / ε) * Real.exp (-SD.drift D.b * (D.b - x) / ε)) := rfl
  have hJuxx : (strongCompositeJet SD CD ε hε).uxx x y =
      CD.u0Jet.uxx x y + CD.hR y *
        ((SD.drift D.b / ε) ^ 2 * Real.exp (-SD.drift D.b * (D.b - x) / ε)) := rfl
  have hJuyy : (strongCompositeJet SD CD ε hε).uyy x y =
      CD.u0Jet.uyy x y + CD.hR_yy y *
        Real.exp (-SD.drift D.b * (D.b - x) / ε) := rfl
  have hF : totalF SD x y =
      SD.drift x * CD.u0Jet.ux x y + totalB SD x y (CD.u0 x y) :=
    (CD.houter x hx y).symm
  have hres_eq :
      semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
        (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y =
      -ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y) -
        ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε) +
        CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
          (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b) +
        (totalB SD x y (strongComposite SD CD ε x y) -
          totalB SD x y (CD.u0 x y)) := by
    unfold semilinearResidual
    rw [hJux, hJuxx, hJuyy]
    dsimp only [strongComposite]
    rw [hF]
    have htval : t = D.b - x := rfl
    rw [← htval]
    field_simp [hε.ne']
    ring_nf
  rw [hres_eq]
  have ht1 : |-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)| ≤
      ε * (CD.M_uxx + CD.M_uyy) := by
    rw [abs_mul, abs_neg, abs_of_pos hε]
    have hsum := (abs_add_le _ _).trans
      (add_le_add (CD.huxx_bound x hx y) (CD.huyy_bound x hx y))
    exact mul_le_mul_of_nonneg_left hsum hε.le
  have ht2 : |-ε * CD.hR_yy y * Eb| ≤ ε * CD.M_jump2 := by
    dsimp only [Eb]
    rw [show -ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε) =
        -(ε * (CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε))) by ring]
    rw [abs_neg, abs_mul, abs_of_pos hε]
    have hprod : |CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε)| ≤
        CD.M_jump2 := by
      rw [abs_mul, abs_of_pos hEb_pos]
      exact (mul_le_mul_of_nonneg_right (CD.hhR_yy_bound y) hEb_pos.le).trans
        (by simpa using mul_le_of_le_one_right CD.hM_jump2 hEb_one)
    exact mul_le_mul_of_nonneg_left hprod hε.le
  have hdrift_term : |CD.hR y * Eb * (SD.drift D.b / ε) *
        (SD.drift x - SD.drift D.b)| ≤ strongJ1 SD CD * E := by
    have hlip := CD.haLip x hx
    have hb_nonneg : 0 ≤ SD.drift D.b := hab_ge.le
    have h1 : |CD.hR y| ≤ CD.M_jump := CD.hhR_bound y
    have hEb_abs : |Eb| = Eb := abs_of_pos hEb_pos
    have hxle : |SD.drift x - SD.drift D.b| ≤ CD.L_a * t := by
      dsimp [t]; exact hlip
    have hLHS : |CD.hR y * Eb * (SD.drift D.b / ε) *
        (SD.drift x - SD.drift D.b)| =
        |CD.hR y| * Eb * (SD.drift D.b / ε) * |SD.drift x - SD.drift D.b| := by
      rw [abs_mul, abs_mul, abs_mul, hEb_abs, abs_of_pos (div_pos hab_ge hε)]
    rw [hLHS]
    have hprod1 := mul_le_mul h1 hxle (abs_nonneg _) CD.hM_jump
    have hfac_nonneg : 0 ≤ Eb * (SD.drift D.b / ε) :=
      mul_nonneg hEb_pos.le (div_nonneg hab_ge.le hε.le)
    have hprod2 : (|CD.hR y| * |SD.drift x - SD.drift D.b|) *
          (Eb * (SD.drift D.b / ε)) ≤
        (CD.M_jump * (CD.L_a * t)) * (Eb * (SD.drift D.b / ε)) :=
      mul_le_mul_of_nonneg_right hprod1 hfac_nonneg
    have hreorder1 : |CD.hR y| * Eb * (SD.drift D.b / ε) *
          |SD.drift x - SD.drift D.b| =
        (|CD.hR y| * |SD.drift x - SD.drift D.b|) *
          (Eb * (SD.drift D.b / ε)) := by ring
    rw [hreorder1]
    have hprod4 : (CD.M_jump * (CD.L_a * t)) * (Eb * (SD.drift D.b / ε)) =
        CD.M_jump * CD.L_a * SD.drift D.b * ((t / ε) * Eb) := by
      field_simp [hε.ne']
    have hδ : strongGamma SD CD ≤ SD.drift D.b - strongGamma SD CD := by
      unfold strongGamma
      linarith [CD.ha0_pos, hb]
    have hmis := strong_mismatch_le (a_b := SD.drift D.b)
      (γ := strongGamma SD CD) (t := t) (ε := ε) hε ht hγpos hδ
    have hmis' : (t / ε) * Eb ≤ (1 / (strongGamma SD CD * Real.exp 1)) * E := by
      have hargb : -SD.drift D.b * t / ε = -SD.drift D.b * (t / ε) := by ring
      have hargg : -strongGamma SD CD * t / ε = -strongGamma SD CD * (t / ε) := by ring
      simpa only [Eb, E, hargb, hargg] using hmis
    have hJ1eq : CD.M_jump * CD.L_a * SD.drift D.b *
        (1 / (strongGamma SD CD * Real.exp 1)) = strongJ1 SD CD := by
      unfold strongJ1; ring
    calc
      (|CD.hR y| * |SD.drift x - SD.drift D.b|) *
          (Eb * (SD.drift D.b / ε))
          ≤ (CD.M_jump * (CD.L_a * t)) * (Eb * (SD.drift D.b / ε)) := hprod2
      _ = CD.M_jump * CD.L_a * SD.drift D.b * ((t / ε) * Eb) := hprod4
      _ ≤ CD.M_jump * CD.L_a * SD.drift D.b *
          ((1 / (strongGamma SD CD * Real.exp 1)) * E) := by
        exact mul_le_mul_of_nonneg_left hmis' (mul_nonneg (mul_nonneg CD.hM_jump CD.hL_a) hb_nonneg)
      _ = strongJ1 SD CD * E := by rw [← hJ1eq]; ring
  have hreaction : |totalB SD x y (strongComposite SD CD ε x y) -
        totalB SD x y (CD.u0 x y)| ≤ strongJ2 SD CD * E := by
    -- value bounds for Lipschitz envelope
    have hub : |CD.u0 x y| ≤ CD.M_u0 := CD.hu0_bound x hx y
    have hVbound : |strongComposite SD CD ε x y| ≤ CD.M_u0 + CD.M_jump := by
      dsimp only [strongComposite]
      have hRterm : |CD.hR y * Real.exp (-SD.drift D.b * (D.b - x) / ε)| ≤
          CD.M_jump := by
        rw [abs_mul]
        have hexpabs : |Real.exp (-SD.drift D.b * (D.b - x) / ε)| = Eb := by
          dsimp [Eb, t]
          rw [abs_of_pos (Real.exp_pos _)]
        rw [hexpabs]
        exact (mul_le_mul_of_nonneg_right (CD.hhR_bound y) hEb_pos.le).trans
          (by simpa using mul_le_of_le_one_right CD.hM_jump hEb_one)
      exact (abs_add_le _ _).trans (add_le_add hub hRterm)
    have hV_RB : |strongComposite SD CD ε x y| ≤ CD.R_B := by
      linarith [CD.hRB_sum]
    have hdiff_abs : |strongComposite SD CD ε x y - CD.u0 x y| ≤
        CD.M_jump * Eb := by
      dsimp only [strongComposite]
      have hsub : CD.u0 x y + CD.hR y * Real.exp (-SD.drift D.b * (D.b - x) / ε) -
          CD.u0 x y = CD.hR y * Eb := by
        dsimp [Eb, t]; ring
      rw [hsub, abs_mul, abs_of_pos hEb_pos]
      exact mul_le_mul_of_nonneg_right (CD.hhR_bound y) hEb_pos.le
    have hlip := CD.hB_lip x hx y
      (strongComposite SD CD ε x y) (CD.u0 x y) hV_RB (hub.trans CD.hRB_u0)
    have hVle : |strongComposite SD CD ε x y - CD.u0 x y| ≤ CD.M_jump * E := by
      calc
        _ ≤ CD.M_jump * Eb := hdiff_abs
        _ ≤ CD.M_jump * E := by
          exact mul_le_mul_of_nonneg_left hEb_le_E CD.hM_jump
    calc
      _ ≤ CD.L_Bu * |strongComposite SD CD ε x y - CD.u0 x y| := hlip
      _ ≤ CD.L_Bu * (CD.M_jump * E) :=
        mul_le_mul_of_nonneg_left hVle CD.hL_Bu
      _ = strongJ2 SD CD * E := by unfold strongJ2; ring
  -- collect
  have htri : |(-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y) -
        ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε) +
        CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
          (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b) +
        (totalB SD x y (strongComposite SD CD ε x y) -
          totalB SD x y (CD.u0 x y)))| ≤
      ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
        (strongJ1 SD CD + strongJ2 SD CD) * E := by
    have h1 : |(-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y))| ≤
        ε * (CD.M_uxx + CD.M_uyy) := ht1
    have h2 : |-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε)| ≤
        ε * CD.M_jump2 := ht2
    have h3 : |CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
          (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b)| ≤
        strongJ1 SD CD * E := hdrift_term
    have h4 : |totalB SD x y (strongComposite SD CD ε x y) -
          totalB SD x y (CD.u0 x y)| ≤ strongJ2 SD CD * E := hreaction
    -- use generic nested triangle with explicit adds
    have hstep1 := abs_add_le
      (-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)) (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε))
    have hstep2 := abs_add_le
      ((-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)) +
        (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε)))
      (CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
          (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b))
    have hstep3 := abs_add_le
      (((-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)) +
        (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε))) +
        CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
          (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b))
      (totalB SD x y (strongComposite SD CD ε x y) -
        totalB SD x y (CD.u0 x y))
    have hrewrite : (-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y) -
        ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε) +
        CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
          (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b) +
        (totalB SD x y (strongComposite SD CD ε x y) -
          totalB SD x y (CD.u0 x y))) =
        (((-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)) +
          (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε))) +
          CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
            (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b)) +
          (totalB SD x y (strongComposite SD CD ε x y) -
            totalB SD x y (CD.u0 x y)) := by ring
    rw [hrewrite]
    have hstep0 := abs_add_le
      (-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y))
      (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε))
    have hrow : |-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y) -
        ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε)| ≤
        ε * (CD.M_uxx + CD.M_uyy) + ε * CD.M_jump2 := by
      have heq : -ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y) -
          ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε) =
          (-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)) +
            (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε)) := by ring
      rw [heq]
      exact hstep0.trans (add_le_add h1 h2)
    have htot1 : |((-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)) +
          (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε))) +
          CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
            (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b)| ≤
        ε * (CD.M_uxx + CD.M_uyy) + ε * CD.M_jump2 + strongJ1 SD CD * E := by
      have hrow' : |(-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)) +
          (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε))| ≤
          ε * (CD.M_uxx + CD.M_uyy) + ε * CD.M_jump2 := by
        exact hstep0.trans (add_le_add h1 h2)
      exact hstep2.trans (add_le_add hrow' h3)
    have htot2 : |(((-ε * (CD.u0Jet.uxx x y + CD.u0Jet.uyy x y)) +
          (-ε * CD.hR_yy y * Real.exp (-SD.drift D.b * t / ε))) +
          CD.hR y * Real.exp (-SD.drift D.b * t / ε) *
            (SD.drift D.b / ε) * (SD.drift x - SD.drift D.b)) +
          (totalB SD x y (strongComposite SD CD ε x y) -
            totalB SD x y (CD.u0 x y))| ≤
        ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
          (strongJ1 SD CD + strongJ2 SD CD) * E := by
      have hadd : (ε * (CD.M_uxx + CD.M_uyy) + ε * CD.M_jump2 +
            strongJ1 SD CD * E) + strongJ2 SD CD * E =
          ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
            (strongJ1 SD CD + strongJ2 SD CD) * E := by ring
      exact hstep3.trans ((add_le_add htot1 h4).trans (le_of_eq hadd))
    exact htot2
  exact htri

private lemma strongBarrier_nonneg {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ strongBarrier SD CD ε x := by
  have hγpos : 0 < strongGamma SD CD := by
    unfold strongGamma
    linarith [CD.ha0_pos]
  unfold strongBarrier
  have h0 := (strongM0_pos SD CD).le
  have h1 := (strongM1_pos SD CD).le
  have hE := (Real.exp_pos (-strongGamma SD CD * (D.b - x) / ε)).le
  positivity

private lemma strongBarrier_pos {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < strongBarrier SD CD ε x := by
  unfold strongBarrier
  have h0 := strongM0_pos SD CD
  have h1 := strongM1_pos SD CD
  have hE := Real.exp_pos (-strongGamma SD CD * (D.b - x) / ε)
  have hterm : 0 < ε * strongM1 SD CD *
      Real.exp (-strongGamma SD CD * (D.b - x) / ε) := by positivity
  have hbase : 0 < ε * strongM0 SD CD := mul_pos hε h0
  linarith

private lemma strongBarrier_le {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.closed) :
    strongBarrier SD CD ε x ≤
      ε * (strongM0 SD CD + strongM1 SD CD) := by
  have hγpos : 0 < strongGamma SD CD := by
    unfold strongGamma; linarith [CD.ha0_pos]
  have hdx : 0 ≤ D.b - x := sub_nonneg.mpr hx.2
  have hexp_le : Real.exp (-strongGamma SD CD * (D.b - x) / ε) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ strongGamma SD CD * (D.b - x) / ε :=
      div_nonneg (mul_nonneg hγpos.le hdx) hε.le
    have harg : -strongGamma SD CD * (D.b - x) / ε =
        -(strongGamma SD CD * (D.b - x) / ε) := by ring
    rw [harg]; linarith
  unfold strongBarrier
  have h1 := strongM1_pos SD CD
  have hmul := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hε.le h1.le)
  nlinarith

private theorem strongM0_scaled {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD) :
    CD.M_uxx + CD.M_uyy + CD.M_jump2 ≤ SD.c0 * strongM0 SD CD := by
  have hLpos : 0 < D.b - D.a := sub_pos.mpr D.hab
  have hden : 0 ≤ CD.M_jump / (CD.a0 * (D.b - D.a)) :=
    div_nonneg CD.hM_jump (mul_pos CD.ha0_pos hLpos).le
  have hle : (CD.M_uxx + CD.M_uyy + CD.M_jump2) / SD.c0 ≤ strongM0 SD CD := by
    unfold strongM0
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle SD.hc0.le
  have hcancel : SD.c0 * ((CD.M_uxx + CD.M_uyy + CD.M_jump2) / SD.c0) =
      CD.M_uxx + CD.M_uyy + CD.M_jump2 := by
    field_simp [SD.hc0.ne']
  rwa [hcancel] at hmul

private theorem strongM1_absorbs {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD) :
    strongJ1 SD CD + strongJ2 SD CD ≤
      strongM1 SD CD * (CD.a0 ^ 2 / 4) := by
  have ha2 : 0 < CD.a0 ^ 2 := sq_pos_of_pos CD.ha0_pos
  unfold strongM1
  have ha0ne : CD.a0 ≠ 0 := CD.ha0_pos.ne'
  have hcalc : ((strongJ1 SD CD + strongJ2 SD CD) * 4 / CD.a0 ^ 2 + 1) *
      (CD.a0 ^ 2 / 4) = strongJ1 SD CD + strongJ2 SD CD + CD.a0 ^ 2 / 4 := by
    field_simp [ha0ne]
  rw [hcalc]
  have : 0 ≤ CD.a0 ^ 2 / 4 := by positivity
  linarith

private theorem strongGamma_absorption {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {x : ℝ} (hx : x ∈ D.closed) :
    CD.a0 ^ 2 / 4 ≤ strongGamma SD CD * (SD.drift x - strongGamma SD CD) := by
  have ha : CD.a0 ≤ SD.drift x := CD.ha0 x hx
  have hγ : strongGamma SD CD = CD.a0 / 2 := rfl
  have hpos : 0 < CD.a0 := CD.ha0_pos
  rw [hγ]
  nlinarith

private lemma strong_low_formula {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (fun x y => strongComposite SD CD ε x y - strongBarrier SD CD ε x)
      (stripJetSub (strongCompositeJet SD CD ε hε) (strongBarrierJet SD CD ε hε)) x y =
    semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y +
    (ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε)) -
      SD.drift x * (strongM1 SD CD * strongGamma SD CD *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε))) +
    (totalB SD x y (strongComposite SD CD ε x y - strongBarrier SD CD ε x) -
      totalB SD x y (strongComposite SD CD ε x y)) := by
  have hux : (stripJetSub (strongCompositeJet SD CD ε hε)
      (strongBarrierJet SD CD ε hε)).ux x y =
      (strongCompositeJet SD CD ε hε).ux x y -
        (strongBarrierJet SD CD ε hε).ux x y := rfl
  have huxx : (stripJetSub (strongCompositeJet SD CD ε hε)
      (strongBarrierJet SD CD ε hε)).uxx x y =
      (strongCompositeJet SD CD ε hε).uxx x y -
        (strongBarrierJet SD CD ε hε).uxx x y := rfl
  have huyy : (stripJetSub (strongCompositeJet SD CD ε hε)
      (strongBarrierJet SD CD ε hε)).uyy x y =
      (strongCompositeJet SD CD ε hε).uyy x y -
        (strongBarrierJet SD CD ε hε).uyy x y := rfl
  unfold semilinearResidual
  rw [hux, huxx, huyy]
  have hPux : (strongBarrierJet SD CD ε hε).ux x y =
      strongM1 SD CD * strongGamma SD CD *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε) := rfl
  have hPuxx : (strongBarrierJet SD CD ε hε).uxx x y =
      strongM1 SD CD * strongGamma SD CD ^ 2 / ε *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε) := rfl
  have hPuyy : (strongBarrierJet SD CD ε hε).uyy x y = 0 := rfl
  rw [hPux, hPuxx, hPuyy]
  ring

private lemma strong_high_formula {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (fun x y => strongComposite SD CD ε x y + strongBarrier SD CD ε x)
      (stripJetAdd (strongCompositeJet SD CD ε hε) (strongBarrierJet SD CD ε hε)) x y =
    semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y +
    (-ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε)) +
      SD.drift x * (strongM1 SD CD * strongGamma SD CD *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε))) +
    (totalB SD x y (strongComposite SD CD ε x y + strongBarrier SD CD ε x) -
      totalB SD x y (strongComposite SD CD ε x y)) := by
  have hux : (stripJetAdd (strongCompositeJet SD CD ε hε)
      (strongBarrierJet SD CD ε hε)).ux x y =
      (strongCompositeJet SD CD ε hε).ux x y +
        (strongBarrierJet SD CD ε hε).ux x y := rfl
  have huxx : (stripJetAdd (strongCompositeJet SD CD ε hε)
      (strongBarrierJet SD CD ε hε)).uxx x y =
      (strongCompositeJet SD CD ε hε).uxx x y +
        (strongBarrierJet SD CD ε hε).uxx x y := rfl
  have huyy : (stripJetAdd (strongCompositeJet SD CD ε hε)
      (strongBarrierJet SD CD ε hε)).uyy x y =
      (strongCompositeJet SD CD ε hε).uyy x y +
        (strongBarrierJet SD CD ε hε).uyy x y := rfl
  unfold semilinearResidual
  rw [hux, huxx, huyy]
  have hPux : (strongBarrierJet SD CD ε hε).ux x y =
      strongM1 SD CD * strongGamma SD CD *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε) := rfl
  have hPuxx : (strongBarrierJet SD CD ε hε).uxx x y =
      strongM1 SD CD * strongGamma SD CD ^ 2 / ε *
        Real.exp (-strongGamma SD CD * (D.b - x) / ε) := rfl
  have hPuyy : (strongBarrierJet SD CD ε hε).uyy x y = 0 := rfl
  rw [hPux, hPuxx, hPuyy]
  ring

private lemma strong_boundary_left {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    |strongComposite SD CD ε D.a y - bdyLeftFun SD.B y| ≤
      strongBarrier SD CD ε D.a := by
  have hLpos : 0 < D.b - D.a := sub_pos.mpr D.hab
  have hab : CD.a0 ≤ SD.drift D.b := CD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hdiff : strongComposite SD CD ε D.a y - bdyLeftFun SD.B y =
      CD.hR y * Real.exp (-SD.drift D.b * (D.b - D.a) / ε) := by
    dsimp only [strongComposite]
    rw [CD.hleft_in y]
    ring
  rw [hdiff]
  have hγpos : 0 < strongGamma SD CD := by
    unfold strongGamma; linarith [CD.ha0_pos]
  have hdx : 0 ≤ D.b - D.a := hLpos.le
  have hEpos := Real.exp_pos (-SD.drift D.b * (D.b - D.a) / ε)
  have hE_le : Real.exp (-SD.drift D.b * (D.b - D.a) / ε) ≤
      Real.exp (-CD.a0 * (D.b - D.a) / ε) := by
    apply Real.exp_le_exp.mpr
    have harg1 : -SD.drift D.b * (D.b - D.a) / ε =
        -(SD.drift D.b * (D.b - D.a) / ε) := by ring
    have harg2 : -CD.a0 * (D.b - D.a) / ε =
        -(CD.a0 * (D.b - D.a) / ε) := by ring
    rw [harg1, harg2]
    have hdiv : CD.a0 * (D.b - D.a) / ε ≤
        SD.drift D.b * (D.b - D.a) / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab hdx) hε.le
    linarith
  have hu_pos : 0 < CD.a0 * (D.b - D.a) / ε :=
    div_pos (mul_pos CD.ha0_pos hLpos) hε
  have hE_inv : Real.exp (-CD.a0 * (D.b - D.a) / ε) ≤
      1 / (CD.a0 * (D.b - D.a) / ε) := by
    have harg : -CD.a0 * (D.b - D.a) / ε =
        -(CD.a0 * (D.b - D.a) / ε) := by ring
    rw [harg]
    exact exp_neg_le_inv hu_pos
  have hE_le_eps : Real.exp (-CD.a0 * (D.b - D.a) / ε) ≤
      ε / (CD.a0 * (D.b - D.a)) := by
    calc
      _ ≤ 1 / (CD.a0 * (D.b - D.a) / ε) := hE_inv
      _ = ε / (CD.a0 * (D.b - D.a)) := by field_simp [hε.ne']
  have hEbound := hE_le.trans hE_le_eps
  have hR_bound : |CD.hR y| ≤ CD.M_jump := CD.hhR_bound y
  have hprod : |CD.hR y * Real.exp (-SD.drift D.b * (D.b - D.a) / ε)| ≤
      ε * (CD.M_jump / (CD.a0 * (D.b - D.a))) := by
    rw [abs_mul, abs_of_pos hEpos]
    calc
      |CD.hR y| * Real.exp (-SD.drift D.b * (D.b - D.a) / ε)
          ≤ CD.M_jump * (ε / (CD.a0 * (D.b - D.a))) :=
        mul_le_mul hR_bound hEbound hEpos.le CD.hM_jump
      _ = ε * (CD.M_jump / (CD.a0 * (D.b - D.a))) := by ring
  have hM0_ge : CD.M_jump / (CD.a0 * (D.b - D.a)) ≤ strongM0 SD CD := by
    unfold strongM0
    have h1 : 0 ≤ (CD.M_uxx + CD.M_uyy + CD.M_jump2) / SD.c0 :=
      div_nonneg (by linarith [CD.hM_uxx, CD.hM_uyy, CD.hM_jump2]) SD.hc0.le
    linarith
  have hleM0 : |strongComposite SD CD ε D.a y - bdyLeftFun SD.B y| ≤
      ε * strongM0 SD CD := by
    rw [hdiff]
    calc
      |CD.hR y * Real.exp (-SD.drift D.b * (D.b - D.a) / ε)|
          ≤ ε * (CD.M_jump / (CD.a0 * (D.b - D.a))) := hprod
      _ ≤ ε * strongM0 SD CD := mul_le_mul_of_nonneg_left hM0_ge hε.le
  have hΦge : ε * strongM0 SD CD ≤ strongBarrier SD CD ε D.a := by
    unfold strongBarrier
    have hterm : 0 ≤ ε * strongM1 SD CD *
        Real.exp (-strongGamma SD CD * (D.b - D.a) / ε) := by
      have := (strongM1_pos SD CD).le
      positivity
    linarith
  have hleM0' : |CD.hR y * Real.exp (-SD.drift D.b * (D.b - D.a) / ε)| ≤
      ε * strongM0 SD CD := by
    simpa only [hdiff] using hleM0
  exact hleM0'.trans hΦge

private lemma strong_low_residual_nonpos {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (fun x y => strongComposite SD CD ε x y - strongBarrier SD CD ε x)
      (stripJetSub (strongCompositeJet SD CD ε hε) (strongBarrierJet SD CD ε hε)) x y ≤ 0 := by
  have hxcl : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  let E : ℝ := Real.exp (-strongGamma SD CD * (D.b - x) / ε)
  have hEpos : 0 < E := Real.exp_pos _
  have hE_nonneg : 0 ≤ E := hEpos.le
  have hγpos : 0 < strongGamma SD CD := by
    unfold strongGamma; linarith [CD.ha0_pos]
  have hp := strong_residual_abs_le SD CD hε hxcl y
  have hRV_le : semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y ≤
      ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
        (strongJ1 SD CD + strongJ2 SD CD) * E := by
    have := (le_abs_self _).trans hp
    simpa only [E] using this
  have hΦpos := strongBarrier_pos SD CD hε x
  have hΦnonneg := hΦpos.le
  have hBdiff : totalB SD x y (strongComposite SD CD ε x y - strongBarrier SD CD ε x) -
        totalB SD x y (strongComposite SD CD ε x y) ≤
      -SD.c0 * strongBarrier SD CD ε x := by
    have hlow := SD.hBlower x hx y
      (strongComposite SD CD ε x y) (strongComposite SD CD ε x y - strongBarrier SD CD ε x)
      (by linarith [hΦnonneg])
    dsimp only [totalB] at hlow ⊢
    linarith
  have hop_le :
      (ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε * E) -
        SD.drift x * (strongM1 SD CD * strongGamma SD CD * E)) ≤
      -(strongJ1 SD CD + strongJ2 SD CD) * E := by
    have hop_eq :
        ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε * E) -
          SD.drift x * (strongM1 SD CD * strongGamma SD CD * E) =
        strongM1 SD CD * E * strongGamma SD CD *
          (SD.drift x - strongGamma SD CD) * (-1) := by
      field_simp [hε.ne']
      ring
    rw [hop_eq]
    have h1 := strongM1_absorbs SD CD
    have hγabs := strongGamma_absorption SD CD hxcl
    have hM1ge := (strongM1_pos SD CD).le
    have hmul1 : strongM1 SD CD * (CD.a0 ^ 2 / 4) ≤
        strongM1 SD CD * (strongGamma SD CD * (SD.drift x - strongGamma SD CD)) :=
      mul_le_mul_of_nonneg_left hγabs hM1ge
    have habs : strongJ1 SD CD + strongJ2 SD CD ≤
        strongM1 SD CD * (strongGamma SD CD * (SD.drift x - strongGamma SD CD)) :=
      h1.trans hmul1
    have hmul2 := mul_le_mul_of_nonneg_right habs hE_nonneg
    have hEq : strongM1 SD CD * (strongGamma SD CD *
          (SD.drift x - strongGamma SD CD)) * E =
        strongM1 SD CD * E * strongGamma SD CD *
          (SD.drift x - strongGamma SD CD) := by ring
    have hgoal : (strongJ1 SD CD + strongJ2 SD CD) * E ≤
        strongM1 SD CD * E * strongGamma SD CD *
          (SD.drift x - strongGamma SD CD) := by
      simpa only [hEq] using hmul2
    have hnegl : strongM1 SD CD * E * strongGamma SD CD *
          (SD.drift x - strongGamma SD CD) * (-1) =
        -(strongM1 SD CD * E * strongGamma SD CD *
          (SD.drift x - strongGamma SD CD)) := by ring
    have hnegr : -(strongJ1 SD CD + strongJ2 SD CD) * E =
        -((strongJ1 SD CD + strongJ2 SD CD) * E) := by ring
    rw [hnegl, hnegr]
    exact neg_le_neg hgoal
  have hΦge : ε * strongM0 SD CD ≤ strongBarrier SD CD ε x := by
    unfold strongBarrier
    have hterm : 0 ≤ ε * strongM1 SD CD * E := by
      have := (strongM1_pos SD CD).le
      positivity
    linarith
  have hc0Φ : ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) ≤
      SD.c0 * strongBarrier SD CD ε x := by
    have hM0 := strongM0_scaled SD CD
    have hmul := mul_le_mul_of_nonneg_left hM0 hε.le
    have hΦc := mul_le_mul_of_nonneg_left hΦge SD.hc0.le
    have hcomm : ε * (SD.c0 * strongM0 SD CD) =
        SD.c0 * (ε * strongM0 SD CD) := by ring
    linarith
  have hform := strong_low_formula SD CD hε x y
  have hformE : semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (fun x y => strongComposite SD CD ε x y - strongBarrier SD CD ε x)
      (stripJetSub (strongCompositeJet SD CD ε hε) (strongBarrierJet SD CD ε hε)) x y =
      semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
        (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y +
      (ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε * E) -
        SD.drift x * (strongM1 SD CD * strongGamma SD CD * E)) +
      (totalB SD x y (strongComposite SD CD ε x y - strongBarrier SD CD ε x) -
        totalB SD x y (strongComposite SD CD ε x y)) := by
    simpa only [E] using hform
  rw [hformE]
  have hsum : semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y +
      (ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε * E) -
        SD.drift x * (strongM1 SD CD * strongGamma SD CD * E)) +
      (totalB SD x y (strongComposite SD CD ε x y - strongBarrier SD CD ε x) -
        totalB SD x y (strongComposite SD CD ε x y)) ≤
      (ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
        (strongJ1 SD CD + strongJ2 SD CD) * E) +
      (-(strongJ1 SD CD + strongJ2 SD CD) * E) +
      (-SD.c0 * strongBarrier SD CD ε x) := by
    exact add_le_add (add_le_add hRV_le hop_le) hBdiff
  have hnegΦ : -SD.c0 * strongBarrier SD CD ε x ≤
      -(ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2)) := by
    have := neg_le_neg hc0Φ
    simpa only [neg_mul] using this
  have hzero : (ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
        (strongJ1 SD CD + strongJ2 SD CD) * E) +
      (-(strongJ1 SD CD + strongJ2 SD CD) * E) +
      (-SD.c0 * strongBarrier SD CD ε x) ≤ 0 := by
    have hrew : (ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
        (strongJ1 SD CD + strongJ2 SD CD) * E) +
        (-(strongJ1 SD CD + strongJ2 SD CD) * E) +
        (-SD.c0 * strongBarrier SD CD ε x) =
        ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
          (-SD.c0 * strongBarrier SD CD ε x) := by ring
    rw [hrew]
    have hsum' := add_le_add_left hnegΦ
      (ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2))
    have hcancel : -(ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2)) +
        ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) = 0 := by ring
    rw [hcancel] at hsum'
    simpa only [add_comm] using hsum'
  exact le_trans hsum hzero

private lemma strong_high_residual_nonneg {D : Domain1D} {q : ℕ}
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    0 ≤ semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (fun x y => strongComposite SD CD ε x y + strongBarrier SD CD ε x)
      (stripJetAdd (strongCompositeJet SD CD ε hε) (strongBarrierJet SD CD ε hε)) x y := by
  have hxcl : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  let E : ℝ := Real.exp (-strongGamma SD CD * (D.b - x) / ε)
  have hEpos : 0 < E := Real.exp_pos _
  have hE_nonneg : 0 ≤ E := hEpos.le
  have hγpos : 0 < strongGamma SD CD := by
    unfold strongGamma; linarith [CD.ha0_pos]
  have hp := strong_residual_abs_le SD CD hε hxcl y
  have hRV_ge : -(ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
        (strongJ1 SD CD + strongJ2 SD CD) * E) ≤
      semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
        (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y := by
    have hp' : |semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
        (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y| ≤
        ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
          (strongJ1 SD CD + strongJ2 SD CD) * E := by
      simpa only [E] using hp
    exact (neg_le_neg hp').trans (neg_abs_le _)
  have hΦpos := strongBarrier_pos SD CD hε x
  have hΦnonneg := hΦpos.le
  have hBdiff : SD.c0 * strongBarrier SD CD ε x ≤
      totalB SD x y (strongComposite SD CD ε x y + strongBarrier SD CD ε x) -
        totalB SD x y (strongComposite SD CD ε x y) := by
    have hhigh := SD.hBlower x hx y
      (strongComposite SD CD ε x y + strongBarrier SD CD ε x)
      (strongComposite SD CD ε x y) (by linarith [hΦnonneg])
    dsimp only [totalB] at hhigh ⊢
    linarith
  have hop_ge :
      (strongJ1 SD CD + strongJ2 SD CD) * E ≤
      (-ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε * E) +
        SD.drift x * (strongM1 SD CD * strongGamma SD CD * E)) := by
    have hop_eq :
        -ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε * E) +
          SD.drift x * (strongM1 SD CD * strongGamma SD CD * E) =
        strongM1 SD CD * E * strongGamma SD CD *
          (SD.drift x - strongGamma SD CD) := by
      field_simp [hε.ne']
      ring
    rw [hop_eq]
    have h1 := strongM1_absorbs SD CD
    have hγabs := strongGamma_absorption SD CD hxcl
    have hM1ge := (strongM1_pos SD CD).le
    have hmul1 : strongM1 SD CD * (CD.a0 ^ 2 / 4) ≤
        strongM1 SD CD * (strongGamma SD CD * (SD.drift x - strongGamma SD CD)) :=
      mul_le_mul_of_nonneg_left hγabs hM1ge
    have habs : strongJ1 SD CD + strongJ2 SD CD ≤
        strongM1 SD CD * (strongGamma SD CD * (SD.drift x - strongGamma SD CD)) :=
      h1.trans hmul1
    have hmul2 := mul_le_mul_of_nonneg_right habs hE_nonneg
    have hEq : strongM1 SD CD * (strongGamma SD CD *
          (SD.drift x - strongGamma SD CD)) * E =
        strongM1 SD CD * E * strongGamma SD CD *
          (SD.drift x - strongGamma SD CD) := by ring
    have hgoal : (strongJ1 SD CD + strongJ2 SD CD) * E ≤
        strongM1 SD CD * E * strongGamma SD CD *
          (SD.drift x - strongGamma SD CD) := by
      simpa only [hEq] using hmul2
    exact hgoal
  have hΦge : ε * strongM0 SD CD ≤ strongBarrier SD CD ε x := by
    unfold strongBarrier
    have hterm : 0 ≤ ε * strongM1 SD CD * E := by
      have := (strongM1_pos SD CD).le
      positivity
    linarith
  have hc0Φ : ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) ≤
      SD.c0 * strongBarrier SD CD ε x := by
    have hM0 := strongM0_scaled SD CD
    have hmul := mul_le_mul_of_nonneg_left hM0 hε.le
    have hΦc := mul_le_mul_of_nonneg_left hΦge SD.hc0.le
    have hcomm : ε * (SD.c0 * strongM0 SD CD) =
        SD.c0 * (ε * strongM0 SD CD) := by ring
    linarith
  have hform := strong_high_formula SD CD hε x y
  have hformE : semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
      (fun x y => strongComposite SD CD ε x y + strongBarrier SD CD ε x)
      (stripJetAdd (strongCompositeJet SD CD ε hε) (strongBarrierJet SD CD ε hε)) x y =
      semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
        (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y +
      (-ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε * E) +
        SD.drift x * (strongM1 SD CD * strongGamma SD CD * E)) +
      (totalB SD x y (strongComposite SD CD ε x y + strongBarrier SD CD ε x) -
        totalB SD x y (strongComposite SD CD ε x y)) := by
    simpa only [E] using hform
  rw [hformE]
  have hεM_Bdiff : ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) ≤
      totalB SD x y (strongComposite SD CD ε x y + strongBarrier SD CD ε x) -
        totalB SD x y (strongComposite SD CD ε x y) := hc0Φ.trans hBdiff
  have hsum : -(ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
        (strongJ1 SD CD + strongJ2 SD CD) * E) +
      (strongJ1 SD CD + strongJ2 SD CD) * E +
      ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) ≤
      semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
        (strongComposite SD CD ε) (strongCompositeJet SD CD ε hε) x y +
      (-ε * (strongM1 SD CD * strongGamma SD CD ^ 2 / ε * E) +
        SD.drift x * (strongM1 SD CD * strongGamma SD CD * E)) +
      (totalB SD x y (strongComposite SD CD ε x y + strongBarrier SD CD ε x) -
        totalB SD x y (strongComposite SD CD ε x y)) := by
    exact add_le_add (add_le_add hRV_ge hop_ge) hεM_Bdiff
  have hzero : -(ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) +
        (strongJ1 SD CD + strongJ2 SD CD) * E) +
      (strongJ1 SD CD + strongJ2 SD CD) * E +
      ε * (CD.M_uxx + CD.M_uyy + CD.M_jump2) = 0 := by ring
  simpa only [hzero] using hsum

/-- Theorem II: strong outflow nonlinear layer with uniform `O(ε)` error and
global uniqueness among classical solutions. -/
theorem nonlinear_strong_outflow_uniform_error {D : Domain1D} {q : ℕ} (hq : 2 ≤ q)
    (SD : SemilinearStripData D q) (CD : StrongOutflowData SD) :
    ∃ K : ℝ, K = strongM0 SD CD + strongM1 SD CD ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ _hε : 0 < ε,
        ∃ uStar : Wq q D,
          ∃ J : StripEllipticJet2D (stripOfDomain D) (modeFunction uStar),
            (∀ x ∈ D.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
            (∀ x ∈ D.interior, ∀ y,
              -ε * J.uxx x y - ε * J.uyy x y +
                SD.drift x * J.ux x y + SD.c * modeFunction uStar x y +
                SD.N_pt x y (modeFunction uStar x y) = eval SD.F x y) ∧
            (∀ y, modeFunction uStar D.a y = bdyLeftFun SD.B y) ∧
            (∀ y, modeFunction uStar D.b y = bdyRightFun SD.B y) ∧
            (∀ (v : ℝ → ℝ → ℝ) (Jv : StripEllipticJet2D (stripOfDomain D) v),
              (∀ x ∈ D.interior, ∀ y,
                -ε * Jv.uxx x y - ε * Jv.uyy x y +
                  SD.drift x * Jv.ux x y + SD.c * v x y +
                  SD.N_pt x y (v x y) = eval SD.F x y) →
              (∀ y, v D.a y = bdyLeftFun SD.B y) →
              (∀ y, v D.b y = bdyRightFun SD.B y) →
              ∀ x ∈ D.closed, ∀ y, modeFunction uStar x y = v x y) ∧
            (∀ x ∈ D.closed, ∀ y,
              |modeFunction uStar x y - strongComposite SD CD ε x y| ≤
                K * ε) := by
  refine ⟨strongM0 SD CD + strongM1 SD CD, rfl,
    add_pos (strongM0_pos SD CD) (strongM1_pos SD CD), ?_⟩
  intro ε hε
  have hRmap := Rmap_of_data hε SD SD.hdrift
  obtain ⟨uStar, huStar_norm, hfix, huniq, J, heval, hpde, hleft, hright⟩ :=
    semilinear_strip_exists_unique hq hε SD.hc SD.drift SD.hdrift SD.F SD.B
      SD.N SD.N_pt SD.hN_eval SD.hR SD.hM SD.hL SD.hN_bound SD.hN_lip hRmap SD.hLc
  refine ⟨uStar, J, heval, ?_, hleft, hright, ?_, ?_⟩
  · intro x hx y
    exact hpde x hx y
  · intro v Jv hvPDE hvleft hvright
    exact semilinear_strip_classical_uniqueness (D := D) (q := q) (ν := ε)
      (c := SD.c) hε SD.drift SD.F SD.B SD.N_pt (uStar := uStar) (J := J)
      hpde hleft hright (v := v) (Jv := Jv) hvPDE hvleft hvright SD.hmono
  · let V : ℝ → ℝ → ℝ := fun x y => strongComposite SD CD ε x y
    let Φ : ℝ → ℝ := fun x => strongBarrier SD CD ε x
    let Vjet := strongCompositeJet SD CD ε hε
    let Pjet := strongBarrierJet SD CD ε hε
    let lowJet := stripJetSub Vjet Pjet
    let highJet := stripJetAdd Vjet Pjet
    have hlo_res : ∀ x ∈ D.interior, ∀ y,
        semilinearResidual (ν₁ := ε) (ν₂ := ε)
          (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
          (fun x y => V x y - Φ x) lowJet x y ≤ 0 := by
      intro x hx y
      exact strong_low_residual_nonpos SD CD hε hx y
    have hhi_res : ∀ x ∈ D.interior, ∀ y,
        0 ≤ semilinearResidual (ν₁ := ε) (ν₂ := ε)
          (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
          (fun x y => V x y + Φ x) highJet x y := by
      intro x hx y
      exact strong_high_residual_nonneg SD CD hε hx y
    have hleftle : ∀ y, V D.a y - Φ D.a ≤ bdyLeftFun SD.B y := by
      intro y
      have h := abs_le.mp (strong_boundary_left SD CD hε y)
      dsimp only [V, Φ]
      linarith [h.1]
    have hleftge : ∀ y, bdyLeftFun SD.B y ≤ V D.a y + Φ D.a := by
      intro y
      have h := abs_le.mp (strong_boundary_left SD CD hε y)
      dsimp only [V, Φ]
      linarith [h.2]
    have hVb : ∀ y, V D.b y = bdyRightFun SD.B y := by
      intro y
      dsimp only [V, strongComposite]
      have hexp1 : Real.exp (-SD.drift D.b * (D.b - D.b) / ε) = 1 := by
        rw [sub_self, mul_zero, zero_div, Real.exp_zero]
      rw [hexp1, CD.hR_def y]
      ring
    have hrightle : ∀ y, V D.b y - Φ D.b ≤ bdyRightFun SD.B y := by
      intro y
      have hΦnonneg := strongBarrier_nonneg SD CD hε (D.b)
      rw [hVb y]
      dsimp only [Φ]
      linarith
    have hrightge : ∀ y, bdyRightFun SD.B y ≤ V D.b y + Φ D.b := by
      intro y
      have hΦnonneg := strongBarrier_nonneg SD CD hε (D.b)
      rw [hVb y]
      dsimp only [Φ]
      linarith [hΦnonneg]
    have hzeroJ : ∀ x ∈ D.interior, ∀ y,
        semilinearResidual (ν₁ := ε) (ν₂ := ε)
          (fun x _ => SD.drift x) (fun _ _ => 0) (totalB SD) (totalF SD)
          (modeFunction uStar) J x y = 0 := by
      intro x hx y
      unfold semilinearResidual totalB totalF
      have hp := hpde x hx y
      linarith
    have hlower : ∀ x ∈ D.closed, ∀ y, V x y - Φ x ≤ modeFunction uStar x y := by
      refine semilinear_strip_comparison hε hε
        (a₁ := fun x _ => SD.drift x) (a₂ := fun _ _ => 0) (B := totalB SD)
        (F := totalF SD) (G := bdyLeftFun SD.B) (H := bdyRightFun SD.B)
        (u := fun x y => V x y - Φ x) (v := modeFunction uStar)
        (U := lowJet) (V := J) ?_ ?_ ?_ (strictMono_of_lower SD)
      · intro x hx y
        have hres := hlo_res x hx y
        have hz := hzeroJ x hx y
        rw [hz]
        exact hres
      · intro y
        change V D.a y - Φ D.a ≤ modeFunction uStar D.a y
        rw [hleft y]
        exact hleftle y
      · intro y
        change V D.b y - Φ D.b ≤ modeFunction uStar D.b y
        rw [hright y]
        exact hrightle y
    have hupper : ∀ x ∈ D.closed, ∀ y, modeFunction uStar x y ≤ V x y + Φ x := by
      refine semilinear_strip_comparison hε hε
        (a₁ := fun x _ => SD.drift x) (a₂ := fun _ _ => 0) (B := totalB SD)
        (F := totalF SD) (G := bdyLeftFun SD.B) (H := bdyRightFun SD.B)
        (u := modeFunction uStar) (v := fun x y => V x y + Φ x)
        (U := J) (V := highJet) ?_ ?_ ?_ (strictMono_of_lower SD)
      · intro x hx y
        have hres := hhi_res x hx y
        have hz := hzeroJ x hx y
        rw [hz]
        exact hres
      · intro y
        change modeFunction uStar D.a y ≤ V D.a y + Φ D.a
        rw [hleft y]
        exact hleftge y
      · intro y
        change modeFunction uStar D.b y ≤ V D.b y + Φ D.b
        rw [hright y]
        exact hrightge y
    intro x hx y
    have h1 := hlower x hx y
    have h2 := hupper x hx y
    have hΦle := strongBarrier_le SD CD hε hx
    have hΦnonneg := strongBarrier_nonneg SD CD hε x
    dsimp only [V, Φ] at h1 h2 hΦle hΦnonneg ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quasilinear residual for `-ε Δu + (A₁(x,y,u))u_x + A₂(x,y,u)u_y + B(x,y,u) - F`. -/
def quasiResidual {S : Strip2D} (ε : ℝ)
    (A1 A2 : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (J : StripEllipticJet2D S u) (x y : ℝ) : ℝ :=
  -ε * J.uxx x y - ε * J.uyy x y + A1 x y (u x y) * J.ux x y +
    A2 x y (u x y) * J.uy x y + B x y (u x y) - F x y

/-- Explicit gradient/margin constant used in the quasilinear hypothesis. -/
def quasiM1Const (a0 L_a a_b L_Bu M_jump M_u0 L_tildeA : ℝ) : ℝ :=
  4 * (M_jump * L_a * a_b / ((a0 / 2) * Real.exp 1) + L_Bu * M_jump +
      L_tildeA * (1 + M_u0 + M_jump) * M_jump * a_b) / a0 ^ 2 + 1

def quasiMarginConst (a0 L_a a_b L_Bu M_jump M_u0 L_tildeA M_ux : ℝ) : ℝ :=
  8 * (M_ux + M_jump * |a_b| +
    quasiM1Const a0 L_a a_b L_Bu M_jump M_u0 L_tildeA * (a0 / 2) +
    (1 + M_u0 + M_jump) * (a0 / 2) + 1)

/-- Raw analytic data for the quasilinear outflow barrier theorem. -/
structure QuasilinearOutflowData (D : Domain1D) where
  a : ℝ → ℝ
  a0 : ℝ
  ha0_pos : 0 < a0
  ha0 : ∀ x ∈ D.closed, a0 ≤ a x
  L_a : ℝ
  hL_a : 0 ≤ L_a
  haLip : ∀ x ∈ D.closed, |a x - a D.b| ≤ L_a * (D.b - x)
  tildeA : ℝ → ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ → ℝ
  c0 : ℝ
  hc0 : 0 < c0
  hB_lower : ∀ x ∈ D.closed, ∀ y, ∀ z w : ℝ, w ≤ z →
    c0 * (z - w) ≤ B x y z - B x y w
  L_Bu : ℝ
  hL_Bu : 0 ≤ L_Bu
  R_B : ℝ
  hR_B : 0 ≤ R_B
  L_tildeA : ℝ
  hL_tildeA : 0 ≤ L_tildeA
  hAtilde_lip : ∀ x ∈ D.closed, ∀ y, ∀ z w : ℝ,
    |tildeA x y z - tildeA x y w| ≤ L_tildeA * |z - w|
  hAtilde_growth : ∀ x ∈ D.closed, ∀ y, ∀ z : ℝ,
    |tildeA x y z| ≤ L_tildeA * (1 + |z|)
  F : ℝ → ℝ → ℝ
  G : ℝ → ℝ
  H : ℝ → ℝ
  u0 : ℝ → ℝ → ℝ
  u0Jet : StripEllipticJet2D (stripOfDomain D) u0
  houter : ∀ x ∈ D.closed, ∀ y, a x * u0Jet.ux x y + B x y (u0 x y) = F x y
  hleft_in : ∀ y, u0 D.a y = G y
  M_u0 : ℝ
  M_ux : ℝ
  M_uxx : ℝ
  M_uyy : ℝ
  hM_u0 : 0 ≤ M_u0
  hM_ux : 0 ≤ M_ux
  hM_uxx : 0 ≤ M_uxx
  hM_uyy : 0 ≤ M_uyy
  hu0_bound : ∀ x ∈ D.closed, ∀ y, |u0 x y| ≤ M_u0
  hux_bound : ∀ x ∈ D.closed, ∀ y, |u0Jet.ux x y| ≤ M_ux
  huxx_bound : ∀ x ∈ D.closed, ∀ y, |u0Jet.uxx x y| ≤ M_uxx
  huyy_bound : ∀ x ∈ D.closed, ∀ y, |u0Jet.uyy x y| ≤ M_uyy
  hR : ℝ → ℝ
  hR_y : ℝ → ℝ
  hR_yy : ℝ → ℝ
  hR_def : ∀ y, hR y = H y - u0 D.b y
  hhR_deriv : ∀ y, HasDerivAt hR (hR_y y) y
  hhR_deriv2 : ∀ y, HasDerivAt hR_y (hR_yy y) y
  hhR_periodic : Periodic hR (2 * Real.pi)
  M_jump : ℝ
  M_jump2 : ℝ
  hM_jump : 0 ≤ M_jump
  hM_jump2 : 0 ≤ M_jump2
  hhR_bound : ∀ y, |hR y| ≤ M_jump
  hhR_yy_bound : ∀ y, |hR_yy y| ≤ M_jump2
  hRB_u0 : M_u0 ≤ R_B
  hRB_jump : M_jump ≤ R_B
  hRB_sum : M_u0 + M_jump ≤ R_B
  hB_lip : ∀ x ∈ D.closed, ∀ y, ∀ z1 z2 : ℝ,
    |z1| ≤ R_B → |z2| ≤ R_B →
      |B x y z1 - B x y z2| ≤ L_Bu * |z1 - z2|
  hmargin : c0 > L_tildeA *
    quasiMarginConst a0 L_a (a D.b) L_Bu M_jump M_u0 L_tildeA M_ux

def quasiGamma {D : Domain1D} (QD : QuasilinearOutflowData D) : ℝ := QD.a0 / 2

def quasiJ1 {D : Domain1D} (QD : QuasilinearOutflowData D) : ℝ :=
  QD.M_jump * QD.L_a * QD.a D.b / (quasiGamma QD * Real.exp 1)

def quasiJ2 {D : Domain1D} (QD : QuasilinearOutflowData D) : ℝ :=
  QD.L_Bu * QD.M_jump

def quasiCE {D : Domain1D} (QD : QuasilinearOutflowData D) : ℝ :=
  quasiJ1 QD + quasiJ2 QD +
    QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_jump * QD.a D.b

def quasiM1 {D : Domain1D} (QD : QuasilinearOutflowData D) : ℝ :=
  4 * quasiCE QD / QD.a0 ^ 2 + 1

def quasiM0 {D : Domain1D} (QD : QuasilinearOutflowData D) : ℝ :=
  4 * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
      QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) / QD.c0 +
    QD.M_jump / (QD.a0 * (D.b - D.a)) + 1 + quasiM1 QD

def quasiComposite {D : Domain1D} (QD : QuasilinearOutflowData D)
    (ε x y : ℝ) : ℝ :=
  QD.u0 x y + QD.hR y * Real.exp (-QD.a D.b * (D.b - x) / ε)

def quasiBarrier {D : Domain1D} (QD : QuasilinearOutflowData D)
    (ε x : ℝ) : ℝ :=
  ε * quasiM0 QD + ε * quasiM1 QD *
    Real.exp (-quasiGamma QD * (D.b - x) / ε)

private lemma quasi_exp_deriv {a b ε x : ℝ} :
    HasDerivAt (fun z => Real.exp (-a * (b - z) / ε))
      (Real.exp (-a * (b - x) / ε) * (a / ε)) x := by
  have hbase : HasDerivAt (fun z : ℝ => -a * (b - z) / ε) (a / ε) x := by
    have h1 : HasDerivAt (fun z : ℝ => b - z) (-1) x := by
      simpa only [zero_sub] using (hasDerivAt_id' x).const_sub b
    have h2 := (h1.const_mul (-a)).div_const ε
    convert h2 using 1
    ring
  have hexp := hbase.exp
  exact hexp.congr_deriv (by ring)

private lemma quasi_barrier_normal {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun z => quasiBarrier QD ε z)
      (quasiM1 QD * quasiGamma QD *
        Real.exp (-quasiGamma QD * (D.b - x) / ε)) x ∧
    HasDerivAt (fun z => quasiM1 QD * quasiGamma QD *
        Real.exp (-quasiGamma QD * (D.b - z) / ε))
      (quasiM1 QD * quasiGamma QD ^ 2 / ε *
        Real.exp (-quasiGamma QD * (D.b - x) / ε)) x := by
  have hexp : HasDerivAt (fun z => Real.exp (-quasiGamma QD * (D.b - z) / ε))
      (Real.exp (-quasiGamma QD * (D.b - x) / ε) *
        (quasiGamma QD / ε)) x :=
    quasi_exp_deriv (a := quasiGamma QD) (b := D.b) (ε := ε) (x := x)
  have hmul := (hexp.const_mul (ε * quasiM1 QD)).const_add (ε * quasiM0 QD)
  constructor
  · have hfun : (fun z => quasiBarrier QD ε z) =
        (fun z => ε * quasiM0 QD +
          ε * quasiM1 QD * Real.exp (-quasiGamma QD * (D.b - z) / ε)) := rfl
    rw [hfun]
    refine hmul.congr_deriv ?_
    field_simp [hε.ne']
  · have h2 := hexp.const_mul (quasiM1 QD * quasiGamma QD)
    refine h2.congr_deriv ?_
    field_simp [hε.ne']

private theorem quasi_normal {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    HasDerivAt (fun z => quasiComposite QD ε z y)
      (QD.u0Jet.ux x y + QD.hR y *
        ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε))) x ∧
    HasDerivAt (fun z => QD.u0Jet.ux z y + QD.hR y *
        ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - z) / ε)))
      (QD.u0Jet.uxx x y + QD.hR y *
        ((QD.a D.b / ε) ^ 2 * Real.exp (-QD.a D.b * (D.b - x) / ε))) x := by
  have hxint : (x, y) ∈ (stripOfDomain D).interior := ⟨hx, mem_univ _⟩
  have h0 := QD.u0Jet.dx x y hxint
  have he := quasi_exp_deriv (a := QD.a D.b) (b := D.b) (ε := ε) (x := x)
  have hL : HasDerivAt (fun z => QD.hR y *
      Real.exp (-QD.a D.b * (D.b - z) / ε))
      (QD.hR y * (Real.exp (-QD.a D.b * (D.b - x) / ε) * (QD.a D.b / ε))) x :=
    he.const_mul (QD.hR y)
  constructor
  · have hsum := h0.add hL
    have hfun : (fun z => quasiComposite QD ε z y) =
        (fun z => QD.u0 z y + QD.hR y *
          Real.exp (-QD.a D.b * (D.b - z) / ε)) := rfl
    rw [hfun]
    convert hsum using 1
    ring
  · have h0xx := QD.u0Jet.dxx x y hxint
    have hLx : HasDerivAt (fun z => QD.hR y *
        ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - z) / ε)))
        (QD.hR y * ((QD.a D.b / ε) *
          (Real.exp (-QD.a D.b * (D.b - x) / ε) * (QD.a D.b / ε)))) x :=
      (he.const_mul (QD.a D.b / ε)).const_mul (QD.hR y)
    have hsum := h0xx.add hLx
    convert hsum using 1
    field_simp [hε.ne']

private theorem quasi_tangent {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (_hε : 0 < ε)
    {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    HasDerivAt (quasiComposite QD ε x)
      (QD.u0Jet.uy x y + QD.hR_y y *
        Real.exp (-QD.a D.b * (D.b - x) / ε)) y ∧
    HasDerivAt (fun z => QD.u0Jet.uy x z + QD.hR_y z *
        Real.exp (-QD.a D.b * (D.b - x) / ε))
      (QD.u0Jet.uyy x y + QD.hR_yy y *
        Real.exp (-QD.a D.b * (D.b - x) / ε)) y := by
  have hxint : (x, y) ∈ (stripOfDomain D).interior := ⟨hx, mem_univ _⟩
  have h0 := QD.u0Jet.dy x y hxint
  have hL := (QD.hhR_deriv y).mul_const
    (Real.exp (-QD.a D.b * (D.b - x) / ε))
  constructor
  · have hsum := h0.add hL
    have hfun : quasiComposite QD ε x =
        (fun z => QD.u0 x z + QD.hR z *
          Real.exp (-QD.a D.b * (D.b - x) / ε)) := rfl
    rw [hfun]
    convert hsum using 1
  · have h0y := QD.u0Jet.dyy x y hxint
    have hLy := (QD.hhR_deriv2 y).mul_const
      (Real.exp (-QD.a D.b * (D.b - x) / ε))
    convert (h0y.add hLy) using 1

private theorem quasi_continuous {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (_hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ => quasiComposite QD ε p.1 p.2)
      (stripOfDomain D).closed := by
  have hu0 := QD.u0Jet.continuousOn
  have hRcont : Continuous QD.hR :=
    continuous_iff_continuousAt.mpr fun y => (QD.hhR_deriv y).continuousAt
  have hexp : Continuous (fun p : ℝ × ℝ =>
      Real.exp (-QD.a D.b * (D.b - p.1) / ε)) := by fun_prop
  exact hu0.add (((hRcont.comp continuous_snd).mul hexp).continuousOn)

private theorem quasi_periodic {D : Domain1D}
    (QD : QuasilinearOutflowData D) (ε : ℝ) {x : ℝ} (hx : x ∈ D.closed) :
    Periodic (quasiComposite QD ε x) (stripOfDomain D).periodY := by
  intro y
  change quasiComposite QD ε x (y + 2 * Real.pi) = quasiComposite QD ε x y
  dsimp only [quasiComposite]
  have hu := QD.u0Jet.periodicY x hx y
  have hu' : QD.u0 x (y + 2 * Real.pi) = QD.u0 x y := by
    simpa only [stripOfDomain] using hu
  rw [hu', QD.hhR_periodic y]

def quasiJet {D : Domain1D} (QD : QuasilinearOutflowData D)
    (ε : ℝ) (hε : 0 < ε) :
    StripEllipticJet2D (stripOfDomain D) (quasiComposite QD ε) where
  ux x y := QD.u0Jet.ux x y + QD.hR y *
    ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε))
  uxx x y := QD.u0Jet.uxx x y + QD.hR y *
    ((QD.a D.b / ε) ^ 2 * Real.exp (-QD.a D.b * (D.b - x) / ε))
  uy x y := QD.u0Jet.uy x y + QD.hR_y y *
    Real.exp (-QD.a D.b * (D.b - x) / ε)
  uyy x y := QD.u0Jet.uyy x y + QD.hR_yy y *
    Real.exp (-QD.a D.b * (D.b - x) / ε)
  dx x y hx := (quasi_normal QD hε hx.1 y).1
  dxx x y hx := (quasi_normal QD hε hx.1 y).2
  dy x y hx := (quasi_tangent QD hε hx.1 y).1
  dyy x y hx := (quasi_tangent QD hε hx.1 y).2
  left y := by
    have h0 : HasDerivWithinAt (fun z => QD.u0 z y) (QD.u0Jet.ux D.a y)
        D.closed D.a := by simpa only [stripOfDomain] using QD.u0Jet.left y
    have he : HasDerivWithinAt (fun z => Real.exp (-QD.a D.b * (D.b - z) / ε))
        (Real.exp (-QD.a D.b * (D.b - D.a) / ε) * (QD.a D.b / ε))
        D.closed D.a := (quasi_exp_deriv (x := D.a)).hasDerivWithinAt
    have hL : HasDerivWithinAt (fun z => QD.hR y *
        Real.exp (-QD.a D.b * (D.b - z) / ε))
        (QD.hR y * (Real.exp (-QD.a D.b * (D.b - D.a) / ε) *
          (QD.a D.b / ε))) D.closed D.a := he.const_mul _
    have hsum := h0.add hL
    have hfun : (fun z => quasiComposite QD ε z y) =
        (fun z => QD.u0 z y + QD.hR y *
          Real.exp (-QD.a D.b * (D.b - z) / ε)) := rfl
    rw [hfun]
    change HasDerivWithinAt (fun z => QD.u0 z y + QD.hR y *
        Real.exp (-QD.a D.b * (D.b - z) / ε))
      (QD.u0Jet.ux D.a y + QD.hR y *
        ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - D.a) / ε)))
      D.closed D.a
    have hval : QD.u0Jet.ux D.a y + QD.hR y *
        (Real.exp (-QD.a D.b * (D.b - D.a) / ε) * (QD.a D.b / ε)) =
        QD.u0Jet.ux D.a y + QD.hR y *
          ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - D.a) / ε)) := by ring
    exact hsum.congr_deriv hval
  right y := by
    have h0 : HasDerivWithinAt (fun z => QD.u0 z y) (QD.u0Jet.ux D.b y)
        D.closed D.b := by simpa only [stripOfDomain] using QD.u0Jet.right y
    have he : HasDerivWithinAt (fun z => Real.exp (-QD.a D.b * (D.b - z) / ε))
        (Real.exp (-QD.a D.b * (D.b - D.b) / ε) * (QD.a D.b / ε))
        D.closed D.b := (quasi_exp_deriv (x := D.b)).hasDerivWithinAt
    have hL : HasDerivWithinAt (fun z => QD.hR y *
        Real.exp (-QD.a D.b * (D.b - z) / ε))
        (QD.hR y * (Real.exp (-QD.a D.b * (D.b - D.b) / ε) *
          (QD.a D.b / ε))) D.closed D.b := he.const_mul _
    have hsum := h0.add hL
    have hfun : (fun z => quasiComposite QD ε z y) =
        (fun z => QD.u0 z y + QD.hR y *
          Real.exp (-QD.a D.b * (D.b - z) / ε)) := rfl
    rw [hfun]
    change HasDerivWithinAt (fun z => QD.u0 z y + QD.hR y *
        Real.exp (-QD.a D.b * (D.b - z) / ε))
      (QD.u0Jet.ux D.b y + QD.hR y *
        ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - D.b) / ε)))
      D.closed D.b
    have hval : QD.u0Jet.ux D.b y + QD.hR y *
        (Real.exp (-QD.a D.b * (D.b - D.b) / ε) * (QD.a D.b / ε)) =
        QD.u0Jet.ux D.b y + QD.hR y *
          ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - D.b) / ε)) := by ring
    exact hsum.congr_deriv hval
  continuousOn := quasi_continuous QD hε
  periodicY x hx := quasi_periodic QD ε hx

def quasiBarrierJet {D : Domain1D} (QD : QuasilinearOutflowData D)
    (ε : ℝ) (hε : 0 < ε) :
    StripEllipticJet2D (stripOfDomain D) (fun x _ => quasiBarrier QD ε x) :=
  stripJetOfX (f := fun x => quasiBarrier QD ε x)
    (f' := fun x => quasiM1 QD * quasiGamma QD *
      Real.exp (-quasiGamma QD * (D.b - x) / ε))
    (f'' := fun x => quasiM1 QD * quasiGamma QD ^ 2 / ε *
      Real.exp (-quasiGamma QD * (D.b - x) / ε))
    (fun x => (quasi_barrier_normal QD hε x).1)
    (fun x => (quasi_barrier_normal QD hε x).2)

private lemma quasiJ1_nonneg {D : Domain1D} (QD : QuasilinearOutflowData D) :
    0 ≤ quasiJ1 QD := by
  have hab : QD.a0 ≤ QD.a D.b := QD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hγpos : 0 < quasiGamma QD := by
    unfold quasiGamma; linarith [QD.ha0_pos]
  unfold quasiJ1
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg QD.hM_jump QD.hL_a)
      (by linarith [QD.ha0_pos, hab])
  · exact (mul_pos hγpos (Real.exp_pos 1)).le

private lemma quasiJ2_nonneg {D : Domain1D} (QD : QuasilinearOutflowData D) :
    0 ≤ quasiJ2 QD := by
  unfold quasiJ2; exact mul_nonneg QD.hL_Bu QD.hM_jump

private lemma quasiCE_nonneg {D : Domain1D} (QD : QuasilinearOutflowData D) :
    0 ≤ quasiCE QD := by
  have hab : QD.a0 ≤ QD.a D.b := QD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  unfold quasiCE
  have h1 := quasiJ1_nonneg QD
  have h2 := quasiJ2_nonneg QD
  have hCv : 0 ≤ 1 + QD.M_u0 + QD.M_jump := by linarith [QD.hM_u0, QD.hM_jump]
  have hLT : 0 ≤ QD.L_tildeA := QD.hL_tildeA
  have ha : 0 ≤ QD.a D.b := by linarith [QD.ha0_pos, hab]
  have h3 : 0 ≤ QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) *
      QD.M_jump * QD.a D.b :=
    mul_nonneg (mul_nonneg (mul_nonneg QD.hL_tildeA hCv) QD.hM_jump)
      (by linarith [QD.ha0_pos, hab])
  linarith

private lemma quasiM1_pos {D : Domain1D} (QD : QuasilinearOutflowData D) :
    0 < quasiM1 QD := by
  unfold quasiM1
  have h1 : 0 ≤ 4 * quasiCE QD / QD.a0 ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (quasiCE_nonneg QD)) (sq_nonneg _)
  linarith

private lemma quasiM0_pos {D : Domain1D} (QD : QuasilinearOutflowData D) :
    0 < quasiM0 QD := by
  have hLpos : 0 < D.b - D.a := sub_pos.mpr D.hab
  unfold quasiM0
  have hbase : 0 ≤ QD.M_uxx + QD.M_uyy + QD.M_jump2 +
      QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux := by
    have hCv : 0 ≤ 1 + QD.M_u0 + QD.M_jump := by linarith [QD.hM_u0, QD.hM_jump]
    have hprod : 0 ≤ QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux :=
      mul_nonneg (mul_nonneg QD.hL_tildeA hCv) QD.hM_ux
    linarith [QD.hM_uxx, QD.hM_uyy, QD.hM_jump2]
  have h1 : 0 ≤ 4 * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
      QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) / QD.c0 :=
    div_nonneg (mul_nonneg (by norm_num) hbase) QD.hc0.le
  have h2 : 0 ≤ QD.M_jump / (QD.a0 * (D.b - D.a)) :=
    div_nonneg QD.hM_jump (mul_pos QD.ha0_pos hLpos).le
  have h3 := (quasiM1_pos QD).le
  linarith

private lemma quasiBarrier_nonneg {D : Domain1D} (QD : QuasilinearOutflowData D)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ quasiBarrier QD ε x := by
  unfold quasiBarrier
  have h0 := (quasiM0_pos QD).le
  have h1 := (quasiM1_pos QD).le
  have hE := (Real.exp_pos (-quasiGamma QD * (D.b - x) / ε)).le
  positivity

private lemma quasiBarrier_le {D : Domain1D} (QD : QuasilinearOutflowData D)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ D.closed) :
    quasiBarrier QD ε x ≤ ε * (quasiM0 QD + quasiM1 QD) := by
  have hγpos : 0 < quasiGamma QD := by
    unfold quasiGamma; linarith [QD.ha0_pos]
  have hdx : 0 ≤ D.b - x := sub_nonneg.mpr hx.2
  have hexp_le : Real.exp (-quasiGamma QD * (D.b - x) / ε) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ quasiGamma QD * (D.b - x) / ε :=
      div_nonneg (mul_nonneg hγpos.le hdx) hε.le
    have harg : -quasiGamma QD * (D.b - x) / ε =
        -(quasiGamma QD * (D.b - x) / ε) := by ring
    rw [harg]; linarith
  unfold quasiBarrier
  have h1 := quasiM1_pos QD
  have hmul := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hε.le h1.le)
  nlinarith

private lemma quasi_RV_abs_le {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ D.closed) (y : ℝ) :
    |quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F (quasiComposite QD ε) (quasiJet QD ε hε) x y| ≤
    ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
      quasiCE QD * Real.exp (-quasiGamma QD * (D.b - x) / ε) := by
  let t : ℝ := D.b - x
  have ht : 0 ≤ t := by dsimp [t]; exact sub_nonneg.mpr hx.2
  let Eb : ℝ := Real.exp (-QD.a D.b * t / ε)
  let E : ℝ := Real.exp (-quasiGamma QD * t / ε)
  have hb : QD.a0 ≤ QD.a D.b := QD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hγpos : 0 < quasiGamma QD := by
    unfold quasiGamma; linarith [QD.ha0_pos]
  have hab_ge : 0 < QD.a D.b := lt_of_lt_of_le QD.ha0_pos hb
  have hEb_pos : 0 < Eb := Real.exp_pos _
  have hEb_one : Eb ≤ 1 := by
    dsimp [Eb]
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ QD.a D.b * t / ε :=
      div_nonneg (mul_nonneg hab_ge.le ht) hε.le
    have harg : -QD.a D.b * t / ε = -(QD.a D.b * t / ε) := by ring
    rw [harg]; linarith
  have hEpos : 0 < E := Real.exp_pos _
  have hEb_le_E : Eb ≤ E := by
    dsimp [Eb, E]
    apply Real.exp_le_exp.mpr
    have hγ_le : quasiGamma QD ≤ QD.a D.b := by
      unfold quasiGamma
      linarith [QD.ha0_pos, hb]
    have hdiv : quasiGamma QD * t / ε ≤ QD.a D.b * t / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_le ht) hε.le
    have harg1 : -QD.a D.b * t / ε = -(QD.a D.b * t / ε) := by ring
    have harg2 : -quasiGamma QD * t / ε = -(quasiGamma QD * t / ε) := by ring
    rw [harg1, harg2]
    linarith
  have hJux : (quasiJet QD ε hε).ux x y =
      QD.u0Jet.ux x y + QD.hR y *
        ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε)) := rfl
  have hJuxx : (quasiJet QD ε hε).uxx x y =
      QD.u0Jet.uxx x y + QD.hR y *
        ((QD.a D.b / ε) ^ 2 * Real.exp (-QD.a D.b * (D.b - x) / ε)) := rfl
  have hJuyy : (quasiJet QD ε hε).uyy x y =
      QD.u0Jet.uyy x y + QD.hR_yy y *
        Real.exp (-QD.a D.b * (D.b - x) / ε) := rfl
  have hF : QD.F x y =
      QD.a x * QD.u0Jet.ux x y + QD.B x y (QD.u0 x y) :=
    (QD.houter x hx y).symm
  have hres_eq :
      semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => QD.a x) (fun _ _ => 0) QD.B QD.F
        (quasiComposite QD ε) (quasiJet QD ε hε) x y =
      -ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y) -
        ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε) +
        QD.hR y * Real.exp (-QD.a D.b * t / ε) *
          (QD.a D.b / ε) * (QD.a x - QD.a D.b) +
        (QD.B x y (quasiComposite QD ε x y) -
          QD.B x y (QD.u0 x y)) := by
    unfold semilinearResidual
    rw [hJux, hJuxx, hJuyy]
    dsimp only [quasiComposite]
    rw [hF]
    have htval : t = D.b - x := rfl
    rw [← htval]
    field_simp [hε.ne']
    ring_nf
  have hsem_abs :
      |semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => QD.a x) (fun _ _ => 0) QD.B QD.F
        (quasiComposite QD ε) (quasiJet QD ε hε) x y| ≤
      ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2) +
        (quasiJ1 QD + quasiJ2 QD) * E := by
    rw [hres_eq]
    have ht1 : |-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y)| ≤
        ε * (QD.M_uxx + QD.M_uyy) := by
      rw [abs_mul, abs_neg, abs_of_pos hε]
      have hsum := (abs_add_le _ _).trans
        (add_le_add (QD.huxx_bound x hx y) (QD.huyy_bound x hx y))
      exact mul_le_mul_of_nonneg_left hsum hε.le
    have ht2 : |-ε * QD.hR_yy y * Eb| ≤ ε * QD.M_jump2 := by
      dsimp only [Eb]
      rw [show -ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε) =
          -(ε * (QD.hR_yy y * Real.exp (-QD.a D.b * t / ε))) by ring]
      rw [abs_neg, abs_mul, abs_of_pos hε]
      have hprod : |QD.hR_yy y * Real.exp (-QD.a D.b * t / ε)| ≤ QD.M_jump2 := by
        rw [abs_mul, abs_of_pos hEb_pos]
        exact (mul_le_mul_of_nonneg_right (QD.hhR_yy_bound y) hEb_pos.le).trans
          (by simpa using mul_le_of_le_one_right QD.hM_jump2 hEb_one)
      exact mul_le_mul_of_nonneg_left hprod hε.le
    have hdrift_term : |QD.hR y * Eb * (QD.a D.b / ε) *
          (QD.a x - QD.a D.b)| ≤ quasiJ1 QD * E := by
      have hlip := QD.haLip x hx
      have hb_nonneg : 0 ≤ QD.a D.b := hab_ge.le
      have h1 : |QD.hR y| ≤ QD.M_jump := QD.hhR_bound y
      have hEb_abs : |Eb| = Eb := abs_of_pos hEb_pos
      have hxle : |QD.a x - QD.a D.b| ≤ QD.L_a * t := by
        dsimp [t]; exact hlip
      have hLHS : |QD.hR y * Eb * (QD.a D.b / ε) *
          (QD.a x - QD.a D.b)| =
          |QD.hR y| * Eb * (QD.a D.b / ε) * |QD.a x - QD.a D.b| := by
        rw [abs_mul, abs_mul, abs_mul, hEb_abs, abs_of_pos (div_pos hab_ge hε)]
      rw [hLHS]
      have hprod1 := mul_le_mul h1 hxle (abs_nonneg _) QD.hM_jump
      have hfac_nonneg : 0 ≤ Eb * (QD.a D.b / ε) :=
        mul_nonneg hEb_pos.le (div_nonneg hab_ge.le hε.le)
      have hprod2 : (|QD.hR y| * |QD.a x - QD.a D.b|) *
            (Eb * (QD.a D.b / ε)) ≤
          (QD.M_jump * (QD.L_a * t)) * (Eb * (QD.a D.b / ε)) :=
        mul_le_mul_of_nonneg_right hprod1 hfac_nonneg
      have hreorder1 : |QD.hR y| * Eb * (QD.a D.b / ε) *
            |QD.a x - QD.a D.b| =
          (|QD.hR y| * |QD.a x - QD.a D.b|) *
            (Eb * (QD.a D.b / ε)) := by ring
      rw [hreorder1]
      have hprod4 : (QD.M_jump * (QD.L_a * t)) * (Eb * (QD.a D.b / ε)) =
          QD.M_jump * QD.L_a * QD.a D.b * ((t / ε) * Eb) := by
        field_simp [hε.ne']
      have hδ : quasiGamma QD ≤ QD.a D.b - quasiGamma QD := by
        unfold quasiGamma
        linarith [QD.ha0_pos, hb]
      have hmis := strong_mismatch_le (a_b := QD.a D.b)
        (γ := quasiGamma QD) (t := t) (ε := ε) hε ht hγpos hδ
      have hmis' : (t / ε) * Eb ≤ (1 / (quasiGamma QD * Real.exp 1)) * E := by
        have hargb : -QD.a D.b * t / ε = -QD.a D.b * (t / ε) := by ring
        have hargg : -quasiGamma QD * t / ε = -quasiGamma QD * (t / ε) := by ring
        simpa only [Eb, E, hargb, hargg] using hmis
      have hJ1eq : QD.M_jump * QD.L_a * QD.a D.b *
          (1 / (quasiGamma QD * Real.exp 1)) = quasiJ1 QD := by
        unfold quasiJ1; ring
      calc
        (|QD.hR y| * |QD.a x - QD.a D.b|) *
            (Eb * (QD.a D.b / ε))
            ≤ (QD.M_jump * (QD.L_a * t)) * (Eb * (QD.a D.b / ε)) := hprod2
        _ = QD.M_jump * QD.L_a * QD.a D.b * ((t / ε) * Eb) := hprod4
        _ ≤ QD.M_jump * QD.L_a * QD.a D.b *
            ((1 / (quasiGamma QD * Real.exp 1)) * E) :=
          mul_le_mul_of_nonneg_left hmis'
            (mul_nonneg (mul_nonneg QD.hM_jump QD.hL_a) hb_nonneg)
        _ = quasiJ1 QD * E := by rw [← hJ1eq]; ring
    have hreaction : |QD.B x y (quasiComposite QD ε x y) -
          QD.B x y (QD.u0 x y)| ≤ quasiJ2 QD * E := by
      have hub : |QD.u0 x y| ≤ QD.M_u0 := QD.hu0_bound x hx y
      have hVbound : |quasiComposite QD ε x y| ≤ QD.M_u0 + QD.M_jump := by
        dsimp only [quasiComposite]
        have hRterm : |QD.hR y * Real.exp (-QD.a D.b * (D.b - x) / ε)| ≤
            QD.M_jump := by
          rw [abs_mul]
          have hexpabs : |Real.exp (-QD.a D.b * (D.b - x) / ε)| = Eb := by
            dsimp [Eb, t]
            rw [abs_of_pos (Real.exp_pos _)]
          rw [hexpabs]
          exact (mul_le_mul_of_nonneg_right (QD.hhR_bound y) hEb_pos.le).trans
            (by simpa using mul_le_of_le_one_right QD.hM_jump hEb_one)
        exact (abs_add_le _ _).trans (add_le_add hub hRterm)
      have hV_RB : |quasiComposite QD ε x y| ≤ QD.R_B := by
        linarith [QD.hRB_sum]
      have hdiff_abs : |quasiComposite QD ε x y - QD.u0 x y| ≤
          QD.M_jump * Eb := by
        dsimp only [quasiComposite]
        have hsub : QD.u0 x y + QD.hR y *
            Real.exp (-QD.a D.b * (D.b - x) / ε) - QD.u0 x y =
            QD.hR y * Eb := by dsimp [Eb, t]; ring
        rw [hsub, abs_mul, abs_of_pos hEb_pos]
        exact mul_le_mul_of_nonneg_right (QD.hhR_bound y) hEb_pos.le
      have hlip := QD.hB_lip x hx y
        (quasiComposite QD ε x y) (QD.u0 x y) hV_RB (hub.trans QD.hRB_u0)
      have hVle : |quasiComposite QD ε x y - QD.u0 x y| ≤ QD.M_jump * E := by
        calc
          _ ≤ QD.M_jump * Eb := hdiff_abs
          _ ≤ QD.M_jump * E := mul_le_mul_of_nonneg_left hEb_le_E QD.hM_jump
      calc
        _ ≤ QD.L_Bu * |quasiComposite QD ε x y - QD.u0 x y| := hlip
        _ ≤ QD.L_Bu * (QD.M_jump * E) :=
          mul_le_mul_of_nonneg_left hVle QD.hL_Bu
        _ = quasiJ2 QD * E := by unfold quasiJ2; ring
    have htri : |(-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y) -
          ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε) +
          QD.hR y * Real.exp (-QD.a D.b * t / ε) *
            (QD.a D.b / ε) * (QD.a x - QD.a D.b) +
          (QD.B x y (quasiComposite QD ε x y) -
            QD.B x y (QD.u0 x y)))| ≤
        ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2) +
          (quasiJ1 QD + quasiJ2 QD) * E := by
      have hrewrite : (-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y) -
          ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε) +
          QD.hR y * Real.exp (-QD.a D.b * t / ε) *
            (QD.a D.b / ε) * (QD.a x - QD.a D.b) +
          (QD.B x y (quasiComposite QD ε x y) -
            QD.B x y (QD.u0 x y))) =
          (((-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y)) +
            (-ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε))) +
            QD.hR y * Real.exp (-QD.a D.b * t / ε) *
              (QD.a D.b / ε) * (QD.a x - QD.a D.b)) +
            (QD.B x y (quasiComposite QD ε x y) -
              QD.B x y (QD.u0 x y)) := by ring
      rw [hrewrite]
      have hstep2 := abs_add_le
        ((-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y)) +
          (-ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε)))
        (QD.hR y * Real.exp (-QD.a D.b * t / ε) *
            (QD.a D.b / ε) * (QD.a x - QD.a D.b))
      have hstep3 := abs_add_le
        (((-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y)) +
          (-ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε))) +
          QD.hR y * Real.exp (-QD.a D.b * t / ε) *
            (QD.a D.b / ε) * (QD.a x - QD.a D.b))
        (QD.B x y (quasiComposite QD ε x y) -
          QD.B x y (QD.u0 x y))
      have hstep0 := abs_add_le
        (-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y))
        (-ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε))
      have hrow' : |(-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y)) +
          (-ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε))| ≤
          ε * (QD.M_uxx + QD.M_uyy) + ε * QD.M_jump2 :=
        hstep0.trans (add_le_add ht1 ht2)
      have htotal1 : |((-ε * (QD.u0Jet.uxx x y + QD.u0Jet.uyy x y)) +
          (-ε * QD.hR_yy y * Real.exp (-QD.a D.b * t / ε))) +
          QD.hR y * Real.exp (-QD.a D.b * t / ε) *
            (QD.a D.b / ε) * (QD.a x - QD.a D.b)| ≤
          ε * (QD.M_uxx + QD.M_uyy) + ε * QD.M_jump2 +
            quasiJ1 QD * E := by
        have hdrift_term' : |QD.hR y * Real.exp (-QD.a D.b * t / ε) *
              (QD.a D.b / ε) * (QD.a x - QD.a D.b)| ≤ quasiJ1 QD * E := hdrift_term
        linarith [hstep2, hrow', hdrift_term']
      refine hstep3.trans ?_
      have hadd := add_le_add htotal1 hreaction
      have heq : (ε * (QD.M_uxx + QD.M_uyy) + ε * QD.M_jump2 +
            quasiJ1 QD * E) + quasiJ2 QD * E =
          ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2) +
            (quasiJ1 QD + quasiJ2 QD) * E := by ring
      exact hadd.trans (le_of_eq heq)
    exact htri
  -- add the weak quasilinear term
  have hquasi_eq :
      quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
        (fun _ _ _ => 0) QD.B QD.F (quasiComposite QD ε) (quasiJet QD ε hε) x y =
      semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => QD.a x) (fun _ _ => 0) QD.B QD.F
        (quasiComposite QD ε) (quasiJet QD ε hε) x y +
      ε * QD.tildeA x y (quasiComposite QD ε x y) *
        (quasiJet QD ε hε).ux x y := by
    dsimp only [quasiResidual, semilinearResidual]
    ring
  rw [hquasi_eq]
  have hVbound : |quasiComposite QD ε x y| ≤ QD.M_u0 + QD.M_jump := by
    dsimp only [quasiComposite]
    have hub : |QD.u0 x y| ≤ QD.M_u0 := QD.hu0_bound x hx y
    have hRterm : |QD.hR y * Real.exp (-QD.a D.b * (D.b - x) / ε)| ≤ QD.M_jump := by
      rw [abs_mul]
      have hexpabs : |Real.exp (-QD.a D.b * (D.b - x) / ε)| = Eb := by
        dsimp [Eb, t]; rw [abs_of_pos (Real.exp_pos _)]
      rw [hexpabs]
      exact (mul_le_mul_of_nonneg_right (QD.hhR_bound y) hEb_pos.le).trans
        (by simpa using mul_le_of_le_one_right QD.hM_jump hEb_one)
    exact (abs_add_le _ _).trans (add_le_add hub hRterm)
  have hAtildeV : |QD.tildeA x y (quasiComposite QD ε x y)| ≤
      QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) := by
    have hg := QD.hAtilde_growth x hx y (quasiComposite QD ε x y)
    have h1 : 1 + |quasiComposite QD ε x y| ≤ 1 + QD.M_u0 + QD.M_jump := by
      linarith [hVbound]
    calc
      |QD.tildeA x y (quasiComposite QD ε x y)|
          ≤ QD.L_tildeA * (1 + |quasiComposite QD ε x y|) := hg
      _ ≤ QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) :=
        mul_le_mul_of_nonneg_left h1 QD.hL_tildeA
  have hVx_bound : |(quasiJet QD ε hε).ux x y| ≤
      QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb := by
    rw [hJux]
    have hRpart : |QD.hR y * ((QD.a D.b / ε) *
        Real.exp (-QD.a D.b * (D.b - x) / ε))| ≤
        QD.M_jump * (QD.a D.b / ε) * Eb := by
      rw [abs_mul, abs_mul]
      have hexpabs : |Real.exp (-QD.a D.b * (D.b - x) / ε)| = Eb := by
        dsimp [Eb, t]; rw [abs_of_pos (Real.exp_pos _)]
      rw [hexpabs, abs_of_pos (div_pos hab_ge hε)]
      have h1 := mul_le_mul_of_nonneg_right (QD.hhR_bound y)
        (div_nonneg hab_ge.le hε.le)
      have hstep := mul_le_mul_of_nonneg_right h1 hEb_pos.le
      simpa only [mul_assoc] using hstep
    have hub := QD.hux_bound x hx y
    calc
      |QD.u0Jet.ux x y + QD.hR y *
          ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε))|
          ≤ |QD.u0Jet.ux x y| + |QD.hR y *
              ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε))| :=
        abs_add_le _ _
      _ ≤ QD.M_ux + QD.M_jump * (QD.a D.b / ε) * Eb := add_le_add hub hRpart
      _ = QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb := by ring
  have hextra : |ε * QD.tildeA x y (quasiComposite QD ε x y) *
        (quasiJet QD ε hε).ux x y| ≤
      ε * (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_jump *
          QD.a D.b * E := by
    have hCv : 0 ≤ 1 + QD.M_u0 + QD.M_jump := by linarith [QD.hM_u0, QD.hM_jump]
    have hcoef1 : 0 ≤ ε * QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) :=
      mul_nonneg (mul_nonneg hε.le QD.hL_tildeA) hCv
    have hcoef2 : 0 ≤ QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) *
        QD.M_jump * QD.a D.b :=
      mul_nonneg (mul_nonneg (mul_nonneg QD.hL_tildeA hCv) QD.hM_jump) hab_ge.le
    calc
      |ε * QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y|
          = ε * |QD.tildeA x y (quasiComposite QD ε x y)| *
              |(quasiJet QD ε hε).ux x y| := by
        rw [abs_mul, abs_mul, abs_of_pos hε]
      _ ≤ ε * (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump)) *
            (QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb) := by
        have h1 := mul_le_mul_of_nonneg_left hAtildeV hε.le
        have h2 := mul_le_mul h1 hVx_bound (abs_nonneg _)
          (mul_nonneg hε.le (mul_nonneg QD.hL_tildeA hCv))
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h2
      _ = ε * (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
            (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_jump *
              QD.a D.b) * Eb := by
        field_simp [hε.ne']
      _ ≤ ε * (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
            (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_jump *
              QD.a D.b) * E := by
        have := mul_le_mul_of_nonneg_left hEb_le_E hcoef2
        linarith
  have htri := abs_add_le
    (semilinearResidual (ν₁ := ε) (ν₂ := ε)
      (fun x _ => QD.a x) (fun _ _ => 0) QD.B QD.F
      (quasiComposite QD ε) (quasiJet QD ε hε) x y)
    (ε * QD.tildeA x y (quasiComposite QD ε x y) *
      (quasiJet QD ε hε).ux x y)
  have hCEeq : quasiCE QD = quasiJ1 QD + quasiJ2 QD +
      QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_jump * QD.a D.b := rfl
  calc
    |semilinearResidual (ν₁ := ε) (ν₂ := ε)
        (fun x _ => QD.a x) (fun _ _ => 0) QD.B QD.F
        (quasiComposite QD ε) (quasiJet QD ε hε) x y +
      ε * QD.tildeA x y (quasiComposite QD ε x y) *
        (quasiJet QD ε hε).ux x y|
        ≤ |semilinearResidual (ν₁ := ε) (ν₂ := ε)
            (fun x _ => QD.a x) (fun _ _ => 0) QD.B QD.F
            (quasiComposite QD ε) (quasiJet QD ε hε) x y| +
          |ε * QD.tildeA x y (quasiComposite QD ε x y) *
            (quasiJet QD ε hε).ux x y| := htri
    _ ≤ (ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2) +
          (quasiJ1 QD + quasiJ2 QD) * E) +
        (ε * (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
          QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_jump *
            QD.a D.b * E) := add_le_add hsem_abs hextra
    _ = ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
          QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E := by
      rw [hCEeq]; ring

private lemma quasiM1_eq_const {D : Domain1D} (QD : QuasilinearOutflowData D) :
    quasiM1 QD = quasiM1Const QD.a0 QD.L_a (QD.a D.b) QD.L_Bu
      QD.M_jump QD.M_u0 QD.L_tildeA := by
  unfold quasiM1 quasiCE quasiJ1 quasiJ2 quasiGamma quasiM1Const
  ring

private lemma quasiM0_scaled {D : Domain1D} (QD : QuasilinearOutflowData D) :
    4 * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) ≤
      QD.c0 * quasiM0 QD := by
  have hLpos : 0 < D.b - D.a := sub_pos.mpr D.hab
  have hrest : 0 ≤ QD.M_jump / (QD.a0 * (D.b - D.a)) + 1 + quasiM1 QD := by
    have h1 : 0 ≤ QD.M_jump / (QD.a0 * (D.b - D.a)) :=
      div_nonneg QD.hM_jump (mul_pos QD.ha0_pos hLpos).le
    have h2 := (quasiM1_pos QD).le
    linarith
  have hle : 4 * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) / QD.c0 ≤
      quasiM0 QD := by
    unfold quasiM0
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle QD.hc0.le
  have hcancel : QD.c0 * (4 * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) / QD.c0) =
      4 * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) := by
    field_simp [QD.hc0.ne']
  rwa [hcancel] at hmul

private lemma quasiM1_absorbs {D : Domain1D} (QD : QuasilinearOutflowData D) :
    quasiCE QD ≤ quasiM1 QD * (QD.a0 ^ 2 / 4) := by
  have ha0ne : QD.a0 ≠ 0 := QD.ha0_pos.ne'
  unfold quasiM1
  have hcalc : (4 * quasiCE QD / QD.a0 ^ 2 + 1) * (QD.a0 ^ 2 / 4) =
      quasiCE QD + QD.a0 ^ 2 / 4 := by
    field_simp [ha0ne]
  rw [hcalc]
  have : 0 ≤ QD.a0 ^ 2 / 4 := by positivity
  linarith

private lemma quasi_gamma_absorption {D : Domain1D} (QD : QuasilinearOutflowData D)
    {x : ℝ} (hx : x ∈ D.closed) :
    QD.a0 ^ 2 / 4 ≤ quasiGamma QD * (QD.a x - quasiGamma QD) := by
  have ha : QD.a0 ≤ QD.a x := QD.ha0 x hx
  have hγ : quasiGamma QD = QD.a0 / 2 := rfl
  have hpos : 0 < QD.a0 := QD.ha0_pos
  rw [hγ]
  nlinarith

private theorem quasi_margin_bounds {D : Domain1D} (QD : QuasilinearOutflowData D) :
    2 * QD.L_tildeA * (QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD) ≤ QD.c0 / 4 ∧
    QD.L_tildeA * ((1 + QD.M_u0 + QD.M_jump) * quasiGamma QD) ≤ QD.c0 / 8 := by
  have hab : QD.a0 ≤ QD.a D.b := QD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hab_ge : 0 ≤ QD.a D.b := by linarith [QD.ha0_pos, hab]
  have hγ : quasiGamma QD = QD.a0 / 2 := rfl
  have hγpos : 0 ≤ quasiGamma QD := by rw [hγ]; linarith [QD.ha0_pos]
  have hCv : 0 ≤ 1 + QD.M_u0 + QD.M_jump := by linarith [QD.hM_u0, QD.hM_jump]
  have hM1 : 0 ≤ quasiM1 QD := (quasiM1_pos QD).le
  have htermMj : 0 ≤ QD.M_jump * |QD.a D.b| := mul_nonneg QD.hM_jump (abs_nonneg _)
  have htermM1 : 0 ≤ quasiM1 QD * quasiGamma QD := mul_nonneg hM1 hγpos
  have htermCv : 0 ≤ (1 + QD.M_u0 + QD.M_jump) * quasiGamma QD :=
    mul_nonneg hCv hγpos
  set S : ℝ := QD.M_ux + QD.M_jump * |QD.a D.b| +
      quasiM1 QD * quasiGamma QD +
      (1 + QD.M_u0 + QD.M_jump) * quasiGamma QD + 1 with hSdef
  have hS_nonneg : 0 ≤ S := by
    rw [hSdef]
    linarith [QD.hM_ux, htermMj, htermM1, htermCv]
  have hm : QD.c0 > QD.L_tildeA * (8 * S) := by
    have h := QD.hmargin
    unfold quasiMarginConst at h
    rw [← quasiM1_eq_const QD] at h
    simpa only [hSdef, quasiGamma] using h
  have hS_ge_sum : QD.M_ux + QD.M_jump * QD.a D.b +
      quasiM1 QD * quasiGamma QD ≤ S := by
    rw [hSdef]
    rw [abs_of_nonneg hab_ge]
    linarith [htermCv]
  have hS_ge_cv : (1 + QD.M_u0 + QD.M_jump) * quasiGamma QD ≤ S := by
    rw [hSdef]
    linarith [QD.hM_ux, htermMj, htermM1]
  constructor
  · have h1 : 8 * (QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD) ≤ 8 * S := by linarith [hS_ge_sum]
    have h2 : QD.L_tildeA * (8 * (QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD)) ≤ QD.L_tildeA * (8 * S) :=
      mul_le_mul_of_nonneg_left h1 QD.hL_tildeA
    nlinarith [QD.hc0, hm, h2]
  · have h1 : 8 * ((1 + QD.M_u0 + QD.M_jump) * quasiGamma QD) ≤ 8 * S := by
      linarith [hS_ge_cv]
    have h2 : QD.L_tildeA * (8 * ((1 + QD.M_u0 + QD.M_jump) * quasiGamma QD)) ≤
        QD.L_tildeA * (8 * S) :=
      mul_le_mul_of_nonneg_left h1 QD.hL_tildeA
    nlinarith [QD.hc0, hm, h2]

private lemma quasi_extra_bound {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ D.closed) (y : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    |ε * (QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y +
            s * (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y)| ≤
      (3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD *
          Real.exp (-quasiGamma QD * (D.b - x) / ε))) := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let t := D.b - x
  have ht : 0 ≤ t := by dsimp [t]; exact sub_nonneg.mpr hx.2
  let Eb := Real.exp (-QD.a D.b * t / ε)
  let E := Real.exp (-quasiGamma QD * t / ε)
  have hb : QD.a0 ≤ QD.a D.b := QD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hab_ge : 0 < QD.a D.b := lt_of_lt_of_le QD.ha0_pos hb
  have hγ : quasiGamma QD = QD.a0 / 2 := rfl
  have hγpos : 0 < quasiGamma QD := by rw [hγ]; linarith [QD.ha0_pos]
  have hEb_pos : 0 < Eb := Real.exp_pos _
  have hEpos : 0 < E := Real.exp_pos _
  have hEb_one : Eb ≤ 1 := by
    dsimp [Eb]; rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ QD.a D.b * t / ε :=
      div_nonneg (mul_nonneg hab_ge.le ht) hε.le
    have harg : -QD.a D.b * t / ε = -(QD.a D.b * t / ε) := by ring
    rw [harg]; linarith [hnonneg]
  have hEb_le_E : Eb ≤ E := by
    dsimp [Eb, E]
    apply Real.exp_le_exp.mpr
    have hγ_le : quasiGamma QD ≤ QD.a D.b := by rw [hγ]; linarith [QD.ha0_pos, hb]
    have hdiv : quasiGamma QD * t / ε ≤ QD.a D.b * t / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_le ht) hε.le
    have harg1 : -QD.a D.b * t / ε = -(QD.a D.b * t / ε) := by ring
    have harg2 : -quasiGamma QD * t / ε = -(quasiGamma QD * t / ε) := by ring
    rw [harg1, harg2]; linarith [hdiv]
  have hE_one : E ≤ 1 := by
    dsimp [E]; rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ quasiGamma QD * t / ε :=
      div_nonneg (mul_nonneg hγpos.le ht) hε.le
    have harg : -quasiGamma QD * t / ε = -(quasiGamma QD * t / ε) := by ring
    rw [harg]; linarith [hnonneg]
  have hCv : 0 ≤ 1 + QD.M_u0 + QD.M_jump := by linarith [QD.hM_u0, QD.hM_jump]
  have hVbound : |quasiComposite QD ε x y| ≤ QD.M_u0 + QD.M_jump := by
    dsimp only [quasiComposite]
    have hub : |QD.u0 x y| ≤ QD.M_u0 := QD.hu0_bound x hx y
    have hRterm : |QD.hR y * Real.exp (-QD.a D.b * (D.b - x) / ε)| ≤ QD.M_jump := by
      rw [abs_mul]
      have hexpabs : |Real.exp (-QD.a D.b * (D.b - x) / ε)| = Eb := by
        dsimp [Eb, t]; rw [abs_of_pos (Real.exp_pos _)]
      rw [hexpabs]
      exact (mul_le_mul_of_nonneg_right (QD.hhR_bound y) hEb_pos.le).trans
        (by simpa using mul_le_of_le_one_right QD.hM_jump hEb_one)
    exact (abs_add_le _ _).trans (add_le_add hub hRterm)
  have hΦpos : 0 < quasiBarrier QD ε x := by
    unfold quasiBarrier
    have h0 := quasiM0_pos QD
    have h1 := quasiM1_pos QD
    have hterm : 0 < ε * quasiM1 QD * E := by
      have := mul_pos hε h1
      positivity
    have hbase : 0 < ε * quasiM0 QD := mul_pos hε h0
    linarith
  have hΦnonneg : 0 ≤ quasiBarrier QD ε x := hΦpos.le
  have hΦform : quasiBarrier QD ε x =
      ε * quasiM0 QD + ε * quasiM1 QD * E := rfl
  have hM0geM1 : quasiM1 QD ≤ quasiM0 QD := by
    unfold quasiM0
    have hbase : 0 ≤ 4 * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) / QD.c0 := by
      apply div_nonneg
      · apply mul_nonneg (by norm_num)
        have hprod : 0 ≤ QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux :=
          mul_nonneg (mul_nonneg QD.hL_tildeA hCv) QD.hM_ux
        linarith [QD.hM_uxx, QD.hM_uyy, QD.hM_jump2]
      · exact QD.hc0.le
    have hleak : 0 ≤ QD.M_jump / (QD.a0 * (D.b - D.a)) :=
      div_nonneg QD.hM_jump (mul_pos QD.ha0_pos (sub_pos.mpr D.hab)).le
    linarith
  have hM1E_le_M0 : quasiM1 QD * E ≤ quasiM0 QD := by
    have h := mul_le_mul_of_nonneg_left hE_one (quasiM1_pos QD).le
    have h' : quasiM1 QD * E ≤ quasiM1 QD := by simpa using h
    exact h'.trans hM0geM1
  have hΦ_le2 : quasiBarrier QD ε x ≤ 2 * (ε * quasiM0 QD) := by
    rw [hΦform]
    have hεm := mul_le_mul_of_nonneg_left hM1E_le_M0 hε.le
    linarith [hεm]
  have hVx_bound : |(quasiJet QD ε hε).ux x y| ≤
      QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb := by
    have hJux : (quasiJet QD ε hε).ux x y =
        QD.u0Jet.ux x y + QD.hR y *
          ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε)) := rfl
    rw [hJux]
    have hRpart : |QD.hR y * ((QD.a D.b / ε) *
        Real.exp (-QD.a D.b * (D.b - x) / ε))| ≤
        QD.M_jump * (QD.a D.b / ε) * Eb := by
      rw [abs_mul, abs_mul]
      have hexpabs : |Real.exp (-QD.a D.b * (D.b - x) / ε)| = Eb := by
        dsimp [Eb, t]; rw [abs_of_pos (Real.exp_pos _)]
      rw [hexpabs, abs_of_pos (div_pos hab_ge hε)]
      have h1 := mul_le_mul_of_nonneg_right (QD.hhR_bound y)
        (div_nonneg hab_ge.le hε.le)
      have hstep := mul_le_mul_of_nonneg_right h1 hEb_pos.le
      simpa only [mul_assoc] using hstep
    have hub := QD.hux_bound x hx y
    calc
      |QD.u0Jet.ux x y + QD.hR y *
          ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε))|
          ≤ |QD.u0Jet.ux x y| + |QD.hR y *
              ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε))| :=
        abs_add_le _ _
      _ ≤ QD.M_ux + QD.M_jump * (QD.a D.b / ε) * Eb := add_le_add hub hRpart
      _ = QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb := by ring
  have hPux : (quasiBarrierJet QD ε hε).ux x y =
      quasiM1 QD * quasiGamma QD * E := rfl
  have hPux_abs : |s * (quasiBarrierJet QD ε hε).ux x y| =
      quasiM1 QD * quasiGamma QD * E := by
    rw [hPux, abs_mul, hs_abs, one_mul,
      abs_of_pos (mul_pos (mul_pos (quasiM1_pos QD) hγpos) hEpos)]
  have hAtildeV : |QD.tildeA x y (quasiComposite QD ε x y)| ≤
      QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) := by
    have hg := QD.hAtilde_growth x hx y (quasiComposite QD ε x y)
    have h1 : 1 + |quasiComposite QD ε x y| ≤ 1 + QD.M_u0 + QD.M_jump := by
      linarith [hVbound]
    exact hg.trans (mul_le_mul_of_nonneg_left h1 QD.hL_tildeA)
  have hlip_w : |QD.tildeA x y
        (quasiComposite QD ε x y + s * quasiBarrier QD ε x) -
      QD.tildeA x y (quasiComposite QD ε x y)| ≤
      QD.L_tildeA * quasiBarrier QD ε x := by
    have h := QD.hAtilde_lip x hx y
      (quasiComposite QD ε x y + s * quasiBarrier QD ε x)
      (quasiComposite QD ε x y)
    have harg : quasiComposite QD ε x y + s * quasiBarrier QD ε x -
        quasiComposite QD ε x y = s * quasiBarrier QD ε x := by ring
    rw [harg, abs_mul, hs_abs, one_mul, abs_of_nonneg hΦnonneg] at h
    exact h
  have hAtildeW : |QD.tildeA x y
        (quasiComposite QD ε x y + s * quasiBarrier QD ε x)| ≤
      QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) +
        QD.L_tildeA * quasiBarrier QD ε x := by
    have h := (abs_add_le
      (QD.tildeA x y (quasiComposite QD ε x y + s * quasiBarrier QD ε x) -
        QD.tildeA x y (quasiComposite QD ε x y))
      (QD.tildeA x y (quasiComposite QD ε x y))).trans
      (add_le_add hlip_w hAtildeV)
    have hdiff : QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x) -
        QD.tildeA x y (quasiComposite QD ε x y) +
        QD.tildeA x y (quasiComposite QD ε x y) =
        QD.tildeA x y (quasiComposite QD ε x y + s * quasiBarrier QD ε x) := by ring
    rw [hdiff] at h
    simpa only [add_comm] using h
  have hextra_eq :
      ε * (QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y +
            s * (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y) =
      ε * (QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x) *
          (s * (quasiBarrierJet QD ε hε).ux x y)) +
      ε * ((QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x) -
          QD.tildeA x y (quasiComposite QD ε x y)) *
          (quasiJet QD ε hε).ux x y) := by ring
  rw [hextra_eq]
  have htri := abs_add_le
    (ε * (QD.tildeA x y
        (quasiComposite QD ε x y + s * quasiBarrier QD ε x) *
        (s * (quasiBarrierJet QD ε hε).ux x y)))
    (ε * ((QD.tildeA x y
        (quasiComposite QD ε x y + s * quasiBarrier QD ε x) -
        QD.tildeA x y (quasiComposite QD ε x y)) *
        (quasiJet QD ε hε).ux x y))
  have hm1 := (quasi_margin_bounds QD).1
  have hm2 := (quasi_margin_bounds QD).2
  have hfac2L : (0:ℝ) ≤ 2 * QD.L_tildeA := by linarith [QD.hL_tildeA]
  have hMux_le : 2 * QD.L_tildeA * QD.M_ux ≤ QD.c0 / 4 := by
    have hsum : QD.M_ux ≤ QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD := by
      have h2 : 0 ≤ QD.M_jump * QD.a D.b :=
        mul_nonneg QD.hM_jump (by linarith [QD.ha0_pos, hab_ge])
      have h3 : 0 ≤ quasiM1 QD * quasiGamma QD :=
        mul_nonneg (quasiM1_pos QD).le hγpos.le
      linarith only [QD.hM_ux, h2, h3]
    exact (mul_le_mul_of_nonneg_left hsum hfac2L).trans hm1
  have hMj_le : 2 * QD.L_tildeA * (QD.M_jump * QD.a D.b) ≤ QD.c0 / 4 := by
    have hsum : QD.M_jump * QD.a D.b ≤ QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD := by
      have h1 : 0 ≤ QD.M_ux := QD.hM_ux
      have h3 : 0 ≤ quasiM1 QD * quasiGamma QD :=
        mul_nonneg (quasiM1_pos QD).le hγpos.le
      linarith only [h1, h3]
    exact (mul_le_mul_of_nonneg_left hsum hfac2L).trans hm1
  have hM1_le : 2 * QD.L_tildeA * (quasiM1 QD * quasiGamma QD) ≤ QD.c0 / 4 := by
    have hsum : quasiM1 QD * quasiGamma QD ≤ QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD := by
      have h1 : 0 ≤ QD.M_ux := QD.hM_ux
      have h2 : 0 ≤ QD.M_jump * QD.a D.b :=
        mul_nonneg QD.hM_jump (by linarith [QD.ha0_pos, hab_ge])
      linarith only [h1, h2]
    exact (mul_le_mul_of_nonneg_left hsum hfac2L).trans hm1
  have hcoefMux : QD.L_tildeA * QD.M_ux ≤ QD.c0 / 8 := by linarith only [hMux_le]
  have hcoefMj : QD.L_tildeA * (QD.M_jump * QD.a D.b) ≤ QD.c0 / 8 := by
    linarith only [hMj_le]
  have hcoefM1 : QD.L_tildeA * (quasiM1 QD * quasiGamma QD) ≤ QD.c0 / 8 := by
    linarith only [hM1_le]
  have hc0pos := QD.hc0
  have hM0pos := quasiM0_pos QD
  have hM1pos := quasiM1_pos QD
  -- piece 1 = T1 + T2
  have hA1 : |ε * (QD.tildeA x y
        (quasiComposite QD ε x y + s * quasiBarrier QD ε x) *
        (s * (quasiBarrierJet QD ε hε).ux x y))| ≤
      (QD.c0 / 8) * (ε * quasiM1 QD * E) +
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by
    have h1 : |ε * (QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x) *
          (s * (quasiBarrierJet QD ε hε).ux x y))| =
        ε * |QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x)| *
          (quasiM1 QD * quasiGamma QD * E) := by
      rw [abs_mul, abs_mul, abs_of_pos hε, hPux_abs]
      ring
    rw [h1]
    have h2 : ε * |QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x)| *
          (quasiM1 QD * quasiGamma QD * E) ≤
        ε * (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) +
          QD.L_tildeA * quasiBarrier QD ε x) *
          (quasiM1 QD * quasiGamma QD * E) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAtildeW hε.le)
        (mul_nonneg (mul_nonneg hM1pos.le hγpos.le) hEpos.le)
    refine h2.trans ?_
    have hsplit : ε * (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) +
          QD.L_tildeA * quasiBarrier QD ε x) *
          (quasiM1 QD * quasiGamma QD * E) =
        (ε * (quasiM1 QD * E)) *
            (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * quasiGamma QD) +
          (ε * QD.L_tildeA * quasiBarrier QD ε x) *
            (quasiM1 QD * quasiGamma QD * E) := by ring
    rw [hsplit]
    have h_first : (ε * (quasiM1 QD * E)) *
          (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * quasiGamma QD) ≤
        (QD.c0 / 8) * (ε * quasiM1 QD * E) := by
      have hm2' : QD.L_tildeA * ((1 + QD.M_u0 + QD.M_jump) * quasiGamma QD) ≤
          QD.c0 / 8 := hm2
      have hfac : 0 ≤ ε * (quasiM1 QD * E) :=
        mul_nonneg hε.le (mul_nonneg hM1pos.le hEpos.le)
      calc
        (ε * (quasiM1 QD * E)) *
            (QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * quasiGamma QD)
            = (ε * (quasiM1 QD * E)) *
              (QD.L_tildeA * ((1 + QD.M_u0 + QD.M_jump) * quasiGamma QD)) := by ring
        _ ≤ (ε * (quasiM1 QD * E)) * (QD.c0 / 8) :=
          mul_le_mul_of_nonneg_left hm2' hfac
        _ = (QD.c0 / 8) * (ε * quasiM1 QD * E) := by ring
    have h_second : (ε * QD.L_tildeA * quasiBarrier QD ε x) *
          (quasiM1 QD * quasiGamma QD * E) ≤
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by
      rw [hΦform]
      have hΦle2' : ε * quasiM0 QD + ε * quasiM1 QD * E ≤ 2 * (ε * quasiM0 QD) := by
        have hεm := mul_le_mul_of_nonneg_left hM1E_le_M0 hε.le
        linarith only [hεm]
      have hrew : (ε * QD.L_tildeA *
            (ε * quasiM0 QD + ε * quasiM1 QD * E)) *
            (quasiM1 QD * quasiGamma QD * E) =
          (ε * QD.L_tildeA * (quasiM1 QD * quasiGamma QD * E)) *
            (ε * quasiM0 QD + ε * quasiM1 QD * E) := by ring
      rw [hrew]
      have hfac_nonneg : 0 ≤ ε * QD.L_tildeA *
          (quasiM1 QD * quasiGamma QD * E) :=
        mul_nonneg (mul_nonneg hε.le QD.hL_tildeA)
          (mul_nonneg (mul_nonneg hM1pos.le hγpos.le) hEpos.le)
      have hstep : (ε * QD.L_tildeA * (quasiM1 QD * quasiGamma QD * E)) *
            (ε * quasiM0 QD + ε * quasiM1 QD * E) ≤
          (ε * QD.L_tildeA * (quasiM1 QD * quasiGamma QD * E)) *
            (2 * (ε * quasiM0 QD)) :=
        mul_le_mul_of_nonneg_left hΦle2' hfac_nonneg
      refine hstep.trans ?_
      have hrew2 : (ε * QD.L_tildeA * (quasiM1 QD * quasiGamma QD * E)) *
            (2 * (ε * quasiM0 QD)) =
          2 * (ε * ε) * quasiM0 QD * E *
            (QD.L_tildeA * (quasiM1 QD * quasiGamma QD)) := by ring
      rw [hrew2]
      have hL := QD.hL_tildeA
      have hc := QD.hc0
      have hM0 := (quasiM0_pos QD).le
      have hM1 := hM1pos.le
      have hγ := hγpos.le
      have hE0 := hEpos.le
      have hε0 := hε.le
      have hLM1non : 0 ≤ QD.L_tildeA * (quasiM1 QD * quasiGamma QD) :=
        mul_nonneg hL (mul_nonneg hM1 hγ)
      have hEprod : E * (QD.L_tildeA * (quasiM1 QD * quasiGamma QD)) ≤
          1 * (QD.c0 / 8) :=
        mul_le_mul hE_one hcoefM1 hLM1non (by norm_num)
      have hA_nonneg : 0 ≤ 2 * (ε * ε) * quasiM0 QD :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hε0 hε0)) hM0
      have htarget : 2 * (ε * ε) * quasiM0 QD * E *
            (QD.L_tildeA * (quasiM1 QD * quasiGamma QD)) ≤
          2 * (ε * ε) * quasiM0 QD * 1 * (QD.c0 / 8) := by
        have hrewl : 2 * (ε * ε) * quasiM0 QD * E *
            (QD.L_tildeA * (quasiM1 QD * quasiGamma QD)) =
            (2 * (ε * ε) * quasiM0 QD) *
              (E * (QD.L_tildeA * (quasiM1 QD * quasiGamma QD))) := by ring
        have hrewr : 2 * (ε * ε) * quasiM0 QD * 1 * (QD.c0 / 8) =
            (2 * (ε * ε) * quasiM0 QD) * (1 * (QD.c0 / 8)) := by ring
        rw [hrewl, hrewr]
        exact mul_le_mul_of_nonneg_left hEprod hA_nonneg
      refine htarget.trans ?_
      have hε2 : ε * ε ≤ ε := by nlinarith only [hε0, hε1]
      have hmain : 2 * (ε * ε) * quasiM0 QD * 1 * (QD.c0 / 8) ≤
          (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by
        have hcw : 0 ≤ QD.c0 := hc.le
        have hstep1 : (ε * ε) * quasiM0 QD ≤ ε * quasiM0 QD :=
          mul_le_mul_of_nonneg_right hε2 hM0
        have hstep2 : QD.c0 * ((ε * ε) * quasiM0 QD) ≤
            QD.c0 * (ε * quasiM0 QD) :=
          mul_le_mul_of_nonneg_left hstep1 hcw
        have hlhs : 2 * (ε * ε) * quasiM0 QD * 1 * (QD.c0 / 8) =
            (1 / 4) * (QD.c0 * ((ε * ε) * quasiM0 QD)) := by ring
        rw [hlhs]
        have h4 : (1 / 4) * (QD.c0 * ((ε * ε) * quasiM0 QD)) ≤
            (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) :=
          mul_le_mul_of_nonneg_left hstep2 (by norm_num)
        exact h4
      simpa only [mul_one] using hmain
    exact add_le_add h_first h_second
  -- piece 2
  have hA2 : |ε * ((QD.tildeA x y
        (quasiComposite QD ε x y + s * quasiBarrier QD ε x) -
        QD.tildeA x y (quasiComposite QD ε x y)) *
        (quasiJet QD ε hε).ux x y)| ≤
      (1 / 2) * (QD.c0 * (ε * quasiM0 QD)) := by
    have hstep1 : |ε * ((QD.tildeA x y
          (quasiComposite QD ε x y + s * quasiBarrier QD ε x) -
          QD.tildeA x y (quasiComposite QD ε x y)) *
          (quasiJet QD ε hε).ux x y)| ≤
        ε * (QD.L_tildeA * quasiBarrier QD ε x) *
          (QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb) := by
      have h := mul_le_mul hlip_w hVx_bound (abs_nonneg _)
        (mul_nonneg QD.hL_tildeA hΦnonneg)
      rw [abs_mul, abs_mul, abs_of_pos hε]
      have := mul_le_mul_of_nonneg_left h hε.le
      simpa only [mul_assoc] using this
    refine hstep1.trans ?_
    rw [hΦform]
    have hrew : ε * (QD.L_tildeA *
          (ε * quasiM0 QD + ε * quasiM1 QD * E)) *
          (QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb) =
        (ε * QD.L_tildeA * QD.M_ux) *
          (ε * quasiM0 QD + ε * quasiM1 QD * E) +
        (QD.L_tildeA * (QD.M_jump * QD.a D.b)) *
          ((ε * quasiM0 QD + ε * quasiM1 QD * E) * Eb) := by
      field_simp [hε.ne']
    rw [hrew]
    have hΦle2' : ε * quasiM0 QD + ε * quasiM1 QD * E ≤ 2 * (ε * quasiM0 QD) := by
      have hεm := mul_le_mul_of_nonneg_left hM1E_le_M0 hε.le
      linarith only [hεm]
    have hΦnonneg' : 0 ≤ ε * quasiM0 QD + ε * quasiM1 QD * E := by
      have h1 := mul_nonneg hε.le (quasiM0_pos QD).le
      have h2 := mul_nonneg (mul_nonneg hε.le hM1pos.le) hEpos.le
      linarith only [h1, h2]
    have hpart1 : (ε * QD.L_tildeA * QD.M_ux) *
          (ε * quasiM0 QD + ε * quasiM1 QD * E) ≤
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by
      have h1 := mul_le_mul_of_nonneg_left hΦle2'
        (mul_nonneg (mul_nonneg hε.le QD.hL_tildeA) QD.hM_ux)
      refine h1.trans ?_
      have h1' : (ε * QD.L_tildeA * QD.M_ux) * (2 * (ε * quasiM0 QD)) =
          2 * (ε * ε) * quasiM0 QD * (QD.L_tildeA * QD.M_ux) := by ring
      rw [h1']
      have hA_nonneg : 0 ≤ 2 * (ε * ε) * quasiM0 QD :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hε.le hε.le)) (quasiM0_pos QD).le
      have hε2 : ε * ε ≤ ε := by nlinarith only [hε.le, hε1]
      have hA_le : 2 * (ε * ε) * quasiM0 QD ≤ 2 * ε * quasiM0 QD := by
        have h := mul_le_mul_of_nonneg_right hε2 (quasiM0_pos QD).le
        have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
        nlinarith only [h']
      have hprod := mul_le_mul hA_le hcoefMux
        (mul_nonneg QD.hL_tildeA QD.hM_ux)
        (mul_nonneg (mul_nonneg (by norm_num) hε.le) (quasiM0_pos QD).le)
      have hfin : 2 * ε * quasiM0 QD * (QD.c0 / 8) =
          (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by ring
      rw [hfin] at hprod
      exact hprod
    have hpart2 : (QD.L_tildeA * (QD.M_jump * QD.a D.b)) *
          ((ε * quasiM0 QD + ε * quasiM1 QD * E) * Eb) ≤
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by
      have hprod_le : (ε * quasiM0 QD + ε * quasiM1 QD * E) * Eb ≤
          2 * (ε * quasiM0 QD) := by
        have hRHS_nonneg : 0 ≤ 2 * (ε * quasiM0 QD) := by
          have h1 := mul_nonneg hε.le (quasiM0_pos QD).le
          linarith only [h1]
        calc
          (ε * quasiM0 QD + ε * quasiM1 QD * E) * Eb
              ≤ (2 * (ε * quasiM0 QD)) * 1 :=
                mul_le_mul hΦle2' hEb_one hEb_pos.le hRHS_nonneg
          _ = 2 * (ε * quasiM0 QD) := by ring
      have hfac : 0 ≤ QD.L_tildeA * (QD.M_jump * QD.a D.b) :=
        mul_nonneg QD.hL_tildeA (mul_nonneg QD.hM_jump (by linarith [QD.ha0_pos, hab_ge]))
      have h1 := mul_le_mul_of_nonneg_left hprod_le hfac
      refine h1.trans ?_
      have hrew2 : (QD.L_tildeA * (QD.M_jump * QD.a D.b)) *
            (2 * (ε * quasiM0 QD)) =
          2 * ε * quasiM0 QD * (QD.L_tildeA * (QD.M_jump * QD.a D.b)) := by ring
      rw [hrew2]
      have hfin : 2 * ε * quasiM0 QD *
            (QD.L_tildeA * (QD.M_jump * QD.a D.b)) ≤
          (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by
        have hle : 2 * ε * quasiM0 QD *
            (QD.L_tildeA * (QD.M_jump * QD.a D.b)) ≤
            2 * ε * quasiM0 QD * (QD.c0 / 8) :=
          mul_le_mul_of_nonneg_left hcoefMj
            (mul_nonneg (mul_nonneg (by norm_num) hε.le) (quasiM0_pos QD).le)
        refine hle.trans ?_
        have heq : 2 * ε * quasiM0 QD * (QD.c0 / 8) =
            (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by ring
        rw [heq]
      exact hfin
    have hsum := add_le_add hpart1 hpart2
    have hfin : (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) =
        (1 / 2) * (QD.c0 * (ε * quasiM0 QD)) := by ring
    exact hsum.trans (le_of_eq hfin)
  have hbound : |ε * (QD.tildeA x y
        (quasiComposite QD ε x y + s * quasiBarrier QD ε x) *
        (s * (quasiBarrierJet QD ε hε).ux x y)) +
      ε * ((QD.tildeA x y
        (quasiComposite QD ε x y + s * quasiBarrier QD ε x) -
        QD.tildeA x y (quasiComposite QD ε x y)) *
        (quasiJet QD ε hε).ux x y)| ≤
      (3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E)) := by
    have h := htri.trans (add_le_add hA1 hA2)
    have heq : (QD.c0 / 8) * (ε * quasiM1 QD * E) +
          (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 2) * (QD.c0 * (ε * quasiM0 QD)) =
        (3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
          (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E)) := by ring
    exact h.trans (le_of_eq heq)
  exact hbound

private lemma quasi_low_formula {D : Domain1D} (QD : QuasilinearOutflowData D)
    {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F
      (fun x y => quasiComposite QD ε x y - quasiBarrier QD ε x)
      (stripJetSub (quasiJet QD ε hε) (quasiBarrierJet QD ε hε)) x y =
    quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F
      (quasiComposite QD ε) (quasiJet QD ε hε) x y +
    (ε * (quasiBarrierJet QD ε hε).uxx x y -
      QD.a x * (quasiBarrierJet QD ε hε).ux x y) +
    (QD.B x y (quasiComposite QD ε x y - quasiBarrier QD ε x) -
      QD.B x y (quasiComposite QD ε x y)) +
    ε * (QD.tildeA x y (quasiComposite QD ε x y - quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y - (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) * (quasiJet QD ε hε).ux x y) := by
  have hux : (stripJetSub (quasiJet QD ε hε)
      (quasiBarrierJet QD ε hε)).ux x y =
      (quasiJet QD ε hε).ux x y - (quasiBarrierJet QD ε hε).ux x y := rfl
  have huxx : (stripJetSub (quasiJet QD ε hε)
      (quasiBarrierJet QD ε hε)).uxx x y =
      (quasiJet QD ε hε).uxx x y - (quasiBarrierJet QD ε hε).uxx x y := rfl
  have huyy : (stripJetSub (quasiJet QD ε hε)
      (quasiBarrierJet QD ε hε)).uyy x y =
      (quasiJet QD ε hε).uyy x y - (quasiBarrierJet QD ε hε).uyy x y := rfl
  have hPuyy : (quasiBarrierJet QD ε hε).uyy x y = 0 := rfl
  unfold quasiResidual
  rw [hux, huxx, huyy, hPuyy]
  ring_nf

private lemma quasi_high_formula {D : Domain1D} (QD : QuasilinearOutflowData D)
    {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F
      (fun x y => quasiComposite QD ε x y + quasiBarrier QD ε x)
      (stripJetAdd (quasiJet QD ε hε) (quasiBarrierJet QD ε hε)) x y =
    quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F
      (quasiComposite QD ε) (quasiJet QD ε hε) x y +
    (-ε * (quasiBarrierJet QD ε hε).uxx x y +
      QD.a x * (quasiBarrierJet QD ε hε).ux x y) +
    (QD.B x y (quasiComposite QD ε x y + quasiBarrier QD ε x) -
      QD.B x y (quasiComposite QD ε x y)) +
    ε * (QD.tildeA x y (quasiComposite QD ε x y + quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y + (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) * (quasiJet QD ε hε).ux x y) := by
  have hux : (stripJetAdd (quasiJet QD ε hε)
      (quasiBarrierJet QD ε hε)).ux x y =
      (quasiJet QD ε hε).ux x y + (quasiBarrierJet QD ε hε).ux x y := rfl
  have huxx : (stripJetAdd (quasiJet QD ε hε)
      (quasiBarrierJet QD ε hε)).uxx x y =
      (quasiJet QD ε hε).uxx x y + (quasiBarrierJet QD ε hε).uxx x y := rfl
  have huyy : (stripJetAdd (quasiJet QD ε hε)
      (quasiBarrierJet QD ε hε)).uyy x y =
      (quasiJet QD ε hε).uyy x y + (quasiBarrierJet QD ε hε).uyy x y := rfl
  have hPuyy : (quasiBarrierJet QD ε hε).uyy x y = 0 := rfl
  unfold quasiResidual
  rw [hux, huxx, huyy, hPuyy]
  ring_nf

private lemma quasi_low_residual_nonpos {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F
      (fun x y => quasiComposite QD ε x y - quasiBarrier QD ε x)
      (stripJetSub (quasiJet QD ε hε) (quasiBarrierJet QD ε hε)) x y ≤ 0 := by
  have hxcl : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  let t := D.b - x
  let E := Real.exp (-quasiGamma QD * t / ε)
  have hEpos : 0 < E := Real.exp_pos _
  have hE_nonneg : 0 ≤ E := hEpos.le
  have hγpos : 0 < quasiGamma QD := by
    unfold quasiGamma; linarith [QD.ha0_pos]
  have hp := quasi_RV_abs_le QD hε hε1 hxcl y
  have hRV_le : quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F
      (quasiComposite QD ε) (quasiJet QD ε hε) x y ≤
      ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E := by
    exact (le_abs_self _).trans (by simpa only [E, t] using hp)
  have hΦpos' : 0 < quasiBarrier QD ε x := by
    unfold quasiBarrier
    have h0 := quasiM0_pos QD
    have h1 := quasiM1_pos QD
    have hterm : 0 < ε * quasiM1 QD * E := by
      have := mul_pos hε h1
      positivity
    have hbase : 0 < ε * quasiM0 QD := mul_pos hε h0
    linarith only [hterm, hbase]
  have hΦnonneg := hΦpos'.le
  have hΦform : quasiBarrier QD ε x =
      ε * quasiM0 QD + ε * quasiM1 QD * E := rfl
  have hPux : (quasiBarrierJet QD ε hε).ux x y =
      quasiM1 QD * quasiGamma QD * E := rfl
  have hPuxx : (quasiBarrierJet QD ε hε).uxx x y =
      quasiM1 QD * quasiGamma QD ^ 2 / ε * E := rfl
  have hBdiff : QD.B x y (quasiComposite QD ε x y - quasiBarrier QD ε x) -
        QD.B x y (quasiComposite QD ε x y) ≤
      -QD.c0 * quasiBarrier QD ε x := by
    have hlow := QD.hB_lower x hxcl y
      (quasiComposite QD ε x y) (quasiComposite QD ε x y - quasiBarrier QD ε x)
      (by linarith only [hΦnonneg])
    linarith only [hlow]
  have hop_eq :
      ε * (quasiBarrierJet QD ε hε).uxx x y -
        QD.a x * (quasiBarrierJet QD ε hε).ux x y =
      -(quasiM1 QD * E * quasiGamma QD *
        (QD.a x - quasiGamma QD)) := by
    rw [hPux, hPuxx]
    field_simp [hε.ne']
    ring_nf
  have hop_le :
      ε * (quasiBarrierJet QD ε hε).uxx x y -
        QD.a x * (quasiBarrierJet QD ε hε).ux x y ≤
      -quasiCE QD * E := by
    rw [hop_eq]
    have hγabs := quasi_gamma_absorption QD hxcl
    have hM1abs := quasiM1_absorbs QD
    have hM1pos := (quasiM1_pos QD).le
    have hprod := mul_le_mul_of_nonneg_right hM1abs hE_nonneg
    have hprod2 : quasiM1 QD * (QD.a0 ^ 2 / 4) * E ≤
        quasiM1 QD * (quasiGamma QD * (QD.a x - quasiGamma QD)) * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hγabs hM1pos) hE_nonneg
    have hgoal : quasiCE QD * E ≤
        quasiM1 QD * E * quasiGamma QD * (QD.a x - quasiGamma QD) := by
      have heq : quasiM1 QD * E * quasiGamma QD * (QD.a x - quasiGamma QD) =
          quasiM1 QD * (quasiGamma QD * (QD.a x - quasiGamma QD)) * E := by ring_nf
      rw [heq]
      exact hprod.trans hprod2
    nlinarith only [hgoal]
  have hextra := quasi_extra_bound QD hε hε1 hxcl y (-1) (Or.inr rfl)
  have hextra' : |ε * (QD.tildeA x y
        (quasiComposite QD ε x y - quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y -
            (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y)| ≤
      (3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E)) := by
    have h := hextra
    convert h using 1
    ring_nf
  have hform := quasi_low_formula QD hε x y
  rw [hform]
  have hcombine :
      quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
        (fun _ _ _ => 0) QD.B QD.F
        (quasiComposite QD ε) (quasiJet QD ε hε) x y +
      (ε * (quasiBarrierJet QD ε hε).uxx x y -
        QD.a x * (quasiBarrierJet QD ε hε).ux x y) +
      (QD.B x y (quasiComposite QD ε x y - quasiBarrier QD ε x) -
        QD.B x y (quasiComposite QD ε x y)) +
      ε * (QD.tildeA x y (quasiComposite QD ε x y - quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y - (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y) ≤
      (ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E) +
      (-quasiCE QD * E) +
      (-QD.c0 * quasiBarrier QD ε x) +
      ((3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E))) := by
    have h2 : ε * (QD.tildeA x y
          (quasiComposite QD ε x y - quasiBarrier QD ε x) *
            ((quasiJet QD ε hε).ux x y - (quasiBarrierJet QD ε hε).ux x y) -
          QD.tildeA x y (quasiComposite QD ε x y) *
            (quasiJet QD ε hε).ux x y) ≤
        (3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
          (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E)) := by
      have := le_abs_self (ε * (QD.tildeA x y
        (quasiComposite QD ε x y - quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y -
            (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y))
      exact this.trans hextra'
    have h3 := add_le_add (add_le_add (add_le_add hRV_le hop_le) hBdiff) h2
    exact h3
  have hzero : (ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E) +
      (-quasiCE QD * E) +
      (-QD.c0 * quasiBarrier QD ε x) +
      ((3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E))) ≤ 0 := by
    have hΦc : -QD.c0 * quasiBarrier QD ε x =
        -(QD.c0 * (ε * quasiM0 QD)) - QD.c0 * (ε * quasiM1 QD * E) := by
      rw [hΦform]; ring_nf
    have hM0 := quasiM0_scaled QD
    have hεC : ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) ≤
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by
      have h := mul_le_mul_of_nonneg_left hM0 hε.le
      nlinarith only [h]
    have heq : (ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E) +
      (-quasiCE QD * E) +
      (-QD.c0 * quasiBarrier QD ε x) +
      ((3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E))) =
      ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) -
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) -
        (7 / 8) * (QD.c0 * (ε * quasiM1 QD * E)) := by
      rw [hΦc]; ring_nf
    rw [heq]
    have hεM1E : 0 ≤ ε * quasiM1 QD * E :=
      mul_nonneg (mul_nonneg hε.le (quasiM1_pos QD).le) hE_nonneg
    have hCnon : 0 ≤ QD.c0 * (ε * quasiM1 QD * E) :=
      mul_nonneg QD.hc0.le hεM1E
    nlinarith only [hεC, hCnon]
  exact hcombine.trans hzero

private lemma quasi_high_residual_nonneg {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    0 ≤ quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F
      (fun x y => quasiComposite QD ε x y + quasiBarrier QD ε x)
      (stripJetAdd (quasiJet QD ε hε) (quasiBarrierJet QD ε hε)) x y := by
  have hxcl : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  let t := D.b - x
  let E := Real.exp (-quasiGamma QD * t / ε)
  have hEpos : 0 < E := Real.exp_pos _
  have hE_nonneg : 0 ≤ E := hEpos.le
  have hγpos : 0 < quasiGamma QD := by
    unfold quasiGamma; linarith [QD.ha0_pos]
  have hp := quasi_RV_abs_le QD hε hε1 hxcl y
  have hRV_ge : -(ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E) ≤
      quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
        (fun _ _ _ => 0) QD.B QD.F
        (quasiComposite QD ε) (quasiJet QD ε hε) x y := by
    have hp' : |quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
        (fun _ _ _ => 0) QD.B QD.F
        (quasiComposite QD ε) (quasiJet QD ε hε) x y| ≤
        ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
          QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
          quasiCE QD * E := by
      exact (by simpa only [E, t] using hp)
    exact (neg_le_neg hp').trans (neg_abs_le _)
  have hΦpos : 0 < quasiBarrier QD ε x := by
    unfold quasiBarrier
    have h0 := quasiM0_pos QD
    have h1 := quasiM1_pos QD
    have hterm : 0 < ε * quasiM1 QD * E := by
      have := mul_pos hε h1
      positivity
    have hbase : 0 < ε * quasiM0 QD := mul_pos hε h0
    linarith only [hterm, hbase]
  have hΦnonneg := hΦpos.le
  have hΦform : quasiBarrier QD ε x =
      ε * quasiM0 QD + ε * quasiM1 QD * E := rfl
  have hPux : (quasiBarrierJet QD ε hε).ux x y =
      quasiM1 QD * quasiGamma QD * E := rfl
  have hPuxx : (quasiBarrierJet QD ε hε).uxx x y =
      quasiM1 QD * quasiGamma QD ^ 2 / ε * E := rfl
  have hBdiff : QD.c0 * quasiBarrier QD ε x ≤
      QD.B x y (quasiComposite QD ε x y + quasiBarrier QD ε x) -
        QD.B x y (quasiComposite QD ε x y) := by
    have hhigh := QD.hB_lower x hxcl y
      (quasiComposite QD ε x y + quasiBarrier QD ε x)
      (quasiComposite QD ε x y) (by linarith only [hΦnonneg])
    linarith only [hhigh]
  have hop_eq :
      -ε * (quasiBarrierJet QD ε hε).uxx x y +
        QD.a x * (quasiBarrierJet QD ε hε).ux x y =
      quasiM1 QD * E * quasiGamma QD * (QD.a x - quasiGamma QD) := by
    rw [hPux, hPuxx]
    field_simp [hε.ne']
    ring
  have hop_ge :
      quasiCE QD * E ≤
        -ε * (quasiBarrierJet QD ε hε).uxx x y +
          QD.a x * (quasiBarrierJet QD ε hε).ux x y := by
    rw [hop_eq]
    have hγabs := quasi_gamma_absorption QD hxcl
    have hM1abs := quasiM1_absorbs QD
    have hM1pos := (quasiM1_pos QD).le
    have hprod := mul_le_mul_of_nonneg_right hM1abs hE_nonneg
    have hprod2 : quasiM1 QD * (QD.a0 ^ 2 / 4) * E ≤
        quasiM1 QD * (quasiGamma QD * (QD.a x - quasiGamma QD)) * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hγabs hM1pos) hE_nonneg
    have hgoal := hprod.trans hprod2
    have heq : quasiM1 QD * E * quasiGamma QD * (QD.a x - quasiGamma QD) =
        quasiM1 QD * (quasiGamma QD * (QD.a x - quasiGamma QD)) * E := by ring
    rw [heq]
    exact hgoal
  have hextra := quasi_extra_bound QD hε hε1 hxcl y 1 (Or.inl rfl)
  have hextra' : |ε * (QD.tildeA x y
        (quasiComposite QD ε x y + quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y +
            (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y)| ≤
      (3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E)) := by
    simpa only [one_mul] using hextra
  have hform := quasi_high_formula QD hε x y
  rw [hform]
  have hextra_neg : -((3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E))) ≤
      ε * (QD.tildeA x y
        (quasiComposite QD ε x y + quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y +
            (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y) := by
    exact (neg_le_neg hextra').trans (neg_abs_le _)
  have hcombine :
      -(ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E) +
      quasiCE QD * E +
      QD.c0 * quasiBarrier QD ε x -
      ((3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E))) ≤
      quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
        (fun _ _ _ => 0) QD.B QD.F
        (quasiComposite QD ε) (quasiJet QD ε hε) x y +
      (-ε * (quasiBarrierJet QD ε hε).uxx x y +
        QD.a x * (quasiBarrierJet QD ε hε).ux x y) +
      (QD.B x y (quasiComposite QD ε x y + quasiBarrier QD ε x) -
        QD.B x y (quasiComposite QD ε x y)) +
      ε * (QD.tildeA x y (quasiComposite QD ε x y + quasiBarrier QD ε x) *
          ((quasiJet QD ε hε).ux x y + (quasiBarrierJet QD ε hε).ux x y) -
        QD.tildeA x y (quasiComposite QD ε x y) *
          (quasiJet QD ε hε).ux x y) := by
    have h := add_le_add (add_le_add (add_le_add hRV_ge hop_ge) hBdiff) hextra_neg
    exact h
  have hzero : 0 ≤ -(ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E) +
      quasiCE QD * E +
      QD.c0 * quasiBarrier QD ε x -
      ((3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E))) := by
    have hΦc : QD.c0 * quasiBarrier QD ε x =
        QD.c0 * (ε * quasiM0 QD) + QD.c0 * (ε * quasiM1 QD * E) := by
      rw [hΦform]; ring
    have hM0 := quasiM0_scaled QD
    have hεC : ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) ≤
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) := by
      have h := mul_le_mul_of_nonneg_left hM0 hε.le
      nlinarith only [h]
    have hεM1E : 0 ≤ ε * quasiM1 QD * E :=
      mul_nonneg (mul_nonneg hε.le (quasiM1_pos QD).le) hE_nonneg
    have hCnon : 0 ≤ QD.c0 * (ε * quasiM1 QD * E) :=
      mul_nonneg QD.hc0.le hεM1E
    have heq : -(ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) +
        quasiCE QD * E) +
      quasiCE QD * E +
      QD.c0 * quasiBarrier QD ε x -
      ((3 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (1 / 8) * (QD.c0 * (ε * quasiM1 QD * E))) =
      -(ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux)) +
        (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) +
        (7 / 8) * (QD.c0 * (ε * quasiM1 QD * E)) := by
      rw [hΦc]; ring
    rw [heq]
    have hCremain : 0 ≤ (1 / 4) * (QD.c0 * (ε * quasiM0 QD)) -
        ε * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
          QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) := by
      linarith only [hεC]
    nlinarith only [hCremain, hCnon]
  exact hzero.trans hcombine

private lemma quasi_VxPx_margin_bound {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ D.closed) (y : ℝ) :
    ε * QD.L_tildeA *
      (|(quasiJet QD ε hε).ux x y| +
        |(quasiBarrierJet QD ε hε).ux x y|) ≤ (3 / 8) * QD.c0 := by
  let t := D.b - x
  have ht : 0 ≤ t := by dsimp [t]; exact sub_nonneg.mpr hx.2
  let Eb := Real.exp (-QD.a D.b * t / ε)
  let E := Real.exp (-quasiGamma QD * t / ε)
  have hb : QD.a0 ≤ QD.a D.b := QD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hab_ge : 0 < QD.a D.b := lt_of_lt_of_le QD.ha0_pos hb
  have hγ : quasiGamma QD = QD.a0 / 2 := rfl
  have hγpos : 0 < quasiGamma QD := by rw [hγ]; linarith [QD.ha0_pos]
  have hEb_pos : 0 < Eb := Real.exp_pos _
  have hEpos : 0 < E := Real.exp_pos _
  have hEb_one : Eb ≤ 1 := by
    dsimp [Eb]; rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ QD.a D.b * t / ε :=
      div_nonneg (mul_nonneg hab_ge.le ht) hε.le
    have harg : -QD.a D.b * t / ε = -(QD.a D.b * t / ε) := by ring
    rw [harg]; linarith only [hnonneg]
  have hE_one : E ≤ 1 := by
    dsimp [E]; rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ quasiGamma QD * t / ε :=
      div_nonneg (mul_nonneg hγpos.le ht) hε.le
    have harg : -quasiGamma QD * t / ε = -(quasiGamma QD * t / ε) := by ring
    rw [harg]; linarith only [hnonneg]
  have hVx : |(quasiJet QD ε hε).ux x y| ≤
      QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb := by
    have hJux : (quasiJet QD ε hε).ux x y =
        QD.u0Jet.ux x y + QD.hR y *
          ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε)) := rfl
    rw [hJux]
    have hRpart : |QD.hR y * ((QD.a D.b / ε) *
        Real.exp (-QD.a D.b * (D.b - x) / ε))| ≤
        QD.M_jump * (QD.a D.b / ε) * Eb := by
      rw [abs_mul, abs_mul]
      have hexpabs : |Real.exp (-QD.a D.b * (D.b - x) / ε)| = Eb := by
        dsimp [Eb, t]; rw [abs_of_pos (Real.exp_pos _)]
      rw [hexpabs, abs_of_pos (div_pos hab_ge hε)]
      have h1 := mul_le_mul_of_nonneg_right (QD.hhR_bound y)
        (div_nonneg hab_ge.le hε.le)
      have hstep := mul_le_mul_of_nonneg_right h1 hEb_pos.le
      simpa only [mul_assoc] using hstep
    have hub := QD.hux_bound x hx y
    calc
      |QD.u0Jet.ux x y + QD.hR y *
          ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε))|
          ≤ |QD.u0Jet.ux x y| + |QD.hR y *
              ((QD.a D.b / ε) * Real.exp (-QD.a D.b * (D.b - x) / ε))| :=
        abs_add_le _ _
      _ ≤ QD.M_ux + QD.M_jump * (QD.a D.b / ε) * Eb := add_le_add hub hRpart
      _ = QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb := by ring
  have hPux : |(quasiBarrierJet QD ε hε).ux x y| =
      quasiM1 QD * quasiGamma QD * E := by
    have hP : (quasiBarrierJet QD ε hε).ux x y =
        quasiM1 QD * quasiGamma QD * E := rfl
    rw [hP, abs_of_pos (mul_pos (mul_pos (quasiM1_pos QD) hγpos) hEpos)]
  have hM1pos := (quasiM1_pos QD).le
  have hsum_abs : |(quasiJet QD ε hε).ux x y| +
        |(quasiBarrierJet QD ε hε).ux x y| ≤
      (QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb) +
        quasiM1 QD * quasiGamma QD * E := by
    rw [hPux]
    exact add_le_add hVx (le_refl _)
  have hmul := mul_le_mul_of_nonneg_left hsum_abs
    (mul_nonneg hε.le QD.hL_tildeA)
  refine hmul.trans ?_
  have hrew : ε * QD.L_tildeA *
        ((QD.M_ux + QD.M_jump * QD.a D.b / ε * Eb) +
          quasiM1 QD * quasiGamma QD * E) =
      ε * (QD.L_tildeA * QD.M_ux) +
        (QD.L_tildeA * (QD.M_jump * QD.a D.b)) * Eb +
        ε * (QD.L_tildeA * (quasiM1 QD * quasiGamma QD)) * E := by
    field_simp [hε.ne']
  rw [hrew]
  have hm1 := (quasi_margin_bounds QD).1
  have hfac2L : (0:ℝ) ≤ 2 * QD.L_tildeA := by linarith [QD.hL_tildeA]
  have hMux_le : 2 * QD.L_tildeA * QD.M_ux ≤ QD.c0 / 4 := by
    have hsum : QD.M_ux ≤ QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD := by
      have h2 : 0 ≤ QD.M_jump * QD.a D.b :=
        mul_nonneg QD.hM_jump (by linarith [QD.ha0_pos, hab_ge])
      have h3 : 0 ≤ quasiM1 QD * quasiGamma QD :=
        mul_nonneg hM1pos hγpos.le
      linarith only [QD.hM_ux, h2, h3]
    exact (mul_le_mul_of_nonneg_left hsum hfac2L).trans hm1
  have hMj_le : 2 * QD.L_tildeA * (QD.M_jump * QD.a D.b) ≤ QD.c0 / 4 := by
    have hsum : QD.M_jump * QD.a D.b ≤ QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD := by
      have h1 : 0 ≤ QD.M_ux := QD.hM_ux
      have h3 : 0 ≤ quasiM1 QD * quasiGamma QD :=
        mul_nonneg hM1pos hγpos.le
      linarith only [h1, h3]
    exact (mul_le_mul_of_nonneg_left hsum hfac2L).trans hm1
  have hM1_le : 2 * QD.L_tildeA * (quasiM1 QD * quasiGamma QD) ≤ QD.c0 / 4 := by
    have hsum : quasiM1 QD * quasiGamma QD ≤ QD.M_ux + QD.M_jump * QD.a D.b +
        quasiM1 QD * quasiGamma QD := by
      have h1 : 0 ≤ QD.M_ux := QD.hM_ux
      have h2 : 0 ≤ QD.M_jump * QD.a D.b :=
        mul_nonneg QD.hM_jump (by linarith [QD.ha0_pos, hab_ge])
      linarith only [h1, h2]
    exact (mul_le_mul_of_nonneg_left hsum hfac2L).trans hm1
  have hT1 : ε * (QD.L_tildeA * QD.M_ux) ≤ QD.c0 / 8 := by
    have hm := mul_le_mul_of_nonneg_right hMux_le hε.le
    have hm' : 2 * QD.L_tildeA * QD.M_ux * ε ≤ QD.c0 / 4 * ε := hm
    have hε1' := hε1
    have hc4 : 0 ≤ QD.c0 / 4 := by linarith [QD.hc0]
    have hrhs : QD.c0 / 4 * ε ≤ QD.c0 / 4 := by
      have := mul_le_mul_of_nonneg_left hε1' hc4
      simpa only [mul_one] using this
    have hrew : 2 * QD.L_tildeA * QD.M_ux * ε =
        2 * (ε * (QD.L_tildeA * QD.M_ux)) := by ring
    rw [hrew] at hm'
    have h2 : 2 * (ε * (QD.L_tildeA * QD.M_ux)) ≤ QD.c0 / 4 :=
      hm'.trans hrhs
    linarith only [h2]
  have hT2 : (QD.L_tildeA * (QD.M_jump * QD.a D.b)) * Eb ≤ QD.c0 / 8 := by
    have hcoef : QD.L_tildeA * (QD.M_jump * QD.a D.b) ≤ QD.c0 / 8 := by
      linarith only [hMj_le]
    have hA_nonneg : 0 ≤ QD.L_tildeA * (QD.M_jump * QD.a D.b) :=
      mul_nonneg QD.hL_tildeA (mul_nonneg QD.hM_jump (by linarith [QD.ha0_pos, hab_ge]))
    have hc8 : 0 ≤ QD.c0 / 8 := by linarith [QD.hc0]
    have hprod := mul_le_mul hcoef hEb_one hEb_pos.le hc8
    have hrew : (QD.c0 / 8) * 1 = QD.c0 / 8 := by ring
    rw [hrew] at hprod
    exact hprod
  have hT3 : ε * (QD.L_tildeA * (quasiM1 QD * quasiGamma QD)) * E ≤
      QD.c0 / 8 := by
    have hcoef : QD.L_tildeA * (quasiM1 QD * quasiGamma QD) ≤ QD.c0 / 8 := by
      linarith only [hM1_le]
    have hA_nonneg : 0 ≤ QD.L_tildeA * (quasiM1 QD * quasiGamma QD) :=
      mul_nonneg QD.hL_tildeA (mul_nonneg hM1pos hγpos.le)
    have hc8 : 0 ≤ QD.c0 / 8 := by linarith [QD.hc0]
    have hprod1 := mul_le_mul hε1 hcoef hA_nonneg (by norm_num : (0:ℝ) ≤ 1)
    have hnonEA : 0 ≤ ε * (QD.L_tildeA * (quasiM1 QD * quasiGamma QD)) :=
      mul_nonneg (by linarith [hε]) hA_nonneg
    have hnonR : 0 ≤ 1 * (QD.c0 / 8) := by linarith only [hc8]
    have hprod2 := mul_le_mul hprod1 hE_one hEpos.le hnonR
    have hrew : (1 * (QD.c0 / 8)) * 1 = QD.c0 / 8 := by ring
    rw [hrew] at hprod2
    simpa only [mul_assoc] using hprod2
  have hsumT : ε * (QD.L_tildeA * QD.M_ux) +
      (QD.L_tildeA * (QD.M_jump * QD.a D.b)) * Eb +
      ε * (QD.L_tildeA * (quasiM1 QD * quasiGamma QD)) * E ≤
      (3 / 8) * QD.c0 := by
    have hc : 0 ≤ QD.c0 := QD.hc0.le
    nlinarith only [hT1, hT2, hT3, hc]
  exact hsumT

private lemma quasi_margin_low {D : Domain1D} (QD : QuasilinearOutflowData D)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ)
    {z w : ℝ} (hzw : w < z) :
    QD.B x y z - QD.B x y w >
      |(QD.a x + ε * QD.tildeA x y z) - (QD.a x + ε * QD.tildeA x y w)| *
        |(stripJetSub (quasiJet QD ε hε) (quasiBarrierJet QD ε hε)).ux x y| := by
  have hxcl : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  have hlow := QD.hB_lower x hxcl y z w hzw.le
  have hux_abs : |(stripJetSub (quasiJet QD ε hε)
        (quasiBarrierJet QD ε hε)).ux x y| ≤
      |(quasiJet QD ε hε).ux x y| + |(quasiBarrierJet QD ε hε).ux x y| := by
    have hux : (stripJetSub (quasiJet QD ε hε)
        (quasiBarrierJet QD ε hε)).ux x y =
        (quasiJet QD ε hε).ux x y - (quasiBarrierJet QD ε hε).ux x y := rfl
    rw [hux]
    exact abs_sub_le_sum _ _
  have hlip := QD.hAtilde_lip x hxcl y z w
  have hdiff : |(QD.a x + ε * QD.tildeA x y z) -
        (QD.a x + ε * QD.tildeA x y w)| =
      ε * |QD.tildeA x y z - QD.tildeA x y w| := by
    have heq : (QD.a x + ε * QD.tildeA x y z) -
        (QD.a x + ε * QD.tildeA x y w) =
        ε * (QD.tildeA x y z - QD.tildeA x y w) := by ring
    rw [heq, abs_mul, abs_of_pos hε]
  have hprod_le : |(QD.a x + ε * QD.tildeA x y z) -
        (QD.a x + ε * QD.tildeA x y w)| *
        |(stripJetSub (quasiJet QD ε hε) (quasiBarrierJet QD ε hε)).ux x y| ≤
      ((3 / 8) * QD.c0) * (z - w) := by
    rw [hdiff]
    have h1 : ε * |QD.tildeA x y z - QD.tildeA x y w| ≤
        ε * (QD.L_tildeA * |z - w|) :=
      mul_le_mul_of_nonneg_left hlip hε.le
    have h2 : |z - w| = z - w := abs_of_pos (sub_pos.mpr hzw)
    rw [h2] at h1
    have h3 := mul_le_mul h1 hux_abs (abs_nonneg _)
      (mul_nonneg hε.le (mul_nonneg QD.hL_tildeA (sub_nonneg.mpr hzw.le)))
    refine h3.trans ?_
    have hbound := quasi_VxPx_margin_bound QD hε hε1 hxcl y
    calc
      (ε * (QD.L_tildeA * (z - w))) *
          (|(quasiJet QD ε hε).ux x y| +
            |(quasiBarrierJet QD ε hε).ux x y|)
          = (z - w) *
              (ε * QD.L_tildeA *
                (|(quasiJet QD ε hε).ux x y| +
                  |(quasiBarrierJet QD ε hε).ux x y|)) := by ring
      _ ≤ (z - w) * ((3 / 8) * QD.c0) :=
        mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hzw.le)
      _ = ((3 / 8) * QD.c0) * (z - w) := by ring
  have hstrict : ((3 / 8) * QD.c0) * (z - w) < QD.c0 * (z - w) := by
    have hpos : 0 < z - w := sub_pos.mpr hzw
    nlinarith only [QD.hc0, hpos]
  exact lt_of_le_of_lt hprod_le (lt_of_lt_of_le hstrict hlow)

private lemma quasi_margin_high {D : Domain1D} (QD : QuasilinearOutflowData D)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ D.interior) (y : ℝ)
    {z w : ℝ} (hzw : w < z) :
    QD.B x y z - QD.B x y w >
      |(QD.a x + ε * QD.tildeA x y z) - (QD.a x + ε * QD.tildeA x y w)| *
        |(stripJetAdd (quasiJet QD ε hε) (quasiBarrierJet QD ε hε)).ux x y| := by
  have hxcl : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
  have hlow := QD.hB_lower x hxcl y z w hzw.le
  have hux_abs : |(stripJetAdd (quasiJet QD ε hε)
        (quasiBarrierJet QD ε hε)).ux x y| ≤
      |(quasiJet QD ε hε).ux x y| + |(quasiBarrierJet QD ε hε).ux x y| := by
    have hux : (stripJetAdd (quasiJet QD ε hε)
        (quasiBarrierJet QD ε hε)).ux x y =
        (quasiJet QD ε hε).ux x y + (quasiBarrierJet QD ε hε).ux x y := rfl
    rw [hux]
    exact abs_add_le _ _
  have hlip := QD.hAtilde_lip x hxcl y z w
  have hdiff : |(QD.a x + ε * QD.tildeA x y z) -
        (QD.a x + ε * QD.tildeA x y w)| =
      ε * |QD.tildeA x y z - QD.tildeA x y w| := by
    have heq : (QD.a x + ε * QD.tildeA x y z) -
        (QD.a x + ε * QD.tildeA x y w) =
        ε * (QD.tildeA x y z - QD.tildeA x y w) := by ring
    rw [heq, abs_mul, abs_of_pos hε]
  have hprod_le : |(QD.a x + ε * QD.tildeA x y z) -
        (QD.a x + ε * QD.tildeA x y w)| *
        |(stripJetAdd (quasiJet QD ε hε) (quasiBarrierJet QD ε hε)).ux x y| ≤
      ((3 / 8) * QD.c0) * (z - w) := by
    rw [hdiff]
    have h1 : ε * |QD.tildeA x y z - QD.tildeA x y w| ≤
        ε * (QD.L_tildeA * |z - w|) :=
      mul_le_mul_of_nonneg_left hlip hε.le
    have h2 : |z - w| = z - w := abs_of_pos (sub_pos.mpr hzw)
    rw [h2] at h1
    have h3 := mul_le_mul h1 hux_abs (abs_nonneg _)
      (mul_nonneg hε.le (mul_nonneg QD.hL_tildeA (sub_nonneg.mpr hzw.le)))
    refine h3.trans ?_
    have hbound := quasi_VxPx_margin_bound QD hε hε1 hxcl y
    calc
      (ε * (QD.L_tildeA * (z - w))) *
          (|(quasiJet QD ε hε).ux x y| +
            |(quasiBarrierJet QD ε hε).ux x y|)
          = (z - w) *
              (ε * QD.L_tildeA *
                (|(quasiJet QD ε hε).ux x y| +
                  |(quasiBarrierJet QD ε hε).ux x y|)) := by ring
      _ ≤ (z - w) * ((3 / 8) * QD.c0) :=
        mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hzw.le)
      _ = ((3 / 8) * QD.c0) * (z - w) := by ring
  have hstrict : ((3 / 8) * QD.c0) * (z - w) < QD.c0 * (z - w) := by
    have hpos : 0 < z - w := sub_pos.mpr hzw
    nlinarith only [QD.hc0, hpos]
  exact lt_of_le_of_lt hprod_le (lt_of_lt_of_le hstrict hlow)

private lemma quasi_boundary_left {D : Domain1D} (QD : QuasilinearOutflowData D)
    {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    |quasiComposite QD ε D.a y - QD.G y| ≤ quasiBarrier QD ε D.a := by
  have hLpos : 0 < D.b - D.a := sub_pos.mpr D.hab
  have hab : QD.a0 ≤ QD.a D.b := QD.ha0 D.b ⟨D.hab.le, le_rfl⟩
  have hdiff : quasiComposite QD ε D.a y - QD.G y =
      QD.hR y * Real.exp (-QD.a D.b * (D.b - D.a) / ε) := by
    dsimp only [quasiComposite]
    rw [QD.hleft_in y]
    ring
  rw [hdiff]
  have hEpos := Real.exp_pos (-QD.a D.b * (D.b - D.a) / ε)
  have hE_le : Real.exp (-QD.a D.b * (D.b - D.a) / ε) ≤
      Real.exp (-QD.a0 * (D.b - D.a) / ε) := by
    apply Real.exp_le_exp.mpr
    have harg1 : -QD.a D.b * (D.b - D.a) / ε =
        -(QD.a D.b * (D.b - D.a) / ε) := by ring
    have harg2 : -QD.a0 * (D.b - D.a) / ε =
        -(QD.a0 * (D.b - D.a) / ε) := by ring
    rw [harg1, harg2]
    have hdiv : QD.a0 * (D.b - D.a) / ε ≤
        QD.a D.b * (D.b - D.a) / ε :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hab hLpos.le) hε.le
    linarith only [hdiv]
  have hu_pos : 0 < QD.a0 * (D.b - D.a) / ε :=
    div_pos (mul_pos QD.ha0_pos hLpos) hε
  have hE_inv : Real.exp (-QD.a0 * (D.b - D.a) / ε) ≤
      1 / (QD.a0 * (D.b - D.a) / ε) := by
    have harg : -QD.a0 * (D.b - D.a) / ε =
        -(QD.a0 * (D.b - D.a) / ε) := by ring
    rw [harg]
    exact exp_neg_le_inv hu_pos
  have hE_le_eps : Real.exp (-QD.a0 * (D.b - D.a) / ε) ≤
      ε / (QD.a0 * (D.b - D.a)) := by
    calc
      _ ≤ 1 / (QD.a0 * (D.b - D.a) / ε) := hE_inv
      _ = ε / (QD.a0 * (D.b - D.a)) := by field_simp [hε.ne']
  have hEbound := hE_le.trans hE_le_eps
  have hR_bound : |QD.hR y| ≤ QD.M_jump := QD.hhR_bound y
  have hprod : |QD.hR y * Real.exp (-QD.a D.b * (D.b - D.a) / ε)| ≤
      ε * (QD.M_jump / (QD.a0 * (D.b - D.a))) := by
    rw [abs_mul, abs_of_pos hEpos]
    calc
      |QD.hR y| * Real.exp (-QD.a D.b * (D.b - D.a) / ε)
          ≤ QD.M_jump * (ε / (QD.a0 * (D.b - D.a))) :=
        mul_le_mul hR_bound hEbound hEpos.le QD.hM_jump
      _ = ε * (QD.M_jump / (QD.a0 * (D.b - D.a))) := by ring
  have hM0_ge : QD.M_jump / (QD.a0 * (D.b - D.a)) ≤ quasiM0 QD := by
    unfold quasiM0
    have hbase : 0 ≤ 4 * (QD.M_uxx + QD.M_uyy + QD.M_jump2 +
        QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux) / QD.c0 := by
      apply div_nonneg
      · apply mul_nonneg (by norm_num)
        have hCv : 0 ≤ 1 + QD.M_u0 + QD.M_jump := by linarith [QD.hM_u0, QD.hM_jump]
        have hprod : 0 ≤ QD.L_tildeA * (1 + QD.M_u0 + QD.M_jump) * QD.M_ux :=
          mul_nonneg (mul_nonneg QD.hL_tildeA hCv) QD.hM_ux
        linarith [QD.hM_uxx, QD.hM_uyy, QD.hM_jump2]
      · exact QD.hc0.le
    have h1 := (quasiM1_pos QD).le
    linarith only [hbase, h1]
  have hleM0 : |quasiComposite QD ε D.a y - QD.G y| ≤ ε * quasiM0 QD := by
    rw [hdiff]
    calc
      |QD.hR y * Real.exp (-QD.a D.b * (D.b - D.a) / ε)|
          ≤ ε * (QD.M_jump / (QD.a0 * (D.b - D.a))) := hprod
      _ ≤ ε * quasiM0 QD := mul_le_mul_of_nonneg_left hM0_ge hε.le
  have hΦge : ε * quasiM0 QD ≤ quasiBarrier QD ε D.a := by
    unfold quasiBarrier
    have hterm : 0 ≤ ε * quasiM1 QD *
        Real.exp (-quasiGamma QD * (D.b - D.a) / ε) := by
      have := (quasiM1_pos QD).le
      positivity
    linarith only [hterm]
  have hleM0' : |QD.hR y * Real.exp (-QD.a D.b * (D.b - D.a) / ε)| ≤
      ε * quasiM0 QD := by
    simpa only [hdiff] using hleM0
  exact hleM0'.trans hΦge

/-- Theorem III: quasilinear outflow barrier error for any known classical
solution.  The barrier, composite approximation, residual estimates, boundary
ordering, and convective dominance margin are all constructed internally. -/
theorem quasilinear_outflow_barrier_error {D : Domain1D}
    (QD : QuasilinearOutflowData D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℝ → ℝ → ℝ}
    (hu : NonlinearStripSolution (stripOfDomain D) ε ε
      (fun x y z => QD.a x + ε * QD.tildeA x y z)
      (fun _ _ _ => 0) QD.B QD.F QD.G QD.H u) :
    ∀ x ∈ D.closed, ∀ y, |u x y - quasiComposite QD ε x y| ≤
      (quasiM0 QD + quasiM1 QD) * ε := by
  let Vjet := quasiJet QD ε hε
  let Pjet := quasiBarrierJet QD ε hε
  let L := stripJetSub Vjet Pjet
  let Bbar := stripJetAdd Vjet Pjet
  have hlo_res : ∀ x ∈ D.interior, ∀ y,
      quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
        (fun _ _ _ => 0) QD.B QD.F
        (fun x y => quasiComposite QD ε x y - quasiBarrier QD ε x) L x y ≤ 0 := by
    intro x hx y
    exact quasi_low_residual_nonpos QD hε hε1 hx y
  have hhi_res : ∀ x ∈ D.interior, ∀ y,
      0 ≤ quasiResidual ε (fun x y z => QD.a x + ε * QD.tildeA x y z)
        (fun _ _ _ => 0) QD.B QD.F
        (fun x y => quasiComposite QD ε x y + quasiBarrier QD ε x) Bbar x y := by
    intro x hx y
    exact quasi_high_residual_nonneg QD hε hε1 hx y
  have hleftlo : ∀ y, quasiComposite QD ε D.a y - quasiBarrier QD ε D.a ≤ QD.G y := by
    intro y
    have h := abs_le.mp (quasi_boundary_left QD hε y)
    linarith only [h.2]
  have hleftge : ∀ y, QD.G y ≤ quasiComposite QD ε D.a y + quasiBarrier QD ε D.a := by
    intro y
    have h := abs_le.mp (quasi_boundary_left QD hε y)
    linarith only [h.1]
  have hVb : ∀ y, quasiComposite QD ε D.b y = QD.H y := by
    intro y
    dsimp only [quasiComposite]
    have hexp1 : Real.exp (-QD.a D.b * (D.b - D.b) / ε) = 1 := by
      rw [sub_self, mul_zero, zero_div, Real.exp_zero]
    rw [hexp1, QD.hR_def y]
    ring
  have hrightlo : ∀ y,
      quasiComposite QD ε D.b y - quasiBarrier QD ε D.b ≤ QD.H y := by
    intro y
    have hΦnon := quasiBarrier_nonneg QD hε (D.b)
    rw [hVb y]
    linarith only [hΦnon]
  have hrightge : ∀ y,
      QD.H y ≤ quasiComposite QD ε D.b y + quasiBarrier QD ε D.b := by
    intro y
    have hΦnon := quasiBarrier_nonneg QD hε (D.b)
    rw [hVb y]
    linarith only [hΦnon]
  have hmlo : ∀ x ∈ D.interior, ∀ y, ∀ z w : ℝ, w < z →
      QD.B x y z - QD.B x y w >
        |(QD.a x + ε * QD.tildeA x y z) - (QD.a x + ε * QD.tildeA x y w)| *
          |L.ux x y| + |(0:ℝ) - 0| * |L.uy x y| := by
    intro x hx y z w hzw
    have h := quasi_margin_low QD hε hε1 hx y hzw
    simpa only [sub_self, abs_zero, zero_mul, add_zero] using h
  have hmhi : ∀ x ∈ D.interior, ∀ y, ∀ z w : ℝ, w < z →
      QD.B x y z - QD.B x y w >
        |(QD.a x + ε * QD.tildeA x y z) - (QD.a x + ε * QD.tildeA x y w)| *
          |Bbar.ux x y| + |(0:ℝ) - 0| * |Bbar.uy x y| := by
    intro x hx y z w hzw
    have h := quasi_margin_high QD hε hε1 hx y hzw
    simpa only [sub_self, abs_zero, zero_mul, add_zero] using h
  have hsand := quasilinear_strip_barrier_sandwich hε hε hu L Bbar
    hlo_res hhi_res hleftlo hrightlo hleftge hrightge hmlo hmhi
  intro x hx y
  have h1 := (hsand x hx y).1
  have h2 := (hsand x hx y).2
  have hΦnon := quasiBarrier_nonneg QD hε x
  have hΦle := quasiBarrier_le QD hε hx
  have habs : |u x y - quasiComposite QD ε x y| ≤ quasiBarrier QD ε x :=
    abs_le.mpr ⟨by linarith only [h1, hΦnon], by linarith only [h2, hΦnon]⟩
  calc
    |u x y - quasiComposite QD ε x y| ≤ quasiBarrier QD ε x := habs
    _ ≤ ε * (quasiM0 QD + quasiM1 QD) := hΦle
    _ = (quasiM0 QD + quasiM1 QD) * ε := by ring

end

end M6a2D.Nonlinear2D
