/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.TwoDim.Comparison

/-! # Linear existence interfaces and finite-mode realizations on strips -/

set_option autoImplicit false

namespace M6a2D

open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

noncomputable section

private def clip (D : M7a1D.Domain1D) (x : ℝ) : ℝ := max D.a (min x D.b)

private theorem clip_mem (D : M7a1D.Domain1D) (x : ℝ) : clip D x ∈ D.closed :=
  ⟨le_max_left _ _, max_le D.hab.le (min_le_right _ _)⟩

private theorem clip_eq (D : M7a1D.Domain1D) {x : ℝ} (hx : x ∈ D.closed) : clip D x = x :=
  (congrArg (max D.a) (min_eq_left hx.2)).trans (max_eq_right hx.1)

private theorem continuous_clip (D : M7a1D.Domain1D) : Continuous (clip D) :=
  continuous_const.max (continuous_id.min continuous_const)

private def extendOn (D : M7a1D.Domain1D) (h : ℝ → ℝ) : ℝ → ℝ := h ∘ clip D

private theorem continuous_extendOn {D : M7a1D.Domain1D} {h : ℝ → ℝ} (hc : ContinuousOn h D.closed) :
    Continuous (extendOn D h) := hc.comp_continuous (continuous_clip D) (clip_mem D)

private def greenA (D : M7a1D.Domain1D) (k x : ℝ) : ℝ := Real.sinh (k * (x - D.a))
private def greenB (D : M7a1D.Domain1D) (k x : ℝ) : ℝ := Real.sinh (k * (D.b - x))
private def greenDA (D : M7a1D.Domain1D) (k x : ℝ) : ℝ := k * Real.cosh (k * (x - D.a))
private def greenDB (D : M7a1D.Domain1D) (k x : ℝ) : ℝ := -k * Real.cosh (k * (D.b - x))
private def greenF (D : M7a1D.Domain1D) (k ν : ℝ) (h : ℝ → ℝ) (ca x : ℝ) : ℝ :=
  ν * k * ca + ∫ z in D.a..x, greenA D k z * extendOn D h z
private def greenG (D : M7a1D.Domain1D) (k ν : ℝ) (h : ℝ → ℝ) (cb x : ℝ) : ℝ :=
  ν * k * cb + ∫ z in x..D.b, greenB D k z * extendOn D h z
private def greenDen (D : M7a1D.Domain1D) (k ν : ℝ) : ℝ := ν * k * Real.sinh (k * (D.b - D.a))

/-- The two pieces of the Dirichlet Green kernel, with hyperbolic boundary lifting.
The continuous extension by endpoint values affects only the function outside the interval. -/
def screenedPoisson1D (D : M7a1D.Domain1D) (ν μ : ℝ) (h : ℝ → ℝ) (ca cb x : ℝ) : ℝ :=
  let k := Real.sqrt (μ / ν)
  (greenB D k x * greenF D k ν h ca x + greenA D k x * greenG D k ν h cb x) / greenDen D k ν

private def screenedD (D : M7a1D.Domain1D) (ν μ : ℝ) (h : ℝ → ℝ) (ca cb x : ℝ) : ℝ :=
  let k := Real.sqrt (μ / ν)
  (greenDB D k x * greenF D k ν h ca x + greenDA D k x * greenG D k ν h cb x) / greenDen D k ν

private theorem greenA_deriv (D : M7a1D.Domain1D) (k x : ℝ) :
    HasDerivAt (greenA D k) (greenDA D k x) x := by
  exact ((((hasDerivAt_id x).sub_const D.a).const_mul k).sinh).congr_deriv (by simp [greenDA, mul_comm])

private theorem greenB_deriv (D : M7a1D.Domain1D) (k x : ℝ) :
    HasDerivAt (greenB D k) (greenDB D k x) x := by
  exact ((((hasDerivAt_id x).const_sub D.b).const_mul k).sinh).congr_deriv (by simp [greenDB, mul_comm])

private theorem greenDA_deriv (D : M7a1D.Domain1D) (k x : ℝ) :
    HasDerivAt (greenDA D k) (k ^ 2 * greenA D k x) x := by
  exact ((((hasDerivAt_id x).sub_const D.a).const_mul k).cosh.const_mul k).congr_deriv
    (by simp only [greenA, id_eq, mul_one]; ring)

private theorem greenDB_deriv (D : M7a1D.Domain1D) (k x : ℝ) :
    HasDerivAt (greenDB D k) (k ^ 2 * greenB D k x) x := by
  exact ((((hasDerivAt_id x).const_sub D.b).const_mul k).cosh.const_mul (-k)).congr_deriv
    (by simp only [greenB, id_eq]; ring)

private theorem greenF_deriv (D : M7a1D.Domain1D) (k ν ca x : ℝ) {h : ℝ → ℝ}
    (hc : ContinuousOn h D.closed) :
    HasDerivAt (greenF D k ν h ca) (greenA D k x * extendOn D h x) x := by
  have hA : Continuous (fun z => greenA D k z * extendOn D h z) :=
    (continuous_iff_continuousAt.mpr fun z => (greenA_deriv D k z).continuousAt).mul (continuous_extendOn hc)
  exact (intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable _ _)
    (hA.stronglyMeasurableAtFilter _ _) hA.continuousAt).const_add _

private theorem greenG_deriv (D : M7a1D.Domain1D) (k ν cb x : ℝ) {h : ℝ → ℝ}
    (hc : ContinuousOn h D.closed) :
    HasDerivAt (greenG D k ν h cb) (-(greenB D k x * extendOn D h x)) x := by
  have hB : Continuous (fun z => greenB D k z * extendOn D h z) :=
    (continuous_iff_continuousAt.mpr fun z => (greenB_deriv D k z).continuousAt).mul (continuous_extendOn hc)
  exact (intervalIntegral.integral_hasDerivAt_left (hB.intervalIntegrable _ _)
    (hB.stronglyMeasurableAtFilter _ _) hB.continuousAt).const_add _

private theorem greenW (D : M7a1D.Domain1D) (k x : ℝ) :
    greenDB D k x * greenA D k x - greenDA D k x * greenB D k x = -k * Real.sinh (k * (D.b - D.a)) := by
  have he : k * (D.b - D.a) = k * (x - D.a) + k * (D.b - x) := by ring
  rw [he, Real.sinh_add]
  unfold greenDB greenDA greenB greenA
  ring

private theorem greenDen_pos (D : M7a1D.Domain1D) {k ν : ℝ} (hk : 0 < k) (hν : 0 < ν) :
    0 < greenDen D k ν := mul_pos (mul_pos hν hk) (Real.sinh_pos_iff.mpr (mul_pos hk (sub_pos.mpr D.hab)))

private theorem screened_deriv (D : M7a1D.Domain1D) (ν μ ca cb x : ℝ) {h : ℝ → ℝ}
    (hc : ContinuousOn h D.closed) :
    HasDerivAt (screenedPoisson1D D ν μ h ca cb) (screenedD D ν μ h ca cb x) x := by
  let k := Real.sqrt (μ / ν)
  apply ((((greenB_deriv D k x).mul (greenF_deriv D k ν ca x hc)).add
    ((greenA_deriv D k x).mul (greenG_deriv D k ν cb x hc))).div_const (greenDen D k ν)).congr_deriv
  unfold screenedD
  dsimp only
  congr 1
  ring

private theorem screenedD_deriv (D : M7a1D.Domain1D) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (ca cb x : ℝ) {h : ℝ → ℝ} (hc : ContinuousOn h D.closed) :
    HasDerivAt (screenedD D ν μ h ca cb)
      ((μ * screenedPoisson1D D ν μ h ca cb x - extendOn D h x) / ν) x := by
  let k := Real.sqrt (μ / ν)
  apply ((((greenDB_deriv D k x).mul (greenF_deriv D k ν ca x hc)).add
    ((greenDA_deriv D k x).mul (greenG_deriv D k ν cb x hc))).div_const (greenDen D k ν)).congr_deriv
  have hk : 0 < k := Real.sqrt_pos.2 (div_pos hμ hν)
  have hk2 : k ^ 2 = μ / ν := Real.sq_sqrt (div_nonneg hμ.le hν.le)
  change _ = (μ * ((greenB D k x * greenF D k ν h ca x + greenA D k x * greenG D k ν h cb x) /
    greenDen D k ν) - extendOn D h x) / ν
  rw [show (k ^ 2 * greenB D k x * greenF D k ν h ca x + greenDB D k x * (greenA D k x * extendOn D h x) +
      (k ^ 2 * greenA D k x * greenG D k ν h cb x + greenDA D k x * -(greenB D k x * extendOn D h x))) =
      k ^ 2 * (greenB D k x * greenF D k ν h ca x + greenA D k x * greenG D k ν h cb x) +
        (greenDB D k x * greenA D k x - greenDA D k x * greenB D k x) * extendOn D h x by ring,
    greenW, hk2]
  field_simp [hν.ne', (greenDen_pos D hk hν).ne']
  unfold greenDen
  ring

theorem screenedPoisson1D_left (D : M7a1D.Domain1D) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (h : ℝ → ℝ) (ca cb : ℝ) : screenedPoisson1D D ν μ h ca cb D.a = ca := by
  have kpos := Real.sqrt_pos.2 (div_pos hμ hν)
  simp only [screenedPoisson1D, greenF, greenA, greenB, sub_self, mul_zero, Real.sinh_zero,
    zero_mul, add_zero, intervalIntegral.integral_same]
  unfold greenDen
  rw [← mul_assoc, mul_comm (Real.sinh _), mul_comm _ ca]
  exact mul_div_cancel_right₀ _ (greenDen_pos D kpos hν).ne'

theorem screenedPoisson1D_right (D : M7a1D.Domain1D) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (h : ℝ → ℝ) (ca cb : ℝ) : screenedPoisson1D D ν μ h ca cb D.b = cb := by
  have kpos := Real.sqrt_pos.2 (div_pos hμ hν)
  simp only [screenedPoisson1D, greenG, greenA, greenB, sub_self, mul_zero, Real.sinh_zero,
    zero_mul, zero_add, intervalIntegral.integral_same, add_zero]
  unfold greenDen
  rw [← mul_assoc, mul_comm (Real.sinh _), mul_comm _ cb]
  exact mul_div_cancel_right₀ _ (greenDen_pos D kpos hν).ne'

theorem screenedPoisson1D_contDiff (D : M7a1D.Domain1D) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    {h : ℝ → ℝ} (hc : ContinuousOn h D.closed) (ca cb : ℝ) :
    ContDiff ℝ 2 (screenedPoisson1D D ν μ h ca cb) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, contDiff_one_iff_deriv,
    funext fun x => (screened_deriv D ν μ ca cb x hc).deriv,
    funext fun x => (screenedD_deriv D hν hμ ca cb x hc).deriv]
  exact ⟨fun x => (screened_deriv D ν μ ca cb x hc).differentiableAt, by simp,
    fun x => (screenedD_deriv D hν hμ ca cb x hc).differentiableAt,
    ((continuous_iff_continuousAt.mpr fun x => (screened_deriv D ν μ ca cb x hc).continuousAt).const_mul μ
      |>.sub (continuous_extendOn hc)).div_const ν⟩

theorem screenedPoisson1D_equation (D : M7a1D.Domain1D) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    {h : ℝ → ℝ} (hc : ContinuousOn h D.closed) (ca cb : ℝ) {x : ℝ} (hx : x ∈ D.closed) :
    -ν * deriv (deriv (screenedPoisson1D D ν μ h ca cb)) x + μ * screenedPoisson1D D ν μ h ca cb x = h x := by
  rw [funext fun z => (screened_deriv D ν μ ca cb z hc).deriv,
    (screenedD_deriv D hν hμ ca cb x hc).deriv]
  have he : extendOn D h x = h x := congrArg h (clip_eq D hx)
  rw [he]
  field_simp [hν.ne']
  ring

/-- The Green solution carries actual one-sided first and second derivatives on the
closed Dirichlet interval, including at the endpoints. -/
theorem screenedPoisson1D_within_jet (D : M7a1D.Domain1D) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    {h : ℝ → ℝ} (hc : ContinuousOn h D.closed) (ca cb : ℝ) :
    let w := screenedPoisson1D D ν μ h ca cb
    (∀ x ∈ D.closed, HasDerivWithinAt w (deriv w x) D.closed x ∧
      HasDerivWithinAt (deriv w) ((μ * w x - h x) / ν) D.closed x) ∧
    ContinuousOn (fun x => (μ * w x - h x) / ν) D.closed := by
  dsimp only
  have hfirst : deriv (screenedPoisson1D D ν μ h ca cb) = screenedD D ν μ h ca cb :=
    funext fun x => (screened_deriv D ν μ ca cb x hc).deriv
  have hw := (screenedPoisson1D_contDiff D hν hμ hc ca cb).continuous.continuousOn (s := D.closed)
  refine ⟨?_, ((hw.const_mul μ).sub hc).div_const ν⟩
  intro x hx
  rw [hfirst, ← show extendOn D h x = h x from congrArg h (clip_eq D hx)]
  exact ⟨(screened_deriv D ν μ ca cb x hc).hasDerivWithinAt,
    (screenedD_deriv D hν hμ ca cb x hc).hasDerivWithinAt⟩

private def tensorSum {ι : Type} (K : Finset ι) (a b : ι → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ K, a i x * b i y

private def tensorJet {ι : Type} (S : Strip2D) (K : Finset ι) (a ax axx b byy byyy : ι → ℝ → ℝ)
    (ha : ∀ i ∈ K, ∀ x, HasDerivAt (a i) (ax i x) x)
    (hax : ∀ i ∈ K, ∀ x, HasDerivAt (ax i) (axx i x) x)
    (hb : ∀ i ∈ K, ∀ y, HasDerivAt (b i) (byy i y) y)
    (hby : ∀ i ∈ K, ∀ y, HasDerivAt (byy i) (byyy i y) y) :
    StripSpaceJet2D S (tensorSum K a b) where
  ux := tensorSum K ax b
  uxx := tensorSum K axx b
  uy := tensorSum K a byy
  uyy := tensorSum K a byyy
  dx x y _ := HasDerivAt.fun_sum fun i hi => (ha i hi x).mul_const (b i y)
  dxx x y _ := HasDerivAt.fun_sum fun i hi => (hax i hi x).mul_const (b i y)
  dy x y _ := HasDerivAt.fun_sum fun i hi => (hb i hi y).const_mul (a i x)
  dyy x y _ := HasDerivAt.fun_sum fun i hi => (hby i hi y).const_mul (a i x)
  left y := (HasDerivAt.fun_sum fun i hi => (ha i hi S.domX.a).mul_const (b i y)).hasDerivWithinAt
  right y := (HasDerivAt.fun_sum fun i hi => (ha i hi S.domX.b).mul_const (b i y)).hasDerivWithinAt

private theorem tensor_continuous {ι : Type} (K : Finset ι) {a b : ι → ℝ → ℝ}
    (ha : ∀ i ∈ K, Continuous (a i)) (hb : ∀ i ∈ K, Continuous (b i)) :
    Continuous (fun p : ℝ × ℝ => tensorSum K a b p.1 p.2) :=
  continuous_finsetSum _ fun i hi => ((ha i hi).comp continuous_fst).mul ((hb i hi).comp continuous_snd)

private theorem tensor_periodic {ι : Type} (K : Finset ι) (a : ι → ℝ → ℝ) {b : ι → ℝ → ℝ} {L : ℝ}
    (hb : ∀ i ∈ K, Periodic (b i) L) (x : ℝ) : Periodic (tensorSum K a b x) L := by
  intro y
  apply Finset.sum_congr rfl
  intro i hi
  rw [hb i hi y]

private def wave (S : Strip2D) (k : ℕ) : ℝ := 2 * Real.pi * k / S.periodY
private def trig (S : Strip2D) (k : ℕ) (sine : Bool) (y : ℝ) : ℝ :=
  if sine then Real.sin (wave S k * y) else Real.cos (wave S k * y)
private def trigD (S : Strip2D) (k : ℕ) (sine : Bool) (y : ℝ) : ℝ :=
  if sine then wave S k * Real.cos (wave S k * y) else -wave S k * Real.sin (wave S k * y)

private theorem trig_deriv (S : Strip2D) (k : ℕ) (e : Bool) (y : ℝ) :
    HasDerivAt (trig S k e) (trigD S k e y) y := by
  cases e
  · exact (((hasDerivAt_id y).const_mul (wave S k)).cos).congr_deriv (by simp [trigD, mul_comm, neg_mul])
  · exact (((hasDerivAt_id y).const_mul (wave S k)).sin).congr_deriv (by simp [trigD, mul_comm])

private theorem trigD_deriv (S : Strip2D) (k : ℕ) (e : Bool) (y : ℝ) :
    HasDerivAt (trigD S k e) (-(wave S k)^2 * trig S k e y) y := by
  cases e
  · exact ((((hasDerivAt_id y).const_mul (wave S k)).sin).const_mul (-wave S k)).congr_deriv
      (by change -wave S k * (Real.cos (wave S k * y) * (wave S k * 1)) = _; simp [trig]; ring)
  · exact ((((hasDerivAt_id y).const_mul (wave S k)).cos).const_mul (wave S k)).congr_deriv
      (by change wave S k * (-Real.sin (wave S k * y) * (wave S k * 1)) = _; simp [trig]; ring)

private theorem trig_periodic (S : Strip2D) (k : ℕ) (e : Bool) : Periodic (trig S k e) S.periodY := by
  intro y
  have hw : wave S k * (y + S.periodY) = wave S k * y + k * (2 * Real.pi) := by
    rw [mul_add]
    unfold wave
    field_simp [S.hLy.ne']
  cases e <;> simp [trig, hw]

private theorem trig_abs_le (S : Strip2D) (k : ℕ) (e : Bool) (y : ℝ) : |trig S k e y| ≤ 1 := by
  cases e
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- `false` is the cosine coefficient and `true` the sine coefficient. -/
structure SeparableEllipticData2D where
  modes : Finset ℕ
  forcing : ℕ → Bool → ℝ → ℝ
  left : ℕ → Bool → ℝ
  right : ℕ → Bool → ℝ

private def ellModes (d : SeparableEllipticData2D) : Finset (ℕ × Bool) := d.modes ×ˢ Finset.univ

def SeparableEllipticData2D.source (d : SeparableEllipticData2D) (S : Strip2D) : ℝ → ℝ → ℝ :=
  tensorSum (ellModes d) (fun i => d.forcing i.1 i.2) (fun i => trig S i.1 i.2)

def SeparableEllipticData2D.leftValue (d : SeparableEllipticData2D) (S : Strip2D) (y : ℝ) : ℝ :=
  ∑ i ∈ ellModes d, d.left i.1 i.2 * trig S i.1 i.2 y

def SeparableEllipticData2D.rightValue (d : SeparableEllipticData2D) (S : Strip2D) (y : ℝ) : ℝ :=
  ∑ i ∈ ellModes d, d.right i.1 i.2 * trig S i.1 i.2 y

private def ellRate (S : Strip2D) (ν₂ lam : ℝ) (k : ℕ) := lam + ν₂ * wave S k ^ 2

private theorem ellRate_pos (S : Strip2D) {ν₂ lam : ℝ} (hν₂ : 0 < ν₂) (hlam : 0 < lam) (k : ℕ) :
    0 < ellRate S ν₂ lam k := add_pos_of_pos_of_nonneg hlam (mul_nonneg hν₂.le (sq_nonneg _))

private def ellAmp (S : Strip2D) (ν₁ ν₂ lam : ℝ) (d : SeparableEllipticData2D) (i : ℕ × Bool) : ℝ → ℝ :=
  screenedPoisson1D S.domX ν₁ (ellRate S ν₂ lam i.1) (d.forcing i.1 i.2) (d.left i.1 i.2) (d.right i.1 i.2)

def separableStripEllipticSolve (S : Strip2D) (ν₁ ν₂ lam : ℝ) (d : SeparableEllipticData2D) : ℝ → ℝ → ℝ :=
  tensorSum (ellModes d) (ellAmp S ν₁ ν₂ lam d) (fun i => trig S i.1 i.2)

private def constantElliptic (S : Strip2D) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (lam : ℝ) (f : ℝ → ℝ → ℝ) : Elliptic2DProblem S.interior where
  a11 _ _ := ν₁
  a22 _ _ := ν₂
  b1 _ _ := 0
  b2 _ _ := 0
  reaction _ _ z := lam * z
  source := f
  ha11_pos _ _ _ := hν₁
  ha22_pos _ _ _ := hν₂

private theorem dirichlet_strict (g : ℝ → ℝ → ℝ) : (BoundaryOp2D.dirichlet g).IsStrictRobinOrDirichlet :=
  ⟨zero_lt_one, le_rfl⟩

private theorem dirichlet_minus (g : ℝ → ℝ → ℝ) (u ux y t : ℝ) :
    (BoundaryOp2D.dirichlet g).evalMinus u ux y t = u - g y t := by
  simp [BoundaryOp2D.evalMinus, BoundaryOp2D.slice, BoundaryOp2D.dirichlet, M7a1D.BoundaryOp1D.evalLeft]

private theorem dirichlet_plus (g : ℝ → ℝ → ℝ) (u ux y t : ℝ) :
    (BoundaryOp2D.dirichlet g).evalPlus u ux y t = u - g y t := by
  simp [BoundaryOp2D.evalPlus, BoundaryOp2D.slice, BoundaryOp2D.dirichlet, M7a1D.BoundaryOp1D.evalRight]

/-- The classical elliptic target records boundary residuals and the actual interior jet. -/
structure StripEllipticSolution {S : Strip2D} (P : Elliptic2DProblem S.interior) (Bl Br : BoundaryOp2D)
    {u : ℝ → ℝ → ℝ} (U : StripEllipticJet2D S u) : Prop where
  residual : ∀ x ∈ S.domX.interior, ∀ y, P.residualOn U.toInteriorJet2D x y = 0
  left : ∀ y, Bl.evalMinus (u S.domX.a y) (U.ux S.domX.a y) y 0 = 0
  right : ∀ y, Br.evalPlus (u S.domX.b y) (U.ux S.domX.b y) y 0 = 0

private theorem elliptic_solution_unique {S : Strip2D} {P : Elliptic2DProblem S.interior} {Bl Br : BoundaryOp2D}
    (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    (hm : ∀ x ∈ S.domX.interior, ∀ y, StrictMono (P.reaction x y))
    {u v : ℝ → ℝ → ℝ} {U : StripEllipticJet2D S u} {V : StripEllipticJet2D S v}
    (hu : StripEllipticSolution P Bl Br U) (hv : StripEllipticSolution P Bl Br V) :
    ∀ x ∈ S.domX.closed, ∀ y, u x y = v x y := by
  refine strip_elliptic_uniqueness P hl hr (U := U) (V := V) ?_ ?_ hm
  · exact ⟨fun x hx y => ((hu.residual x hx y).trans (hv.residual x hx y).symm).le,
      fun y => ((hu.left y).trans (hv.left y).symm).le, fun y => ((hu.right y).trans (hv.right y).symm).le⟩
  · exact ⟨fun x hx y => ((hv.residual x hx y).trans (hu.residual x hx y).symm).le,
      fun y => ((hv.left y).trans (hu.left y).symm).le, fun y => ((hv.right y).trans (hu.right y).symm).le⟩

/-- General finite tangential Fourier data, with independent Dirichlet data at both ends. -/
theorem separable_strip_elliptic_linear_exists_unique (S : Strip2D) {ν₁ ν₂ lam : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (d : SeparableEllipticData2D)
    (hc : ∀ k ∈ d.modes, ∀ e, ContinuousOn (d.forcing k e) S.domX.closed) :
    let P := constantElliptic S hν₁ hν₂ lam (d.source S)
    let Bl := BoundaryOp2D.dirichlet (fun y _ => d.leftValue S y)
    let Br := BoundaryOp2D.dirichlet (fun y _ => d.rightValue S y)
    let u := separableStripEllipticSolve S ν₁ ν₂ lam d
    (∃ U : StripEllipticJet2D S u, StripEllipticSolution P Bl Br U) ∧
      (∀ {v : ℝ → ℝ → ℝ} {V : StripEllipticJet2D S v}, StripEllipticSolution P Bl Br V →
        ∀ x ∈ S.domX.closed, ∀ y, v x y = u x y) := by
  dsimp only
  let a := ellAmp S ν₁ ν₂ lam d
  let b := fun i : ℕ × Bool => trig S i.1 i.2
  let K := ellModes d
  have hca (i : ℕ × Bool) (hi : i ∈ K) : ContDiff ℝ 2 (a i) :=
    screenedPoisson1D_contDiff S.domX hν₁ (ellRate_pos S hν₂ hlam i.1)
      (hc i.1 (Finset.mem_product.mp hi).1 i.2) _ _
  have hd (i : ℕ × Bool) (hi : i ∈ K) (x : ℝ) : HasDerivAt (a i) (deriv (a i) x) x :=
    ((hca i hi).differentiable (by norm_num) x).hasDerivAt
  have hdd (i : ℕ × Bool) (hi : i ∈ K) (x : ℝ) :
      HasDerivAt (deriv (a i)) (deriv (deriv (a i)) x) x :=
    ((hca i hi).differentiable_deriv_two x).hasDerivAt
  let U : StripEllipticJet2D S (separableStripEllipticSolve S ν₁ ν₂ lam d) :=
    { toStripSpaceJet2D := tensorJet S K a (fun i => deriv (a i)) (fun i => deriv (deriv (a i))) b
        (fun i => trigD S i.1 i.2) (fun i y => -(wave S i.1)^2 * b i y)
        hd hdd (fun i _ => trig_deriv S i.1 i.2) (fun i _ => trigD_deriv S i.1 i.2)
      continuousOn := (tensor_continuous K (fun i hi => (hca i hi).continuous)
        (fun i _ => continuous_iff_continuousAt.mpr fun y => (trig_deriv S i.1 i.2 y).continuousAt)).continuousOn
      periodicY := fun x _ => tensor_periodic K a (fun i _ => trig_periodic S i.1 i.2) x }
  have hsol : StripEllipticSolution (constantElliptic S hν₁ hν₂ lam (d.source S))
      (BoundaryOp2D.dirichlet (fun y _ => d.leftValue S y)) (BoundaryOp2D.dirichlet (fun y _ => d.rightValue S y)) U := by
    constructor
    · intro x hx y
      have he (i : ℕ × Bool) (hi : i ∈ K) := screenedPoisson1D_equation S.domX hν₁
        (ellRate_pos S hν₂ hlam i.1) (hc i.1 (Finset.mem_product.mp hi).1 i.2) (d.left i.1 i.2)
        (d.right i.1 i.2) (Ioo_subset_Icc_self hx)
      change -ν₁ * (∑ i ∈ K, deriv (deriv (a i)) x * b i y) -
          ν₂ * (∑ i ∈ K, a i x * (-(wave S i.1)^2 * b i y)) + 0 * _ + 0 * _ +
          lam * (∑ i ∈ K, a i x * b i y) - (∑ i ∈ K, d.forcing i.1 i.2 x * b i y) = 0
      simp only [zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      have h := he i hi
      change -ν₁ * deriv (deriv (a i)) x + (lam + ν₂ * wave S i.1 ^ 2) * a i x = _ at h
      rw [← h]
      ring
    · intro y
      rw [dirichlet_minus]
      apply sub_eq_zero.mpr
      apply Finset.sum_congr rfl
      intro i _
      change a i S.domX.a * b i y = _
      rw [show a i S.domX.a = d.left i.1 i.2 from screenedPoisson1D_left S.domX hν₁
        (ellRate_pos S hν₂ hlam i.1) _ _ _]
    · intro y
      rw [dirichlet_plus]
      apply sub_eq_zero.mpr
      apply Finset.sum_congr rfl
      intro i _
      change a i S.domX.b * b i y = _
      rw [show a i S.domX.b = d.right i.1 i.2 from screenedPoisson1D_right S.domX hν₁
        (ellRate_pos S hν₂ hlam i.1) _ _ _]
  exact ⟨⟨U, hsol⟩, fun hv => elliptic_solution_unique (dirichlet_strict _) (dirichlet_strict _)
    (fun _ _ _ _ _ h => mul_lt_mul_of_pos_left h hlam) hv hsol⟩

private def normalOnlyJet (S : Strip2D) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    StripEllipticJet2D S (fun x _ => w x) where
  ux x _ := deriv w x
  uxx x _ := deriv (deriv w) x
  uy _ _ := 0
  uyy _ _ := 0
  dx x _ _ := (hw.differentiable (by norm_num) x).hasDerivAt
  dxx x _ _ := (hw.differentiable_deriv_two x).hasDerivAt
  dy x y _ := hasDerivAt_const y (w x)
  dyy _ y _ := hasDerivAt_const y _
  left _ := (hw.differentiable (by norm_num) _).hasDerivAt.hasDerivWithinAt
  right _ := (hw.differentiable (by norm_num) _).hasDerivAt.hasDerivWithinAt
  continuousOn := (hw.continuous.comp continuous_fst).continuousOn
  periodicY _ _ _ := rfl

/-- Maximum modulus from the one-dimensional restriction of strip comparison. -/
theorem screenedPoisson1D_abs_le (D : M7a1D.Domain1D) {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    {h : ℝ → ℝ} (hc : ContinuousOn h D.closed) {ca cb H : ℝ}
    (hH : ∀ x ∈ D.closed, |h x| ≤ H) {x : ℝ} (hx : x ∈ D.closed) :
    |screenedPoisson1D D ν μ h ca cb x| ≤ max (max |ca| |cb|) (H / μ) := by
  let S : Strip2D := ⟨D, 1, zero_lt_one⟩
  let w := screenedPoisson1D D ν μ h ca cb
  let M := max (max |ca| |cb|) (H / μ)
  let P := constantElliptic S hν zero_lt_one μ (fun _ _ => 0)
  let B := BoundaryOp2D.dirichlet (fun _ _ => 0)
  let W := normalOnlyJet S (screenedPoisson1D_contDiff D hν hμ hc ca cb)
  let U := normalOnlyJet S (w := fun _ => M) contDiff_const
  let L := normalOnlyJet S (w := fun _ => -M) contDiff_const
  have hM : H ≤ μ * M := by
    rw [mul_comm μ]
    exact (div_le_iff₀ hμ).mp (le_max_right _ _)
  have hca : |ca| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hcb : |cb| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have he (z : ℝ) (hz : z ∈ D.interior) (y : ℝ) : P.residualOn W.toInteriorJet2D z y = h z := by
    change -ν * deriv (deriv w) z - 1 * 0 + 0 * _ + 0 * 0 + μ * w z - 0 = h z
    simp only [mul_zero, sub_zero, zero_mul, add_zero]
    exact screenedPoisson1D_equation D hν hμ hc ca cb (Ioo_subset_Icc_self hz)
  have hU (z y : ℝ) : P.residualOn U.toInteriorJet2D z y = μ * M := by
    simp [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, P, U, normalOnlyJet, constantElliptic]
  have hL (z y : ℝ) : P.residualOn L.toInteriorJet2D z y = -(μ * M) := by
    simp [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, P, L, normalOnlyJet, constantElliptic]
  have ha : w D.a = ca := screenedPoisson1D_left D hν hμ h ca cb
  have hb : w D.b = cb := screenedPoisson1D_right D hν hμ h ca cb
  have hlo : StripEllipticOrder P B B L W := ⟨fun z hz y => by
    rw [hL, he z hz]; linarith [(abs_le.mp (hH z (Ioo_subset_Icc_self hz))).1],
    fun _ => by rw [dirichlet_minus, dirichlet_minus, sub_le_sub_iff_right]; exact (abs_le.mp hca).1.trans_eq ha.symm,
    fun _ => by rw [dirichlet_plus, dirichlet_plus, sub_le_sub_iff_right]; exact (abs_le.mp hcb).1.trans_eq hb.symm⟩
  have hhi : StripEllipticOrder P B B W U := ⟨fun z hz y => by
    rw [he z hz, hU]; exact ((le_abs_self _).trans (hH z (Ioo_subset_Icc_self hz))).trans hM,
    fun _ => by rw [dirichlet_minus, dirichlet_minus, sub_le_sub_iff_right]; exact ha.le.trans (abs_le.mp hca).2,
    fun _ => by rw [dirichlet_plus, dirichlet_plus, sub_le_sub_iff_right]; exact hb.le.trans (abs_le.mp hcb).2⟩
  exact abs_le.mpr (strip_elliptic_enclosure P (dirichlet_strict _) (dirichlet_strict _) hlo hhi
    (fun _ _ _ _ _ hlt => mul_lt_mul_of_pos_left hlt hμ) x hx 0)

/-- Spatial mode `(m,k,e)` has positive normal index `m+1` and tangential index `k`.
The Boolean is `false` for cosine and `true` for sine. -/
structure SeparableParabolicData2D where
  modes : Finset (ℕ × ℕ × Bool)
  forcing : (ℕ × ℕ × Bool) → ℝ → ℝ

private def normalWave (S : Strip2D) (m : ℕ) : ℝ := (m + 1) * Real.pi / S.domX.length
private def normalSin (S : Strip2D) (m : ℕ) (x : ℝ) : ℝ := Real.sin (normalWave S m * (x - S.domX.a))
private def normalSinD (S : Strip2D) (m : ℕ) (x : ℝ) : ℝ :=
  normalWave S m * Real.cos (normalWave S m * (x - S.domX.a))

private theorem normalSin_deriv (S : Strip2D) (m : ℕ) (x : ℝ) :
    HasDerivAt (normalSin S m) (normalSinD S m x) x :=
  ((((hasDerivAt_id x).sub_const S.domX.a).const_mul (normalWave S m)).sin).congr_deriv
    (by simp [normalSinD, mul_comm])

private theorem normalSinD_deriv (S : Strip2D) (m : ℕ) (x : ℝ) :
    HasDerivAt (normalSinD S m) (-(normalWave S m)^2 * normalSin S m x) x :=
  (((((hasDerivAt_id x).sub_const S.domX.a).const_mul (normalWave S m)).cos).const_mul
    (normalWave S m)).congr_deriv (by simp [normalSin, pow_two]; ring)

private theorem normalSin_a (S : Strip2D) (m : ℕ) : normalSin S m S.domX.a = 0 := by
  simp [normalSin]

private theorem normalSin_b (S : Strip2D) (m : ℕ) : normalSin S m S.domX.b = 0 := by
  have hl : S.domX.b - S.domX.a ≠ 0 := sub_ne_zero.mpr S.domX.hab.ne'
  unfold normalSin normalWave M7a1D.Domain1D.length
  rw [div_mul_cancel₀ _ hl, ← Nat.cast_one, ← Nat.cast_add]
  exact Real.sin_nat_mul_pi (m + 1)

private def parRate (S : Strip2D) (ν₁ ν₂ lam : ℝ) (i : ℕ × ℕ × Bool) : ℝ :=
  ν₁ * normalWave S i.1 ^ 2 + ν₂ * wave S i.2.1 ^ 2 + lam

private theorem parRate_pos (S : Strip2D) {ν₁ ν₂ lam : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam)
    (i : ℕ × ℕ × Bool) : 0 < parRate S ν₁ ν₂ lam i :=
  add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hν₁.le (sq_nonneg _)) (mul_nonneg hν₂.le (sq_nonneg _))) hlam

def SeparableParabolicData2D.source (d : SeparableParabolicData2D) (S : Strip2D) (x y t : ℝ) : ℝ :=
  ∑ i ∈ d.modes, (d.forcing i t * normalSin S i.1 x) * trig S i.2.1 i.2.2 y

def separableStripParabolicSolve (S : Strip2D) (ν₁ ν₂ lam T : ℝ) (d : SeparableParabolicData2D) (x y t : ℝ) : ℝ :=
  ∑ i ∈ d.modes, (M7a1D.periodicScalarResolvent (parRate S ν₁ ν₂ lam i) T (d.forcing i) t * normalSin S i.1 x) *
    trig S i.2.1 i.2.2 y

private def constantParabolic (S : Strip2D) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Parabolic2DProblem S.interior where
  a11 _ _ := ν₁
  a22 _ _ := ν₂
  b1 _ _ := 0
  b2 _ _ := 0
  reaction _ _ _ z := lam * z
  source := f
  ha11_pos _ _ _ := hν₁
  ha22_pos _ _ _ := hν₂

structure StripParabolicPeriodicSolution {S : Strip2D} (P : Parabolic2DProblem S.interior) (Bl Br : BoundaryOp2D)
    {T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} (U : StripParabolicPeriodicJet2D S T u) : Prop where
  residual : ∀ x ∈ S.domX.interior, ∀ y t, P.residualOn (U.space t).toInteriorJet2D x y t (U.ut x y t) = 0
  left : ∀ y t, Bl.evalMinus (u S.domX.a y t) ((U.space t).ux S.domX.a y) y t = 0
  right : ∀ y t, Br.evalPlus (u S.domX.b y t) ((U.space t).ux S.domX.b y) y t = 0

private theorem periodic_solution_unique {S : Strip2D} {P : Parabolic2DProblem S.interior} {Bl Br : BoundaryOp2D}
    {T : ℝ} (hT : 0 < T) (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    (hm : ∀ x ∈ S.domX.interior, ∀ y t, StrictMono (P.reaction x y t))
    {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicPeriodicJet2D S T u} {V : StripParabolicPeriodicJet2D S T v}
    (hu : StripParabolicPeriodicSolution P Bl Br U) (hv : StripParabolicPeriodicSolution P Bl Br V) :
    ∀ x ∈ S.domX.closed, ∀ y t, u x y t = v x y t := by
  refine strip_parabolic_periodic_uniqueness P hT hl hr (U := U) (V := V) ?_ ?_ hm
  · exact ⟨fun x hx y t => ((hu.residual x hx y t).trans (hv.residual x hx y t).symm).le,
      fun y t => ((hu.left y t).trans (hv.left y t).symm).le,
      fun y t => ((hu.right y t).trans (hv.right y t).symm).le⟩
  · exact ⟨fun x hx y t => ((hv.residual x hx y t).trans (hu.residual x hx y t).symm).le,
      fun y t => ((hv.left y t).trans (hu.left y t).symm).le,
      fun y t => ((hv.right y t).trans (hu.right y t).symm).le⟩

theorem separable_strip_parabolic_periodic_exists_unique (S : Strip2D) {ν₁ ν₂ lam T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (hT : 0 < T) (d : SeparableParabolicData2D)
    (hc : ∀ i ∈ d.modes, Continuous (d.forcing i)) (hp : ∀ i ∈ d.modes, Periodic (d.forcing i) T) :
    let P := constantParabolic S hν₁ hν₂ lam (d.source S)
    let B := BoundaryOp2D.dirichlet (fun _ _ => 0)
    let u := separableStripParabolicSolve S ν₁ ν₂ lam T d
    (∃ U : StripParabolicPeriodicJet2D S T u, StripParabolicPeriodicSolution P B B U) ∧
      (∀ {v : ℝ → ℝ → ℝ → ℝ} {V : StripParabolicPeriodicJet2D S T v}, StripParabolicPeriodicSolution P B B V →
        ∀ x ∈ S.domX.closed, ∀ y t, v x y t = u x y t) := by
  dsimp only
  let K := d.modes
  let μ := parRate S ν₁ ν₂ lam
  let A := fun i : ℕ × ℕ × Bool => M7a1D.periodicScalarResolvent (μ i) T (d.forcing i)
  let a := fun (t : ℝ) (i : ℕ × ℕ × Bool) x => A i t * normalSin S i.1 x
  let b := fun i : ℕ × ℕ × Bool => trig S i.2.1 i.2.2
  let bD := fun i : ℕ × ℕ × Bool => trigD S i.2.1 i.2.2
  let bDD := fun (i : ℕ × ℕ × Bool) y => -(wave S i.2.1)^2 * b i y
  let aD := fun (t : ℝ) (i : ℕ × ℕ × Bool) x => A i t * normalSinD S i.1 x
  let aDD := fun (t : ℝ) (i : ℕ × ℕ × Bool) x => A i t * (-(normalWave S i.1)^2 * normalSin S i.1 x)
  let At := fun (i : ℕ × ℕ × Bool) t => d.forcing i t - μ i * A i t
  have hAt (i : ℕ × ℕ × Bool) (hi : i ∈ K) (t : ℝ) : HasDerivAt (A i) (At i t) t :=
    M7a1D.periodicScalarResolvent_hasDerivAt (parRate_pos S hν₁ hν₂ hlam i) hT (hc i hi) (hp i hi) t
  let U : StripParabolicPeriodicJet2D S T (separableStripParabolicSolve S ν₁ ν₂ lam T d) :=
    { space := fun t => tensorJet S K (a t) (aD t) (aDD t) b bD bDD
        (fun i _ x => (normalSin_deriv S i.1 x).const_mul _) (fun i _ x => (normalSinD_deriv S i.1 x).const_mul _)
        (fun i _ => trig_deriv S i.2.1 i.2.2) (fun i _ => trigD_deriv S i.2.1 i.2.2)
      continuousOn := by
        apply Continuous.continuousOn
        apply continuous_finsetSum
        intro i hi
        exact ((((continuous_iff_continuousAt.mpr fun t => (hAt i hi t).continuousAt).comp
          (continuous_snd.comp continuous_snd)).mul
          ((continuous_iff_continuousAt.mpr fun x => (normalSin_deriv S i.1 x).continuousAt).comp continuous_fst)).mul
          ((continuous_iff_continuousAt.mpr fun y => (trig_deriv S i.2.1 i.2.2 y).continuousAt).comp
            (continuous_fst.comp continuous_snd)))
      periodicY := fun x _ t => tensor_periodic K (a t) (fun i _ => trig_periodic S i.2.1 i.2.2) x
      periodicT := fun x _ y t => by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(M7a1D.periodicScalarResolvent_periodic (hp i hi) (μ i)) t]
      ut := fun x y t => ∑ i ∈ K, (At i t * normalSin S i.1 x) * b i y
      dt := fun x _ y t => HasDerivAt.fun_sum fun i hi =>
        ((hAt i hi t).mul_const (normalSin S i.1 x)).mul_const (b i y) }
  have hsol : StripParabolicPeriodicSolution (constantParabolic S hν₁ hν₂ lam (d.source S))
      (BoundaryOp2D.dirichlet (fun _ _ => 0)) (BoundaryOp2D.dirichlet (fun _ _ => 0)) U := by
    constructor
    · intro x _ y t
      change (∑ i ∈ K, (At i t * normalSin S i.1 x) * b i y) - ν₁ * tensorSum K (aDD t) b x y -
        ν₂ * tensorSum K (a t) bDD x y + 0 * _ + 0 * _ + lam * tensorSum K (a t) b x y - d.source S x y t = 0
      unfold tensorSum SeparableParabolicData2D.source
      dsimp only [K]
      simp only [zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro i _
      dsimp [At, μ, parRate, aDD, a, bDD]
      ring
    · intro y t
      rw [dirichlet_minus, sub_zero]
      exact Finset.sum_eq_zero fun i _ => by simp [normalSin_a]
    · intro y t
      rw [dirichlet_plus, sub_zero]
      exact Finset.sum_eq_zero fun i _ => by simp [normalSin_b]
  exact ⟨⟨U, hsol⟩, fun hv => periodic_solution_unique hT (dirichlet_strict _) (dirichlet_strict _)
    (fun _ _ _ _ _ _ h => mul_lt_mul_of_pos_left h hlam) hv hsol⟩

theorem separableStripParabolicSolve_abs_le (S : Strip2D) {ν₁ ν₂ lam T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (hT : 0 < T) (d : SeparableParabolicData2D)
    (hc : ∀ i ∈ d.modes, Continuous (d.forcing i)) (hp : ∀ i ∈ d.modes, Periodic (d.forcing i) T)
    {H : (ℕ × ℕ × Bool) → ℝ} (hH : ∀ i ∈ d.modes, ∀ t, |d.forcing i t| ≤ H i) (x y t : ℝ) :
    |separableStripParabolicSolve S ν₁ ν₂ lam T d x y t| ≤ ∑ i ∈ d.modes, H i / parRate S ν₁ ν₂ lam i := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_mul]
  apply le_trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (trig_abs_le _ _ _ _))
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  exact M7a1D.periodicScalarResolvent_abs_le (parRate_pos S hν₁ hν₂ hlam i) hT (hc i hi) (hp i hi) (hH i hi) t

/-! ## Order iteration: the only analytic input is closure of the linear graph -/

private def pointLE {ι E : Type} (X : Set ι) (value : E → ι → ℝ) (u v : E) : Prop :=
  ∀ p ∈ X, value u p ≤ value v p

private theorem orbit_bounds {ι E : Type} {X : Set ι} {value : E → ι → ℝ}
    {F : E → E} {a b : E} (hab : pointLE X value a b)
    (ha : pointLE X value a (F a)) (hb : pointLE X value (F b) b)
    (hF : ∀ {u v}, pointLE X value a u → pointLE X value v b → pointLE X value u v →
      pointLE X value (F u) (F v)) :
    ∀ n, pointLE X value a (F^[n] a) ∧ pointLE X value (F^[n] a) (F^[n+1] a) ∧
      pointLE X value (F^[n+1] a) (F^[n+1] b) ∧ pointLE X value (F^[n+1] b) (F^[n] b) ∧
      pointLE X value (F^[n] b) b := by
  have hrefl (w : E) : pointLE X value w w := fun _ _ => le_rfl
  have htrans {x y z : E} (h₁ : pointLE X value x y) (h₂ : pointLE X value y z) : pointLE X value x z :=
    fun p hp => (h₁ p hp).trans (h₂ p hp)
  intro n
  induction n with
  | zero =>
    exact ⟨hrefl a, ha, hF (hrefl a) (hrefl b) hab, hb, hrefl b⟩
  | succ n ih =>
    obtain ⟨hl, hm, hc, hq, hu⟩ := ih
    have hl' := htrans hl hm
    have hu' := htrans hq hu
    refine ⟨hl', ?_, ?_, ?_, hu'⟩
    · simpa only [iterate_succ_apply' F (n + 1), iterate_succ_apply' F n] using hF hl (htrans hc hu') hm
    · simpa only [iterate_succ_apply' F (n + 1)] using hF hl' hu' hc
    · simpa only [iterate_succ_apply' F (n + 1), iterate_succ_apply' F n] using hF (htrans hl' hc) hu hq

private theorem le_shift_solution_continuous {a b Λ c : ℝ} {r : ℝ → ℝ}
    (hm : MonotoneOn (fun z => Λ * z - r z) (Icc a b)) (hr : Monotone r) :
    ContinuousOn (fun z => c + (Λ * z - r z)) (Icc a b) := by
  apply (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal |Λ|) ?_).continuousOn
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
  rcases le_total x y with hxy | hyx
  · have hs := hm hx hy hxy
    rw [abs_of_nonpos (by linarith : c + (Λ * x - r x) - (c + (Λ * y - r y)) ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    nlinarith [hr hxy, le_abs_self Λ, mul_nonneg (sub_nonneg.mpr (le_abs_self Λ)) (sub_nonneg.mpr hxy)]
  · have hs := hm hy hx hyx
    rw [abs_of_nonneg (by linarith : 0 ≤ c + (Λ * x - r x) - (c + (Λ * y - r y))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    nlinarith [hr hyx, le_abs_self Λ, mul_nonneg (sub_nonneg.mpr (le_abs_self Λ)) (sub_nonneg.mpr hyx)]

private theorem graph_iteration {ι E : Type} {X Y : Set ι} (hYX : Y ⊆ X)
    (val : E → ι → ℝ) (A : (ι → ℝ) → Prop) (Lin : (ι → ℝ) → E → Prop)
    (solve : ∀ h, A h → ∃ U, Lin h U)
    (limit : ∀ (seq : ℕ → E) (rhs : ℕ → ι → ℝ) (u h : ι → ℝ),
      (∀ n, A (rhs n) ∧ Lin (rhs n) (seq n)) →
      ((∀ p ∈ X, Monotone (fun n => val (seq n) p)) ∨ (∀ p ∈ X, Antitone (fun n => val (seq n) p))) →
      (∀ p ∈ X, Tendsto (fun n => val (seq n) p) atTop (𝓝 (u p))) →
      (∀ p ∈ Y, Tendsto (fun n => rhs n p) atTop (𝓝 (h p))) →
      A h ∧ ∃ U, val U = u ∧ Lin h U)
    (order : ∀ {h g U V}, Lin h U → Lin g V → (∀ p ∈ Y, h p ≤ g p) → pointLE X val U V)
    (a b : E) (G : ι → ℝ → ℝ) (hab : pointLE X val a b)
    (had : ∀ U, pointLE X val a U → pointLE X val U b → A (fun p => G p (val U p)))
    (ha : ∀ U, Lin (fun p => G p (val a p)) U → pointLE X val a U)
    (hb : ∀ U, Lin (fun p => G p (val b p)) U → pointLE X val U b)
    (hm : ∀ p ∈ Y, MonotoneOn (G p) (Icc (val a p) (val b p)))
    (hc : ∀ p ∈ Y, ContinuousOn (G p) (Icc (val a p) (val b p))) :
    ∃ U V, Lin (fun p => G p (val U p)) U ∧ Lin (fun p => G p (val V p)) V ∧
      pointLE X val a U ∧ pointLE X val U V ∧ pointLE X val V b ∧
      ∀ W, Lin (fun p => G p (val W p)) W → pointLE X val a W → pointLE X val W b →
        pointLE X val U W ∧ pointLE X val W V := by
  classical
  let N := fun (U : E) p => G p (val U p)
  let F : E → E := fun U => if H : pointLE X val a U ∧ pointLE X val U b then
    (solve (N U) (had U H.1 H.2)).choose else a
  have hrefl (w : E) : pointLE X val w w := fun _ _ => le_rfl
  have htrans {x y z : E} (h₁ : pointLE X val x y) (h₂ : pointLE X val y z) : pointLE X val x z :=
    fun p hp => (h₁ p hp).trans (h₂ p hp)
  have step {U : E} (h₁ : pointLE X val a U) (h₂ : pointLE X val U b) : Lin (N U) (F U) := by
    rw [show F U = (solve (N U) (had U h₁ h₂)).choose from dite_eq_left ⟨h₁,h₂⟩]
    exact (solve (N U) (had U h₁ h₂)).choose_spec
  have nord {U V : E} (h₁ : pointLE X val a U) (h₂ : pointLE X val V b) (h₃ : pointLE X val U V) :
      ∀ p ∈ Y, N U p ≤ N V p := fun p hp =>
    hm p hp ⟨h₁ p (hYX hp), (htrans h₃ h₂) p (hYX hp)⟩
      ⟨(htrans h₁ h₃) p (hYX hp), h₂ p (hYX hp)⟩ (h₃ p (hYX hp))
  have hF {U V : E} (h₁ : pointLE X val a U) (h₂ : pointLE X val V b) (h₃ : pointLE X val U V) :
      pointLE X val (F U) (F V) := order (step h₁ (htrans h₃ h₂)) (step (htrans h₁ h₃) h₂) (nord h₁ h₂ h₃)
  let l := fun n : ℕ => F^[n] a
  let u := fun n : ℕ => F^[n] b
  have orb := orbit_bounds hab (ha (F a) (step (hrefl a) hab)) (hb (F b) (step hab (hrefl b))) @hF
  have pair (n : ℕ) : pointLE X val (l n) (u n) := by
    cases n with
    | zero => exact hab
    | succ n => exact (orb n).2.2.1
  have ll (n : ℕ) : pointLE X val a (l n) := (orb n).1
  have uu (n : ℕ) : pointLE X val (u n) b := (orb n).2.2.2.2
  have hml (p : ι) (hp : p ∈ X) : Monotone (fun n => val (l n) p) :=
    monotone_nat_of_le_succ fun n => (orb n).2.1 p hp
  have hmu (p : ι) (hp : p ∈ X) : Antitone (fun n => val (u n) p) :=
    antitone_nat_of_succ_le fun n => (orb n).2.2.2.1 p hp
  let L : ι → ℝ := fun p => ⨆ n, val (l n) p
  let U : ι → ℝ := fun p => ⨅ n, val (u n) p
  have bdl (p : ι) (hp : p ∈ X) : BddAbove (range (fun n => val (l n) p)) :=
    ⟨val b p, forall_mem_range.mpr fun n => (htrans (pair n) (uu n)) p hp⟩
  have bdu (p : ι) (hp : p ∈ X) : BddBelow (range (fun n => val (u n) p)) :=
    ⟨val a p, forall_mem_range.mpr fun n => (htrans (ll n) (pair n)) p hp⟩
  have hL (p : ι) (hp : p ∈ X) : Tendsto (fun n => val (l n) p) atTop (𝓝 (L p)) :=
    tendsto_atTop_ciSup (hml p hp) (bdl p hp)
  have hU (p : ι) (hp : p ∈ X) : Tendsto (fun n => val (u n) p) atTop (𝓝 (U p)) :=
    tendsto_atTop_ciInf (hmu p hp) (bdu p hp)
  have lbox (p : ι) (hp : p ∈ X) : L p ∈ Icc (val a p) (val b p) :=
    ⟨(ll 0 p hp).trans (le_ciSup (bdl p hp) 0), ciSup_le fun n => (htrans (pair n) (uu n)) p hp⟩
  have ubox (p : ι) (hp : p ∈ X) : U p ∈ Icc (val a p) (val b p) :=
    ⟨le_ciInf fun n => (htrans (ll n) (pair n)) p hp, (ciInf_le (bdu p hp) 0).trans (uu 0 p hp)⟩
  obtain ⟨_, L', eL, sL⟩ := limit (fun n => l (n+1)) (fun n => N (l n)) L (fun p => G p (L p))
    (fun n => ⟨had (l n) (ll n) (htrans (pair n) (uu n)), by
      change Lin (N (l n)) (F^[n+1] a)
      rw [iterate_succ_apply' F n]
      exact step (ll n) (htrans (pair n) (uu n))⟩)
    (Or.inl fun p hp m n h => hml p hp (Nat.add_le_add_right h 1))
    (fun p hp => (hL p hp).comp (tendsto_add_atTop_nat 1))
    (fun p hp => ((hc p hp) _ (lbox p (hYX hp))).tendsto.comp <|
      tendsto_nhdsWithin_iff.mpr ⟨hL p (hYX hp), Eventually.of_forall fun n =>
        ⟨ll n p (hYX hp), (htrans (pair n) (uu n)) p (hYX hp)⟩⟩)
  obtain ⟨_, U', eU, sU⟩ := limit (fun n => u (n+1)) (fun n => N (u n)) U (fun p => G p (U p))
    (fun n => ⟨had (u n) (htrans (ll n) (pair n)) (uu n), by
      change Lin (N (u n)) (F^[n+1] b)
      rw [iterate_succ_apply' F n]
      exact step (htrans (ll n) (pair n)) (uu n)⟩)
    (Or.inr fun p hp m n h => hmu p hp (Nat.add_le_add_right h 1))
    (fun p hp => (hU p hp).comp (tendsto_add_atTop_nat 1))
    (fun p hp => ((hc p hp) _ (ubox p (hYX hp))).tendsto.comp <|
      tendsto_nhdsWithin_iff.mpr ⟨hU p (hYX hp), Eventually.of_forall fun n =>
        ⟨(htrans (ll n) (pair n)) p (hYX hp), uu n p (hYX hp)⟩⟩)
  refine ⟨L', U', by rwa [eL], by rwa [eU], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [eL]
    exact (lbox p hp).1
  · intro p hp
    rw [eL, eU]
    exact le_of_tendsto_of_tendsto' (hL p hp) (hU p hp) (fun n => pair n p hp)
  · intro p hp
    rw [eU]
    exact (ubox p hp).2
  · intro W hw hwa hwb
    have hlw (n : ℕ) : pointLE X val (l n) W := by
      induction n with
      | zero => exact hwa
      | succ n ih =>
        change pointLE X val (F^[n+1] a) W
        rw [iterate_succ_apply' F n]
        exact order (step (ll n) (htrans (pair n) (uu n))) hw (nord (ll n) hwb ih)
    have huw (n : ℕ) : pointLE X val W (u n) := by
      induction n with
      | zero => exact hwb
      | succ n ih =>
        change pointLE X val W (F^[n+1] b)
        rw [iterate_succ_apply' F n]
        exact order hw (step (htrans (ll n) (pair n)) (uu n)) (nord hwa (uu n) ih)
    exact ⟨fun p hp => by rw [eL]; exact ciSup_le fun n => hlw n p hp,
      fun p hp => by rw [eU]; exact le_ciInf fun n => huw n p hp⟩


/-- The shifted linear operator, with the original diffusion and drift. -/
def shiftedElliptic2D {S : Strip2D} (P : Elliptic2DProblem S.interior) (Λ : ℝ)
    (h : (ℝ × ℝ) → ℝ) : Elliptic2DProblem S.interior :=
  { P with reaction := fun _ _ z => Λ * z, source := fun x y => h (x,y) }

/-- The admissibility class is a class of linear right-hand sides. The closure field
only concerns the linear graph; it neither mentions the reaction nor presupposes a
nonlinear solution. Pointwise convergence of monotone sequences supplies boundedness. -/
structure LinearStripElliptic2DContract {S : Strip2D} (P : Elliptic2DProblem S.interior)
    (Bl Br : BoundaryOp2D) (Λ : ℝ) (Admissible : ((ℝ × ℝ) → ℝ) → Prop) : Prop where
  solveLinear : ∀ h, Admissible h → ∃ (u : ℝ → ℝ → ℝ) (U : StripEllipticJet2D S u),
    StripEllipticSolution (shiftedElliptic2D P Λ h) Bl Br U
  monotoneLimit : ∀ (seq : ℕ → Σ u : ℝ → ℝ → ℝ, StripEllipticJet2D S u)
      (rhs : ℕ → (ℝ × ℝ) → ℝ) (u h : (ℝ × ℝ) → ℝ),
    (∀ n, Admissible (rhs n) ∧ StripEllipticSolution (shiftedElliptic2D P Λ (rhs n)) Bl Br (seq n).2) →
    ((∀ p ∈ S.closed, Monotone (fun n => (seq n).1 p.1 p.2)) ∨
      (∀ p ∈ S.closed, Antitone (fun n => (seq n).1 p.1 p.2))) →
    (∀ p ∈ S.closed, Tendsto (fun n => (seq n).1 p.1 p.2) atTop (𝓝 (u p))) →
    (∀ p ∈ S.interior, Tendsto (fun n => rhs n p) atTop (𝓝 (h p))) →
    Admissible h ∧ ∃ U : StripEllipticJet2D S (fun x y => u (x,y)),
      StripEllipticSolution (shiftedElliptic2D P Λ h) Bl Br U

/-- Ordered classical sub- and supersolutions for the actual nonlinear residual. -/
structure StripEllipticBarriers {S : Strip2D} (P : Elliptic2DProblem S.interior) (Bl Br : BoundaryOp2D)
    {a b : ℝ → ℝ → ℝ} (A : StripEllipticJet2D S a) (B : StripEllipticJet2D S b) : Prop where
  ordered : ∀ x ∈ S.domX.closed, ∀ y, a x y ≤ b x y
  lowerInterior : ∀ x ∈ S.domX.interior, ∀ y, P.residualOn A.toInteriorJet2D x y ≤ 0
  upperInterior : ∀ x ∈ S.domX.interior, ∀ y, 0 ≤ P.residualOn B.toInteriorJet2D x y
  lowerLeft : ∀ y, Bl.evalMinus (a S.domX.a y) (A.ux S.domX.a y) y 0 ≤ 0
  upperLeft : ∀ y, 0 ≤ Bl.evalMinus (b S.domX.a y) (B.ux S.domX.a y) y 0
  lowerRight : ∀ y, Br.evalPlus (a S.domX.b y) (A.ux S.domX.b y) y 0 ≤ 0
  upperRight : ∀ y, 0 ≤ Br.evalPlus (b S.domX.b y) (B.ux S.domX.b y) y 0

private theorem shiftedElliptic_residual {S : Strip2D} (P : Elliptic2DProblem S.interior) (Λ : ℝ)
    {u : ℝ → ℝ → ℝ} (U : StripEllipticJet2D S u) (h : (ℝ × ℝ) → ℝ) (x y : ℝ) :
    (shiftedElliptic2D P Λ h).residualOn U.toInteriorJet2D x y =
      (shiftedElliptic2D P Λ (fun _ => 0)).residualOn U.toInteriorJet2D x y - h (x,y) := by
  simp [shiftedElliptic2D, Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual]

private theorem shiftedElliptic_original {S : Strip2D} (P : Elliptic2DProblem S.interior) (Λ : ℝ)
    {u : ℝ → ℝ → ℝ} (U : StripEllipticJet2D S u) (x y : ℝ) :
    (shiftedElliptic2D P Λ (fun _ => 0)).residualOn U.toInteriorJet2D x y -
      (P.source x y + (Λ * u x y - P.reaction x y (u x y))) = P.residualOn U.toInteriorJet2D x y := by
  simp only [shiftedElliptic2D, Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual]
  ring

private theorem elliptic_shifted_iff {S : Strip2D} {P : Elliptic2DProblem S.interior} {Λ : ℝ} {Bl Br : BoundaryOp2D}
    {u : ℝ → ℝ → ℝ} (U : StripEllipticJet2D S u) :
    StripEllipticSolution (shiftedElliptic2D P Λ (fun p => P.source p.1 p.2 +
      (Λ * u p.1 p.2 - P.reaction p.1 p.2 (u p.1 p.2)))) Bl Br U ↔ StripEllipticSolution P Bl Br U := by
  have he (x y : ℝ) := shiftedElliptic_original P Λ U x y
  constructor <;> intro H <;> refine ⟨?_, H.left, H.right⟩ <;> intro x hx y
  · have hh := H.residual x hx y
    rw [shiftedElliptic_residual] at hh
    exact (he x y).symm.trans hh
  · rw [shiftedElliptic_residual]
    exact (he x y).trans (H.residual x hx y)

/-- The extremal solutions are obtained by increasing and decreasing linear iterates.
Only comparison is used for order; the limit field is applied to the shifted sequences. -/
theorem strip_elliptic_monotone_iteration_extremal {S : Strip2D} (P : Elliptic2DProblem S.interior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {Λ : ℝ} (hΛ : 0 < Λ) {Admissible : ((ℝ × ℝ) → ℝ) → Prop}
    (C : LinearStripElliptic2DContract P Bl Br Λ Admissible)
    {a b : ℝ → ℝ → ℝ} {A : StripEllipticJet2D S a} {B : StripEllipticJet2D S b}
    (bar : StripEllipticBarriers P Bl Br A B)
    (had : ∀ {w : ℝ → ℝ → ℝ}, StripEllipticJet2D S w →
      (∀ x ∈ S.domX.closed, ∀ y, a x y ≤ w x y) → (∀ x ∈ S.domX.closed, ∀ y, w x y ≤ b x y) →
      Admissible (fun p => P.source p.1 p.2 + (Λ * w p.1 p.2 - P.reaction p.1 p.2 (w p.1 p.2))))
    (hm : ∀ x ∈ S.domX.interior, ∀ y, MonotoneOn (fun z => Λ * z - P.reaction x y z) (Icc (a x y) (b x y)))
    (hc : ∀ x ∈ S.domX.interior, ∀ y,
      ContinuousOn (fun z => Λ * z - P.reaction x y z) (Icc (a x y) (b x y))) :
    ∃ (u v : ℝ → ℝ → ℝ) (U : StripEllipticJet2D S u) (V : StripEllipticJet2D S v),
      StripEllipticSolution P Bl Br U ∧ StripEllipticSolution P Bl Br V ∧
      (∀ x ∈ S.domX.closed, ∀ y, a x y ≤ u x y ∧ u x y ≤ v x y ∧ v x y ≤ b x y) ∧
      ∀ {w : ℝ → ℝ → ℝ} {W : StripEllipticJet2D S w}, StripEllipticSolution P Bl Br W →
        (∀ x ∈ S.domX.closed, ∀ y, a x y ≤ w x y) → (∀ x ∈ S.domX.closed, ∀ y, w x y ≤ b x y) →
        ∀ x ∈ S.domX.closed, ∀ y, u x y ≤ w x y ∧ w x y ≤ v x y := by
  let E := Σ u : ℝ → ℝ → ℝ, StripEllipticJet2D S u
  let value := fun (U : E) (p : ℝ × ℝ) => U.1 p.1 p.2
  let G := fun (p : ℝ × ℝ) z => P.source p.1 p.2 + (Λ * z - P.reaction p.1 p.2 z)
  let Lin := fun h (U : E) => StripEllipticSolution (shiftedElliptic2D P Λ h) Bl Br U.2
  let Q := shiftedElliptic2D P Λ (fun _ => 0)
  have cm (x : ℝ) (_ : x ∈ S.domX.interior) (y : ℝ) {v u : ℝ} (h : v < u) :
      Q.reaction x y v < Q.reaction x y u := mul_lt_mul_of_pos_left h hΛ
  have lin {h : (ℝ × ℝ) → ℝ} {U : E} (H : Lin h U) (x : ℝ) (hx : x ∈ S.domX.interior) (y : ℝ) :
      Q.residualOn U.2.toInteriorJet2D x y = h (x,y) := by
    have H' := H.residual x hx y
    rw [shiftedElliptic_residual] at H'
    exact sub_eq_zero.mp H'
  have hsolve (h : (ℝ × ℝ) → ℝ) (hh : Admissible h) : ∃ U, Lin h U := by
    obtain ⟨w,W,hw⟩ := C.solveLinear h hh
    exact ⟨⟨w,W⟩, hw⟩
  have hlimit (seq : ℕ → E) (rhs : ℕ → (ℝ × ℝ) → ℝ) (u h : (ℝ × ℝ) → ℝ)
      (step : ∀ n, Admissible (rhs n) ∧ Lin (rhs n) (seq n))
      (mon : (∀ p ∈ S.closed, Monotone (fun n => value (seq n) p)) ∨
        (∀ p ∈ S.closed, Antitone (fun n => value (seq n) p)))
      (lu : ∀ p ∈ S.closed, Tendsto (fun n => value (seq n) p) atTop (𝓝 (u p)))
      (lh : ∀ p ∈ S.interior, Tendsto (fun n => rhs n p) atTop (𝓝 (h p))) :
      Admissible h ∧ ∃ U, value U = u ∧ Lin h U := by
    obtain ⟨hh,U,hU⟩ := C.monotoneLimit seq rhs u h step mon lu lh
    exact ⟨hh, ⟨⟨_, U⟩, rfl, hU⟩⟩
  have order {h g : (ℝ × ℝ) → ℝ} {U V : E} (hs : Lin h U) (ht : Lin g V)
      (ho : ∀ p ∈ S.interior, h p ≤ g p) : pointLE S.closed value U V := by
    have hcomp := strip_elliptic_comparison Q hl hr (U := U.2) (V := V.2)
      ⟨fun x hx y => by rw [lin hs x hx y, lin ht x hx y]; exact ho (x,y) ⟨hx,trivial⟩,
        fun y => ((hs.left y).trans (ht.left y).symm).le,
        fun y => ((hs.right y).trans (ht.right y).symm).le⟩ (fun x hx y h => cm x hx y h)
    exact fun p hp => hcomp p.1 hp.1 p.2
  have low (U : E) (hs : Lin (fun p => G p (value ⟨a,A⟩ p)) U) : pointLE S.closed value ⟨a,A⟩ U := by
    have H := strip_elliptic_comparison Q hl hr (U := A) (V := U.2)
      ⟨fun x hx y => by
          rw [lin hs x hx y]
          exact sub_nonpos.mp ((shiftedElliptic_original P Λ A x y).trans_le (bar.lowerInterior x hx y)),
        fun y => (bar.lowerLeft y).trans_eq (hs.left y).symm,
        fun y => (bar.lowerRight y).trans_eq (hs.right y).symm⟩ (fun x hx y h => cm x hx y h)
    exact fun p hp => H p.1 hp.1 p.2
  have high (U : E) (hs : Lin (fun p => G p (value ⟨b,B⟩ p)) U) : pointLE S.closed value U ⟨b,B⟩ := by
    have H := strip_elliptic_comparison Q hl hr (U := U.2) (V := B)
      ⟨fun x hx y => by
          rw [lin hs x hx y]
          exact sub_nonneg.mp ((bar.upperInterior x hx y).trans_eq (shiftedElliptic_original P Λ B x y).symm),
        fun y => (hs.left y).trans_le (bar.upperLeft y),
        fun y => (hs.right y).trans_le (bar.upperRight y)⟩ (fun x hx y h => cm x hx y h)
    exact fun p hp => H p.1 hp.1 p.2
  have hYX : S.interior ⊆ S.closed := fun _ hp => ⟨Ioo_subset_Icc_self hp.1,hp.2⟩
  obtain ⟨U, V, hu, hv, hl', hmid, hr', hext⟩ := graph_iteration hYX value Admissible Lin hsolve hlimit @order
    ⟨a,A⟩ ⟨b,B⟩ G (fun p hp => bar.ordered p.1 hp.1 p.2)
    (fun W low high => had W.2 (fun x hx y => low (x,y) ⟨hx,trivial⟩) (fun x hx y => high (x,y) ⟨hx,trivial⟩))
    low high (fun p hp _ hx _ hy h => add_le_add_right (hm p.1 hp.1 p.2 hx hy h) _)
    (fun p hp => continuousOn_const.add (hc p.1 hp.1 p.2))
  refine ⟨U.1, V.1, U.2, V.2, (elliptic_shifted_iff U.2).mp hu, (elliptic_shifted_iff V.2).mp hv,
    fun x hx y => ⟨hl' (x,y) ⟨hx,trivial⟩, hmid (x,y) ⟨hx,trivial⟩, hr' (x,y) ⟨hx,trivial⟩⟩, ?_⟩
  intro w W hw ha hb x hx y
  obtain ⟨han,hbn⟩ := hext ⟨w,W⟩ ((elliptic_shifted_iff W).mpr hw)
    (fun p hp => ha p.1 hp.1 p.2) (fun p hp => hb p.1 hp.1 p.2)
  exact ⟨han (x,y) ⟨hx,trivial⟩, hbn (x,y) ⟨hx,trivial⟩⟩

/-- The periodic shifted linear operator retains the time derivative, diffusion, and drift. -/
def shiftedParabolic2D {S : Strip2D} (P : Parabolic2DProblem S.interior) (Λ : ℝ)
    (h : (ℝ × ℝ × ℝ) → ℝ) : Parabolic2DProblem S.interior :=
  { P with reaction := fun _ _ _ z => Λ * z, source := fun x y t => h (x,y,t) }

/-- The admissibility class is a class of linear right-hand sides. The closure field
only concerns the linear graph; it neither mentions the reaction nor presupposes a
nonlinear solution. Pointwise convergence of monotone sequences supplies boundedness. -/
structure LinearStripParabolic2DContract {S : Strip2D} (P : Parabolic2DProblem S.interior)
    (Bl Br : BoundaryOp2D) (T Λ : ℝ) (Admissible : ((ℝ × ℝ × ℝ) → ℝ) → Prop) : Prop where
  solveLinear : ∀ h, Admissible h → ∃ (u : ℝ → ℝ → ℝ → ℝ) (U : StripParabolicPeriodicJet2D S T u),
    StripParabolicPeriodicSolution (shiftedParabolic2D P Λ h) Bl Br U
  monotoneLimit : ∀ (seq : ℕ → Σ u : ℝ → ℝ → ℝ → ℝ, StripParabolicPeriodicJet2D S T u)
      (rhs : ℕ → (ℝ × ℝ × ℝ) → ℝ) (u h : (ℝ × ℝ × ℝ) → ℝ),
    (∀ n, Admissible (rhs n) ∧ StripParabolicPeriodicSolution (shiftedParabolic2D P Λ (rhs n)) Bl Br (seq n).2) →
    ((∀ p ∈ (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))), Monotone (fun n => (seq n).1 p.1 p.2.1 p.2.2)) ∨
      (∀ p ∈ (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))), Antitone (fun n => (seq n).1 p.1 p.2.1 p.2.2))) →
    (∀ p ∈ (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))), Tendsto (fun n => (seq n).1 p.1 p.2.1 p.2.2) atTop (𝓝 (u p))) →
    (∀ p ∈ (S.domX.interior ×ˢ (univ : Set (ℝ × ℝ))), Tendsto (fun n => rhs n p) atTop (𝓝 (h p))) →
    Admissible h ∧ ∃ U : StripParabolicPeriodicJet2D S T (fun x y t => u (x,y,t)),
      StripParabolicPeriodicSolution (shiftedParabolic2D P Λ h) Bl Br U

/-- Ordered classical sub- and supersolutions for the actual nonlinear residual. -/
structure StripParabolicBarriers {S : Strip2D} (P : Parabolic2DProblem S.interior) (Bl Br : BoundaryOp2D)
    {T : ℝ} {a b : ℝ → ℝ → ℝ → ℝ} (A : StripParabolicPeriodicJet2D S T a) (B : StripParabolicPeriodicJet2D S T b) : Prop where
  ordered : ∀ x ∈ S.domX.closed, ∀ y t, a x y t ≤ b x y t
  lowerInterior : ∀ x ∈ S.domX.interior, ∀ y t, P.residualOn (A.space t).toInteriorJet2D x y t (A.ut x y t) ≤ 0
  upperInterior : ∀ x ∈ S.domX.interior, ∀ y t, 0 ≤ P.residualOn (B.space t).toInteriorJet2D x y t (B.ut x y t)
  lowerLeft : ∀ y t, Bl.evalMinus (a S.domX.a y t) ((A.space t).ux S.domX.a y) y t ≤ 0
  upperLeft : ∀ y t, 0 ≤ Bl.evalMinus (b S.domX.a y t) ((B.space t).ux S.domX.a y) y t
  lowerRight : ∀ y t, Br.evalPlus (a S.domX.b y t) ((A.space t).ux S.domX.b y) y t ≤ 0
  upperRight : ∀ y t, 0 ≤ Br.evalPlus (b S.domX.b y t) ((B.space t).ux S.domX.b y) y t

private theorem shiftedParabolic_residual {S : Strip2D} (P : Parabolic2DProblem S.interior) (Λ : ℝ)
    {T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} (U : StripParabolicPeriodicJet2D S T u) (h : (ℝ × ℝ × ℝ) → ℝ) (x y t : ℝ) :
    (shiftedParabolic2D P Λ h).residualOn (U.space t).toInteriorJet2D x y t (U.ut x y t) =
      (shiftedParabolic2D P Λ (fun _ => 0)).residualOn (U.space t).toInteriorJet2D x y t (U.ut x y t) - h (x,y,t) := by
  simp [shiftedParabolic2D, Parabolic2DProblem.residualOn, Parabolic2DProblem.parabolicResidual]

private theorem shiftedParabolic_original {S : Strip2D} (P : Parabolic2DProblem S.interior) (Λ : ℝ)
    {T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} (U : StripParabolicPeriodicJet2D S T u) (x y t : ℝ) :
    (shiftedParabolic2D P Λ (fun _ => 0)).residualOn (U.space t).toInteriorJet2D x y t (U.ut x y t) -
      (P.source x y t + (Λ * u x y t - P.reaction x y t (u x y t))) = P.residualOn (U.space t).toInteriorJet2D x y t (U.ut x y t) := by
  simp only [shiftedParabolic2D, Parabolic2DProblem.residualOn, Parabolic2DProblem.parabolicResidual]
  ring

private theorem parabolic_shifted_iff {S : Strip2D} {P : Parabolic2DProblem S.interior} {Λ : ℝ} {Bl Br : BoundaryOp2D}
    {T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} (U : StripParabolicPeriodicJet2D S T u) :
    StripParabolicPeriodicSolution (shiftedParabolic2D P Λ (fun p => P.source p.1 p.2.1 p.2.2 +
      (Λ * u p.1 p.2.1 p.2.2 - P.reaction p.1 p.2.1 p.2.2 (u p.1 p.2.1 p.2.2)))) Bl Br U ↔ StripParabolicPeriodicSolution P Bl Br U := by
  have he (x y t : ℝ) := shiftedParabolic_original P Λ U x y t
  constructor <;> intro H <;> refine ⟨?_, H.left, H.right⟩ <;> intro x hx y t
  · have hh := H.residual x hx y t
    rw [shiftedParabolic_residual] at hh
    exact (he x y t).symm.trans hh
  · rw [shiftedParabolic_residual]
    exact (he x y t).trans (H.residual x hx y t)

/-- The extremal solutions are obtained by increasing and decreasing linear iterates.
Only comparison is used for order; the limit field is applied to the shifted sequences. -/
theorem strip_parabolic_monotone_iteration_extremal {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {T : ℝ} (hT : 0 < T) {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {Λ : ℝ} (hΛ : 0 < Λ) {Admissible : ((ℝ × ℝ × ℝ) → ℝ) → Prop}
    (C : LinearStripParabolic2DContract P Bl Br T Λ Admissible)
    {a b : ℝ → ℝ → ℝ → ℝ} {A : StripParabolicPeriodicJet2D S T a} {B : StripParabolicPeriodicJet2D S T b}
    (bar : StripParabolicBarriers P Bl Br A B)
    (had : ∀ {w : ℝ → ℝ → ℝ → ℝ}, StripParabolicPeriodicJet2D S T w →
      (∀ x ∈ S.domX.closed, ∀ y t, a x y t ≤ w x y t) → (∀ x ∈ S.domX.closed, ∀ y t, w x y t ≤ b x y t) →
      Admissible (fun p => P.source p.1 p.2.1 p.2.2 + (Λ * w p.1 p.2.1 p.2.2 - P.reaction p.1 p.2.1 p.2.2 (w p.1 p.2.1 p.2.2))))
    (hm : ∀ x ∈ S.domX.interior, ∀ y t, MonotoneOn (fun z => Λ * z - P.reaction x y t z) (Icc (a x y t) (b x y t)))
    (hc : ∀ x ∈ S.domX.interior, ∀ y t,
      ContinuousOn (fun z => Λ * z - P.reaction x y t z) (Icc (a x y t) (b x y t))) :
    ∃ (u v : ℝ → ℝ → ℝ → ℝ) (U : StripParabolicPeriodicJet2D S T u) (V : StripParabolicPeriodicJet2D S T v),
      StripParabolicPeriodicSolution P Bl Br U ∧ StripParabolicPeriodicSolution P Bl Br V ∧
      (∀ x ∈ S.domX.closed, ∀ y t, a x y t ≤ u x y t ∧ u x y t ≤ v x y t ∧ v x y t ≤ b x y t) ∧
      ∀ {w : ℝ → ℝ → ℝ → ℝ} {W : StripParabolicPeriodicJet2D S T w}, StripParabolicPeriodicSolution P Bl Br W →
        (∀ x ∈ S.domX.closed, ∀ y t, a x y t ≤ w x y t) → (∀ x ∈ S.domX.closed, ∀ y t, w x y t ≤ b x y t) →
        ∀ x ∈ S.domX.closed, ∀ y t, u x y t ≤ w x y t ∧ w x y t ≤ v x y t := by
  let E := Σ u : ℝ → ℝ → ℝ → ℝ, StripParabolicPeriodicJet2D S T u
  let value := fun (U : E) (p : ℝ × ℝ × ℝ) => U.1 p.1 p.2.1 p.2.2
  let G := fun (p : ℝ × ℝ × ℝ) z => P.source p.1 p.2.1 p.2.2 + (Λ * z - P.reaction p.1 p.2.1 p.2.2 z)
  let Lin := fun h (U : E) => StripParabolicPeriodicSolution (shiftedParabolic2D P Λ h) Bl Br U.2
  let Q := shiftedParabolic2D P Λ (fun _ => 0)
  have cm (x : ℝ) (_ : x ∈ S.domX.interior) (y t : ℝ) {v u : ℝ} (h : v < u) :
      Q.reaction x y t v < Q.reaction x y t u := mul_lt_mul_of_pos_left h hΛ
  have lin {h : (ℝ × ℝ × ℝ) → ℝ} {U : E} (H : Lin h U) (x : ℝ) (hx : x ∈ S.domX.interior) (y t : ℝ) :
      Q.residualOn (U.2.space t).toInteriorJet2D x y t (U.2.ut x y t) = h (x,y,t) := by
    have H' := H.residual x hx y t
    rw [shiftedParabolic_residual] at H'
    exact sub_eq_zero.mp H'
  have hsolve (h : (ℝ × ℝ × ℝ) → ℝ) (hh : Admissible h) : ∃ U, Lin h U := by
    obtain ⟨w,W,hw⟩ := C.solveLinear h hh
    exact ⟨⟨w,W⟩, hw⟩
  have hlimit (seq : ℕ → E) (rhs : ℕ → (ℝ × ℝ × ℝ) → ℝ) (u h : (ℝ × ℝ × ℝ) → ℝ)
      (step : ∀ n, Admissible (rhs n) ∧ Lin (rhs n) (seq n))
      (mon : (∀ p ∈ (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))), Monotone (fun n => value (seq n) p)) ∨
        (∀ p ∈ (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))), Antitone (fun n => value (seq n) p)))
      (lu : ∀ p ∈ (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))), Tendsto (fun n => value (seq n) p) atTop (𝓝 (u p)))
      (lh : ∀ p ∈ (S.domX.interior ×ˢ (univ : Set (ℝ × ℝ))), Tendsto (fun n => rhs n p) atTop (𝓝 (h p))) :
      Admissible h ∧ ∃ U, value U = u ∧ Lin h U := by
    obtain ⟨hh,U,hU⟩ := C.monotoneLimit seq rhs u h step mon lu lh
    exact ⟨hh, ⟨⟨_, U⟩, rfl, hU⟩⟩
  have order {h g : (ℝ × ℝ × ℝ) → ℝ} {U V : E} (hs : Lin h U) (ht : Lin g V)
      (ho : ∀ p ∈ (S.domX.interior ×ˢ (univ : Set (ℝ × ℝ))), h p ≤ g p) : pointLE (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))) value U V := by
    have hcomp := strip_parabolic_periodic_comparison Q hT hl hr (U := U.2) (V := V.2)
      ⟨fun x hx y t => by rw [lin hs x hx y t, lin ht x hx y t]; exact ho (x,y,t) ⟨hx,trivial⟩,
        fun y t => ((hs.left y t).trans (ht.left y t).symm).le,
        fun y t => ((hs.right y t).trans (ht.right y t).symm).le⟩ (fun x hx y t h => cm x hx y t h)
    exact fun p hp => hcomp p.1 hp.1 p.2.1 p.2.2
  have low (U : E) (hs : Lin (fun p => G p (value ⟨a,A⟩ p)) U) : pointLE (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))) value ⟨a,A⟩ U := by
    have H := strip_parabolic_periodic_comparison Q hT hl hr (U := A) (V := U.2)
      ⟨fun x hx y t => by
          rw [lin hs x hx y t]
          exact sub_nonpos.mp ((shiftedParabolic_original P Λ A x y t).trans_le (bar.lowerInterior x hx y t)),
        fun y t => (bar.lowerLeft y t).trans_eq (hs.left y t).symm,
        fun y t => (bar.lowerRight y t).trans_eq (hs.right y t).symm⟩ (fun x hx y t h => cm x hx y t h)
    exact fun p hp => H p.1 hp.1 p.2.1 p.2.2
  have high (U : E) (hs : Lin (fun p => G p (value ⟨b,B⟩ p)) U) : pointLE (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))) value U ⟨b,B⟩ := by
    have H := strip_parabolic_periodic_comparison Q hT hl hr (U := U.2) (V := B)
      ⟨fun x hx y t => by
          rw [lin hs x hx y t]
          exact sub_nonneg.mp ((bar.upperInterior x hx y t).trans_eq (shiftedParabolic_original P Λ B x y t).symm),
        fun y t => (hs.left y t).trans_le (bar.upperLeft y t),
        fun y t => (hs.right y t).trans_le (bar.upperRight y t)⟩ (fun x hx y t h => cm x hx y t h)
    exact fun p hp => H p.1 hp.1 p.2.1 p.2.2
  have hYX : (S.domX.interior ×ˢ (univ : Set (ℝ × ℝ))) ⊆ (S.domX.closed ×ˢ (univ : Set (ℝ × ℝ))) := fun _ hp => ⟨Ioo_subset_Icc_self hp.1,hp.2⟩
  obtain ⟨U, V, hu, hv, hl', hmid, hr', hext⟩ := graph_iteration hYX value Admissible Lin hsolve hlimit @order
    ⟨a,A⟩ ⟨b,B⟩ G (fun p hp => bar.ordered p.1 hp.1 p.2.1 p.2.2)
    (fun W low high => had W.2 (fun x hx y t => low (x,y,t) ⟨hx,trivial⟩) (fun x hx y t => high (x,y,t) ⟨hx,trivial⟩))
    low high (fun p hp _ hx _ hy h => add_le_add_right (hm p.1 hp.1 p.2.1 p.2.2 hx hy h) _)
    (fun p hp => continuousOn_const.add (hc p.1 hp.1 p.2.1 p.2.2))
  refine ⟨U.1, V.1, U.2, V.2, (parabolic_shifted_iff U.2).mp hu, (parabolic_shifted_iff V.2).mp hv,
    fun x hx y t => ⟨hl' (x,y,t) ⟨hx,trivial⟩, hmid (x,y,t) ⟨hx,trivial⟩, hr' (x,y,t) ⟨hx,trivial⟩⟩, ?_⟩
  intro w W hw ha hb x hx y t
  obtain ⟨han,hbn⟩ := hext ⟨w,W⟩ ((parabolic_shifted_iff W).mpr hw)
    (fun p hp => ha p.1 hp.1 p.2.1 p.2.2) (fun p hp => hb p.1 hp.1 p.2.1 p.2.2)
  exact ⟨han (x,y,t) ⟨hx,trivial⟩, hbn (x,y,t) ⟨hx,trivial⟩⟩

/-! ## Unique-solution targets and honest dispatch -/

def StripEllipticExistsUnique {S : Strip2D} (P : Elliptic2DProblem S.interior) (Bl Br : BoundaryOp2D) : Prop :=
  ∃ (u : ℝ → ℝ → ℝ) (U : StripEllipticJet2D S u), StripEllipticSolution P Bl Br U ∧
    ∀ {v : ℝ → ℝ → ℝ} {V : StripEllipticJet2D S v}, StripEllipticSolution P Bl Br V →
      ∀ x ∈ S.domX.closed, ∀ y, v x y = u x y

def StripParabolicPeriodicExistsUnique {S : Strip2D} (P : Parabolic2DProblem S.interior) (Bl Br : BoundaryOp2D)
    (T : ℝ) : Prop :=
  ∃ (u : ℝ → ℝ → ℝ → ℝ) (U : StripParabolicPeriodicJet2D S T u), StripParabolicPeriodicSolution P Bl Br U ∧
    ∀ {v : ℝ → ℝ → ℝ → ℝ} {V : StripParabolicPeriodicJet2D S T v}, StripParabolicPeriodicSolution P Bl Br V →
      ∀ x ∈ S.domX.closed, ∀ y t, v x y t = u x y t

structure StripEllipticIterationInput {S : Strip2D} (P : Elliptic2DProblem S.interior) (Bl Br : BoundaryOp2D) where
  hl : Bl.IsStrictRobinOrDirichlet
  hr : Br.IsStrictRobinOrDirichlet
  shift : ℝ
  shift_pos : 0 < shift
  admissible : ((ℝ × ℝ) → ℝ) → Prop
  linear : LinearStripElliptic2DContract P Bl Br shift admissible
  a : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ
  lowerJet : StripEllipticJet2D S a
  upperJet : StripEllipticJet2D S b
  barriers : StripEllipticBarriers P Bl Br lowerJet upperJet
  compatible : ∀ {w : ℝ → ℝ → ℝ}, StripEllipticJet2D S w →
    (∀ x ∈ S.domX.closed, ∀ y, a x y ≤ w x y) → (∀ x ∈ S.domX.closed, ∀ y, w x y ≤ b x y) →
    admissible (fun p => P.source p.1 p.2 + (shift * w p.1 p.2 - P.reaction p.1 p.2 (w p.1 p.2)))
  monotoneShift : ∀ x ∈ S.domX.interior, ∀ y,
    MonotoneOn (fun z => shift * z - P.reaction x y z) (Icc (a x y) (b x y))
  strictReaction : ∀ x ∈ S.domX.interior, ∀ y, StrictMono (P.reaction x y)

theorem strip_elliptic_exists_unique_of_contract {S : Strip2D} {P : Elliptic2DProblem S.interior} {Bl Br : BoundaryOp2D}
    (I : StripEllipticIterationInput P Bl Br) : StripEllipticExistsUnique P Bl Br := by
  obtain ⟨u, _, U, _, hu, _, _, _⟩ := strip_elliptic_monotone_iteration_extremal P I.hl I.hr I.shift_pos
    I.linear I.barriers I.compatible I.monotoneShift (fun x hx y => by
      simpa only [zero_add] using le_shift_solution_continuous (c := 0) (I.monotoneShift x hx y)
        (I.strictReaction x hx y).monotone)
  exact ⟨u, U, hu, fun hv => elliptic_solution_unique I.hl I.hr I.strictReaction hv hu⟩

structure StripParabolicIterationInput {S : Strip2D} (P : Parabolic2DProblem S.interior) (Bl Br : BoundaryOp2D) (T : ℝ) where
  time_pos : 0 < T
  hl : Bl.IsStrictRobinOrDirichlet
  hr : Br.IsStrictRobinOrDirichlet
  shift : ℝ
  shift_pos : 0 < shift
  admissible : ((ℝ × ℝ × ℝ) → ℝ) → Prop
  linear : LinearStripParabolic2DContract P Bl Br T shift admissible
  a : ℝ → ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ → ℝ
  lowerJet : StripParabolicPeriodicJet2D S T a
  upperJet : StripParabolicPeriodicJet2D S T b
  barriers : StripParabolicBarriers P Bl Br lowerJet upperJet
  compatible : ∀ {w : ℝ → ℝ → ℝ → ℝ}, StripParabolicPeriodicJet2D S T w →
    (∀ x ∈ S.domX.closed, ∀ y t, a x y t ≤ w x y t) → (∀ x ∈ S.domX.closed, ∀ y t, w x y t ≤ b x y t) →
    admissible (fun p => P.source p.1 p.2.1 p.2.2 + (shift * w p.1 p.2.1 p.2.2 -
      P.reaction p.1 p.2.1 p.2.2 (w p.1 p.2.1 p.2.2)))
  monotoneShift : ∀ x ∈ S.domX.interior, ∀ y t,
    MonotoneOn (fun z => shift * z - P.reaction x y t z) (Icc (a x y t) (b x y t))
  strictReaction : ∀ x ∈ S.domX.interior, ∀ y t, StrictMono (P.reaction x y t)

theorem strip_parabolic_periodic_exists_unique_of_contract {S : Strip2D} {P : Parabolic2DProblem S.interior}
    {Bl Br : BoundaryOp2D} {T : ℝ} (I : StripParabolicIterationInput P Bl Br T) :
    StripParabolicPeriodicExistsUnique P Bl Br T := by
  obtain ⟨u, _, U, _, hu, _, _, _⟩ := strip_parabolic_monotone_iteration_extremal P I.time_pos I.hl I.hr I.shift_pos
    I.linear I.barriers I.compatible I.monotoneShift (fun x hx y t => by
      simpa only [zero_add] using le_shift_solution_continuous (c := 0) (I.monotoneShift x hx y t)
        (I.strictReaction x hx y t).monotone)
  exact ⟨u, U, hu, fun hv => periodic_solution_unique I.time_pos I.hl I.hr I.strictReaction hv hu⟩

/-- The nonzero data point lies on the actual PDE or boundary test set. -/
def SeparableEllipticData2D.Nonzero (d : SeparableEllipticData2D) (S : Strip2D) : Prop :=
  (∃ x ∈ S.domX.interior, ∃ y, d.source S x y ≠ 0) ∨
    (∃ y, d.leftValue S y ≠ 0) ∨ (∃ y, d.rightValue S y ≠ 0)

/-- Nonhomogeneous data force the explicit solution to be nonzero somewhere on the strip. -/
theorem separableStripEllipticSolve_nonzero (S : Strip2D) {ν₁ ν₂ lam : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (d : SeparableEllipticData2D)
    (hc : ∀ k ∈ d.modes, ∀ e, ContinuousOn (d.forcing k e) S.domX.closed) (hn : d.Nonzero S) :
    ∃ x ∈ S.domX.closed, ∃ y, separableStripEllipticSolve S ν₁ ν₂ lam d x y ≠ 0 := by
  let u := separableStripEllipticSolve S ν₁ ν₂ lam d
  obtain ⟨⟨U, hU⟩, _⟩ := separable_strip_elliptic_linear_exists_unique S hν₁ hν₂ hlam d hc
  change ∃ x ∈ S.domX.closed, ∃ y, u x y ≠ 0
  by_contra! hz
  rcases hn with ⟨x, hx, y, hxy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
  · have ux0 (z : ℝ) (hz' : z ∈ S.domX.interior) : U.ux z y = 0 := by
      have hn' : ∀ᶠ q in 𝓝 z, q ∈ S.domX.interior := Ioo_mem_nhds hz'.1 hz'.2
      have he : (fun q => u q y) =ᶠ[𝓝 z] (fun _ => 0) := hn'.mono
        fun q hq => hz q (Ioo_subset_Icc_self hq) y
      exact (U.dx z y ⟨hz',trivial⟩).unique ((hasDerivAt_const z 0).congr_of_eventuallyEq he)
    have uy0 (z : ℝ) : U.uy x z = 0 :=
      (U.dy x z ⟨hx,trivial⟩).unique ((hasDerivAt_const z 0).congr_of_eventuallyEq
        (Eventually.of_forall fun q => hz x (Ioo_subset_Icc_self hx) q))
    have hn' : ∀ᶠ q in 𝓝 x, q ∈ S.domX.interior := Ioo_mem_nhds hx.1 hx.2
    have uxx0 : U.uxx x y = 0 :=
      (U.dxx x y ⟨hx,trivial⟩).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq (hn'.mono ux0))
    have uyy0 : U.uyy x y = 0 :=
      (U.dyy x y ⟨hx,trivial⟩).unique ((hasDerivAt_const y 0).congr_of_eventuallyEq
        (Eventually.of_forall uy0))
    have he := hU.residual x hx y
    apply hxy
    change -ν₁ * U.uxx x y - ν₂ * U.uyy x y + 0 * U.ux x y + 0 * U.uy x y + lam * u x y - d.source S x y = 0 at he
    simpa [uxx0, uyy0, hz x (Ioo_subset_Icc_self hx) y] using he
  · have he := hU.left y
    rw [dirichlet_minus] at he
    exact hy ((sub_eq_zero.mp he).symm.trans (hz _ ⟨le_rfl,S.domX.hab.le⟩ y))
  · have he := hU.right y
    rw [dirichlet_plus] at he
    exact hy ((sub_eq_zero.mp he).symm.trans (hz _ ⟨S.domX.hab.le,le_rfl⟩ y))

def SeparableEllipticUniqueTarget (S : Strip2D) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (lam : ℝ) (d : SeparableEllipticData2D) : Prop :=
  StripEllipticExistsUnique (constantElliptic S hν₁ hν₂ lam (d.source S))
    (BoundaryOp2D.dirichlet (fun y _ => d.leftValue S y)) (BoundaryOp2D.dirichlet (fun y _ => d.rightValue S y))

def SeparableParabolicUniqueTarget (S : Strip2D) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (lam T : ℝ) (d : SeparableParabolicData2D) : Prop :=
  StripParabolicPeriodicExistsUnique (constantParabolic S hν₁ hν₂ lam (d.source S))
    (BoundaryOp2D.dirichlet (fun _ _ => 0)) (BoundaryOp2D.dirichlet (fun _ _ => 0)) T

def SeparableEllipticNonzeroTarget (S : Strip2D) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (lam : ℝ) (d : SeparableEllipticData2D) : Prop :=
  SeparableEllipticUniqueTarget S hν₁ hν₂ lam d ∧
    ∃ x ∈ S.domX.closed, ∃ y, separableStripEllipticSolve S ν₁ ν₂ lam d x y ≠ 0

def dispatch_separable_strip_elliptic (S : Strip2D) {ν₁ ν₂ lam : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (d : SeparableEllipticData2D)
    (hc : ∀ k ∈ d.modes, ∀ e, ContinuousOn (d.forcing k e) S.domX.closed) :
    Honest2DDispatch (SeparableEllipticUniqueTarget S hν₁ hν₂ lam d) := by
  refine honestCertified ?_ .explicitSeparableWitnessInstantiated (by intro h; cases h)
  obtain ⟨⟨U,hU⟩, huni⟩ := separable_strip_elliptic_linear_exists_unique S hν₁ hν₂ hlam d hc
  exact ⟨_, U, hU, huni⟩

def dispatch_separable_strip_elliptic_nonzero (S : Strip2D) {ν₁ ν₂ lam : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (d : SeparableEllipticData2D)
    (hc : ∀ k ∈ d.modes, ∀ e, ContinuousOn (d.forcing k e) S.domX.closed) (hn : d.Nonzero S) :
    Honest2DDispatch (SeparableEllipticNonzeroTarget S hν₁ hν₂ lam d) := by
  refine honestCertified ?_ .nonZeroInhomogeneousConsumerDrained (by intro h; cases h)
  obtain ⟨⟨U,hU⟩, huni⟩ := separable_strip_elliptic_linear_exists_unique S hν₁ hν₂ hlam d hc
  exact ⟨⟨_, U, hU, huni⟩, separableStripEllipticSolve_nonzero S hν₁ hν₂ hlam d hc hn⟩

def dispatch_separable_strip_parabolic (S : Strip2D) {ν₁ ν₂ lam T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (hT : 0 < T) (d : SeparableParabolicData2D)
    (hc : ∀ i ∈ d.modes, Continuous (d.forcing i)) (hp : ∀ i ∈ d.modes, Periodic (d.forcing i) T) :
    Honest2DDispatch (SeparableParabolicUniqueTarget S hν₁ hν₂ lam T d) := by
  refine honestCertified ?_ .explicitSeparableWitnessInstantiated (by intro h; cases h)
  obtain ⟨⟨U,hU⟩, huni⟩ := separable_strip_parabolic_periodic_exists_unique S hν₁ hν₂ hlam hT d hc hp
  exact ⟨_, U, hU, huni⟩

/-- Requests encode actual input data, never a proof of the existence target. -/
inductive ExistenceRequest2D : Prop → Type where
  | separableElliptic (S : Strip2D) {ν₁ ν₂ lam : ℝ}
      (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (d : SeparableEllipticData2D)
      (hc : ∀ k ∈ d.modes, ∀ e, ContinuousOn (d.forcing k e) S.domX.closed) :
      ExistenceRequest2D (SeparableEllipticUniqueTarget S hν₁ hν₂ lam d)
  | separableEllipticNonzero (S : Strip2D) {ν₁ ν₂ lam : ℝ}
      (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (d : SeparableEllipticData2D)
      (hc : ∀ k ∈ d.modes, ∀ e, ContinuousOn (d.forcing k e) S.domX.closed) (hn : d.Nonzero S) :
      ExistenceRequest2D (SeparableEllipticNonzeroTarget S hν₁ hν₂ lam d)
  | separableParabolic (S : Strip2D) {ν₁ ν₂ lam T : ℝ}
      (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (hT : 0 < T) (d : SeparableParabolicData2D)
      (hc : ∀ i ∈ d.modes, Continuous (d.forcing i)) (hp : ∀ i ∈ d.modes, Periodic (d.forcing i) T) :
      ExistenceRequest2D (SeparableParabolicUniqueTarget S hν₁ hν₂ lam T d)
  | contractElliptic {S : Strip2D} {P : Elliptic2DProblem S.interior} {Bl Br : BoundaryOp2D}
      (I : StripEllipticIterationInput P Bl Br) : ExistenceRequest2D (StripEllipticExistsUnique P Bl Br)
  | contractParabolic {S : Strip2D} {P : Parabolic2DProblem S.interior} {Bl Br : BoundaryOp2D} {T : ℝ}
      (I : StripParabolicIterationInput P Bl Br T) : ExistenceRequest2D (StripParabolicPeriodicExistsUnique P Bl Br T)
  | generalCurve (Target : Prop) : ExistenceRequest2D Target

def dispatch_2d_existence {Target : Prop} (req : ExistenceRequest2D Target) : Honest2DDispatch Target :=
  match req with
  | .separableElliptic S hν₁ hν₂ hlam d hc => dispatch_separable_strip_elliptic S hν₁ hν₂ hlam d hc
  | .separableEllipticNonzero S hν₁ hν₂ hlam d hc hn => dispatch_separable_strip_elliptic_nonzero S hν₁ hν₂ hlam d hc hn
  | .separableParabolic S hν₁ hν₂ hlam hT d hc hp => dispatch_separable_strip_parabolic S hν₁ hν₂ hlam hT d hc hp
  | .contractElliptic I => honestCertified (strip_elliptic_exists_unique_of_contract I)
      .conditionalImplicationProved (by intro h; cases h)
  | .contractParabolic I => honestCertified (strip_parabolic_periodic_exists_unique_of_contract I)
      .conditionalImplicationProved (by intro h; cases h)
  | .generalCurve Target => honestGeneralCurveMissing Target

theorem dispatch_2d_existence_generalCurve_spec (Target : Prop) :
    let d := dispatch_2d_existence (.generalCurve Target)
    d.tag = .generalCurveNotConstructed ∧ d.outcome.isMissing ∧ ¬ d.outcome.isCertified ∧ ¬ d.outcome.isNoSolution :=
  ⟨rfl, rfl, Bool.noConfusion, Bool.noConfusion⟩


end
end M6a2D
