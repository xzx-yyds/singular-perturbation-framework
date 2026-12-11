/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework

set_option autoImplicit false

open M7a1D M6a2D M7Full M8aRobinQL M8bCoupledRoots M6bSpecCtrl Set Function
open scoped Interval

namespace FrameworkRouting

noncomputable section

abbrev per : ℝ := 2 * Real.pi
theorem per_pos : 0 < per := by positivity

private def mkPeriodJet {D : Domain1D} {T : ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (hp : ∀ x, Periodic (u x) T) (hc : Continuous (uncurry u))
    (hx : ∀ x t, HasDerivAt (fun y => u y t) (ux x t) x)
    (hxx : ∀ x t, HasDerivAt (fun y => ux y t) (uxx x t) x)
    (ht : ∀ x t, HasDerivAt (u x) (ut x t) t) : WeakParabolicPeriodicOn D T u where
  periodic x _ := hp x
  continuous := hc.continuousOn
  space t := ⟨fun x => ux x t, fun x => uxx x t, fun x _ => ⟨hx x t, hxx x t⟩,
    (hx D.a t).hasDerivWithinAt, (hx D.b t).hasDerivWithinAt⟩
  ut := ut
  time x _ t := ht x t

private def constPeriodic (D : Domain1D) (T c : ℝ) :
    WeakParabolicPeriodicOn D T (fun _ _ => c) :=
  mkPeriodJet (ux := 0) (uxx := 0) (ut := 0) (fun _ _ => rfl) continuous_const
    (fun x _ => hasDerivAt_const x c) (fun x _ => hasDerivAt_const x 0)
    (fun _ t => hasDerivAt_const t c)

private theorem cubicSampling {P : Parabolic1DProblem} {lo hi : ℝ → ℝ → ℝ}
    (h : P.reaction = fun _ _ z => z + z^3) (M : ℝ)
    (hb : ∀ x ∈ P.dom.closed, ∀ t, lo x t ∈ Icc (-M) M ∧ hi x t ∈ Icc (-M) M) :
    PeriodicDirichletSampling P lo hi := by
  refine ⟨M, 1, 1 + 3 * (M+1/2)^2, by norm_num, hb, ?_⟩
  rw [h]
  intro x _ t z hz
  have hz' := abs_le.mpr hz
  refine ⟨1 + 3*z^2, ⟨by nlinarith only [sq_nonneg z], ?_⟩, ?_⟩
  · have hs := pow_le_pow_left₀ (abs_nonneg z) hz' 2
    rw [sq_abs] at hs
    linarith
  · have H := (hasDerivAt_id z).add ((hasDerivAt_id z).pow 3)
    change HasDerivAt (fun y => y + y^3) (1 + 3*z^(3-1)*1) z at H
    convert H using 1; ring
def robin13 : Parabolic1DProblem where
  dom := ⟨1, 3, by norm_num⟩
  timeMode := .periodic per per_pos
  eps := 1
  heps := by norm_num
  nu := 1
  hnu := by norm_num
  drift := 0
  reaction := fun _ _ z => z + z^3
  source := fun _ => Real.sin
  bcLeft := ⟨1, 1, 0⟩
  bcRight := ⟨1, 1, 0⟩

private def robinUnitRequest : M8aRequest.{0,0} .existence1D
    (PeriodicDirichletExistence robin13 per (fun _ _ => -1) (fun _ _ => 1)) := by
  apply M8aRequest.periodicPositiveRobinViaUnit ⟨per_pos, rfl⟩
  · change ((0 : ℝ) < 1 ∧ 0 ≤ 1/(3-1)) ∧ ((0 : ℝ) < 1 ∧ 0 ≤ 1/(3-1))
    norm_num
  · change (0 : ℝ) < 1 - (1/(3-1)) * ((0/(3-1))/(2*(1/(3-1)^2))) ∧
      (0 : ℝ) < 1 + (1/(3-1)) * ((0/(3-1))/(2*(1/(3-1)^2)))
    norm_num
  · refine ⟨⟨?_, ?_, contDiff_const, contDiff_const, fun _ => rfl, fun _ => rfl⟩,
      ?_, ?_, ?_⟩
    · change ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => p.2 + p.2^3 - Real.sin p.1.2)
      fun_prop
    · intro x z t
      change z + z^3 - Real.sin (t + per) = z + z^3 - Real.sin t
      rw [Real.sin_periodic t]
    · change ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ) / (3 - 1))
      exact contDiff_const
    · refine ⟨constPeriodic _ _ (-1), constPeriodic _ _ 1, ?_, ?_, ?_, ?_⟩
      · intro x _ t
        change 0 - (1 / (3 - 1)^2) * 0 + (0 / (3-1)) * 0 + ((-1) + (-1)^3) - Real.sin t ≤ 0
        linarith [Real.neg_one_le_sin t]
      · intro x _ t
        change 0 ≤ 0 - (1 / (3-1)^2) * 0 + (0 / (3-1)) * 0 + (1 + 1^3) - Real.sin t
        linarith [Real.sin_le_one t]
      · intro t
        change (1*(-1) - (1/(3-1))*0 - 0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1*1 - (1/(3-1))*0 - 0
        norm_num
      · intro t
        change (1*(-1) + (1/(3-1))*0 - 0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1*1 + (1/(3-1))*0 - 0
        norm_num
    · exact cubicSampling rfl 1 (by intro x _ t; norm_num [pullbackFn])

/-- The boundary problem on [1,3] is solved on the unit interval and transported back. -/
theorem robinExistsOn13 :
    PeriodicDirichletExistence robin13 per (fun _ _ => -1) (fun _ _ => 1) :=
  routeM8a_certified_sound robinUnitRequest rfl

private abbrev Band13 := PeriodicDirichletExistence robin13 per (fun _ _ => -1) (fun _ _ => 1)

private def oldRobinRequest : FrameworkRequest.{0,0} .existence1D Band13 :=
  .of1D (.periodicExistenceRobinMissing ⟨per_pos, rfl⟩ (Or.inl one_ne_zero))

-- The old and new requests have exactly the same existence target.
example : (routeFramework oldRobinRequest).outcome = .missing .robinPeriodicExistenceEngine ∧
    (routeM8a robinUnitRequest).outcome.isCertified ∧ Band13 :=
  ⟨rfl, rfl, robinExistsOn13⟩

example : robin13.dom.fromUnit 0 = 1 ∧ robin13.dom.fromUnit 1 = 3 ∧ robin13.toUnitDomain.nu = 1/4 :=
  ⟨robin13.dom.fromUnit_zero, robin13.dom.fromUnit_one, by
    change (1 : ℝ) / (3 - 1)^2 = 1/4
    norm_num⟩

-- Apply the polar formula at radius 2 to the smooth field u(x,y)=x²+y².
private def radialSquare (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

example : planeLaplacian radialSquare (polarMap 2 0) =
    deriv (deriv (fun z => polarPullback radialSquare z 0)) 2 +
    (2 : ℝ)⁻¹ * deriv (fun z => polarPullback radialSquare z 0) 2 +
    (2 : ℝ)⁻¹ ^ 2 * deriv (deriv (polarPullback radialSquare 2)) 0 := by
  apply polarPullback_laplacian_eq (by norm_num)
  unfold radialSquare
  fun_prop

private def strip : Strip2D := ⟨Domain1D.unit, per, per_pos⟩

private def cosineData : SeparableEllipticData2D :=
  ⟨{1}, fun _ _ _ => 0, fun _ e => if e then 0 else 1, fun _ _ => 0⟩

private theorem cosineContinuous : ∀ k ∈ cosineData.modes, ∀ e,
    ContinuousOn (cosineData.forcing k e) strip.domX.closed := fun _ _ _ => continuousOn_const

private theorem cosineNonzero : cosineData.Nonzero strip := by
  right; left
  refine ⟨0, ?_⟩
  change (∑ i ∈ ({1} : Finset ℕ) ×ˢ (Finset.univ : Finset Bool),
    (if i.2 then (0 : ℝ) else 1) *
      (if i.2 then Real.sin (2 * Real.pi * i.1 / per * 0)
        else Real.cos (2 * Real.pi * i.1 / per * 0))) ≠ 0
  simp

example : let c := route2D (.existence2DDispatch (.separableElliptic strip one_pos one_pos one_pos cosineData cosineContinuous))
    c.outcome.isCertified ∧ c.honesty = .separableExplicit :=
  route2D_separableElliptic_spec strip one_pos one_pos one_pos cosineData cosineContinuous

example : let c := route2D (.existence2DDispatch (.separableEllipticNonzero strip one_pos one_pos one_pos
      cosineData cosineContinuous cosineNonzero))
    c.outcome.isCertified ∧ c.honesty = .nonzeroInhomogeneousDrained :=
  route2D_separableEllipticNonzero_spec strip one_pos one_pos one_pos cosineData cosineContinuous cosineNonzero

-- The conditional branch requires a supplied linear-solver/iteration contract.
example (P : Elliptic2DProblem strip.interior) (left right : BoundaryOp2D)
    (contract : StripEllipticIterationInput P left right) :
    let c := route2D (.existence2DDispatch (.contractElliptic contract))
    c.honesty = .conditionalContract ∧ StripEllipticExistsUnique P left right :=
  ⟨(route2D_contractElliptic_spec contract).2, (route2D (.existence2DDispatch (.contractElliptic contract))).certified_proof rfl⟩

-- A general-curve request has no solver here, not a proof of nonexistence.
example : let c := route2D (.existence2DDispatch (.generalCurve (Nonempty ClosedCurve2D)))
    c.honesty = .engineNotConstructed ∧ c.outcome.isMissing ∧ ¬ c.outcome.isNoSolution :=
  let h := route2D_generalCurve_spec (Nonempty ClosedCurve2D)
  ⟨h.2.2.2.1, h.1, h.2.2.1⟩

private def neumann13 : Parabolic1DProblem :=
  { robin13 with bcLeft := .neumann 0, bcRight := .neumann 0 }

private def neumannRequest : M8aRequest.{0,0} .existence1D
    (PeriodicDirichletExistence neumann13 per (fun _ _ => -1) (fun _ _ => 1)) :=
  .periodicNonPositiveRobinMissing ⟨per_pos, rfl⟩ (fun h => (lt_irrefl (0 : ℝ)) h.1.1.1)

example : (routeM8a neumannRequest).outcome.isMissing ∧ ¬ (routeM8a neumannRequest).outcome.isNoSolution :=
  ⟨rfl, Bool.noConfusion⟩

private def contactLocation (t : ℝ) : ℝ := (1 - Real.cos t) / 2

private theorem noInteriorClearance : ¬ ∀ t, contactLocation t ∈ Domain1D.unit.interior := by
  intro h
  have atZero : (0 : ℝ) < contactLocation 0 := (h 0).1
  norm_num [contactLocation] at atZero

example : (routeM8a (.movingInterfaceClearanceMismatch.{0,0} Domain1D.unit per
    contactLocation noInteriorClearance)).outcome.isInapplicable ∧ contactLocation 0 = 0 :=
  ⟨rfl, by norm_num [contactLocation]⟩


-- Constant positive forcing has nonzero mean over one period, so the
-- critical periodic Neumann problem has no classical solution.
theorem criticalNeumannObstruction :
    ¬ ∃ u, IsClassicalPeriodicSolution
      (criticalNeumannProblem Domain1D.unit 1 1 one_pos one_pos (fun _ _ => 1)) 1 u := by
  have h : (∫ t in (0 : ℝ)..1, spatialMean Domain1D.unit (fun _ => 1)) ≠ 0 := by
    norm_num [spatialMean, Domain1D.unit, Domain1D.length]
  let req := FrameworkRequest.of1D.{0,0} (.criticalNeumannNonzeroIntegralNoSolution
    (ε := 1) (hT := one_pos) (hε := one_pos) h)
  exact (routeFramework req).noSolution_disproof rfl

-- A sine eigenmode of the unstable problem reaches the specified threshold.
example : let t := escapeTime (2 - 1) 1 (1/2)
    0 < t ∧ 1 ≤ growingAmplitude (2 - 1) (1/2) t * Real.sin (Real.pi / 2) := by
  obtain ⟨_, ht, _, h⟩ := a5_spec_1d_sin_unconditional_escape (b := 2) (d := 1/2) (η := 1)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ht, by simpa only [sub_zero] using h⟩

-- Given interface x = 1/2 and target value 1, invert the matching map g - 1.
private def controlRole : GivenInterfaceValueControlRole := ⟨fun _ => 1/2, fun _ _ => 1⟩
private def controlMap (_ g y : ℝ) : ℝ := g - y

theorem givenInterfaceControl : ∃! g : ℝ, g ∈ Icc 0 2 ∧ controlMap (1/2) g 1 = 0 := by
  apply given_interface_value_control_inversion controlRole (H := controlMap) (T := univ)
    (m := 1) (by norm_num) one_pos _ _ _ 0 (mem_univ _)
  · intro t _
    apply Continuous.continuousOn
    unfold controlMap
    fun_prop
  · intro t _ x _ y _ hxy
    simp only [controlMap]
    linarith
  · intro t _
    norm_num [controlRole, controlMap]

example : (∫ x in (0 : ℝ)..1, (deriv (fun y : ℝ => Real.exp (-y)) x) ^ 2) =
    (1 - Real.exp (-2)) / 2 := by
  convert exp_boundary_layer_gradient_energy_exact 1 1 0 1 using 1 <;> ring_nf

-- Zero convection, unit reaction, and no flux: u = exp(-t), v = 0.
private def expDifference (t : ℝ) : ℝ := Real.exp (-t)

theorem noFluxL1Decay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ _x in (0 : ℝ)..1, |expDifference t|) ≤ Real.exp (-(1 * (t - 0))) *
      ∫ _x in (0 : ℝ)..1, |expDifference 0| := by
  let J : ClassicalDifferenceJet Domain1D.unit 0 1 (fun _ s => expDifference s - 0)
      (fun _ s => -expDifference s) (fun _ _ => 0) := by
    refine ⟨?_, ?_, continuousOn_const, ?_, ?_⟩
    · apply Continuous.continuousOn
      unfold expDifference
      fun_prop
    · apply Continuous.continuousOn
      unfold expDifference
      fun_prop
    · intro x _ s _
      simpa [expDifference] using ((hasDerivAt_id s).neg.exp)
    · intro s _ x _
      exact hasDerivAt_const x (expDifference s - 0)
  have h := parabolic_1d_nonlinear_flux_l1_contraction (F := fun _ => 0)
    (c := fun _ _ z => z) (L := 0) (lam := 1) (ε := 1) (v := fun _ _ => 0)
    (u := fun _ s => expDifference s) one_pos (by intro a b; simp) J
    continuousOn_const (by apply Continuous.continuousOn; unfold expDifference; fun_prop)
    (by intros; simp) (by intro s _ x _; simp; exact hasDerivAt_const x 0)
    (by intros; right; norm_num) t ht
  simpa only [sub_zero, Domain1D.unit, neg_mul] using h

-- Comparison is a separate request: supply the jets and the crossing condition.
example (P : Parabolic1DProblem) (T : ℝ) (u v : ℝ → ℝ → ℝ)
    (hm : TimeModeMatchesPeriodic P T)
    (U : WeakParabolicPeriodicOn P.dom T u) (V : WeakParabolicPeriodicOn P.dom T v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (ho : PeriodicResidualLE (P := P) U V)
    (crossing : ∀ x ∈ P.dom.interior, ∀ t, v x t < u x t →
      P.reaction x t (v x t) < P.reaction x t (u x t)) :
    ∀ x ∈ P.dom.closed, ∀ t, u x t ≤ v x t :=
  (routeFramework (.of1D.{0,0} (.periodicComparison1D hm U V hl hr ho crossing))).certified_proof rfl

-- State-dependent drift b(z)=z, reaction z+z³, and constant comparison jets.
private def ql13 : QuasilinearParabolic1DProblem where
  dom := robin13.dom
  timeMode := robin13.timeMode
  eps := robin13.eps
  heps := robin13.heps
  nu := robin13.nu
  hnu := robin13.hnu
  drift := fun _ _ z => z
  reaction := robin13.reaction
  source := robin13.source
  bcLeft := robin13.bcLeft
  bcRight := robin13.bcRight

theorem quasilinearOrder : ∀ x ∈ ql13.dom.closed, ∀ _t : ℝ, (-1 : ℝ) ≤ 1 := by
  apply quasilinear_periodic_comparison (P := ql13) per_pos
    (constPeriodic ql13.dom per (-1)) (constPeriodic ql13.dom per 1)
  · exact ⟨one_pos, zero_le_one⟩
  · exact ⟨one_pos, zero_le_one⟩
  · constructor
    · intro x _ t
      change (0 - 1 * 0 + (-1) * 0 + ((-1) + (-1)^3) - Real.sin t : ℝ) ≤
        0 - 1 * 0 + 1 * 0 + (1 + 1^3) - Real.sin t
      linarith
    · intro t
      change (1 * (-1) - 1 * 0 - 0 : ℝ) ≤ 1 * 1 - 1 * 0 - 0
      norm_num
    · intro t
      change (1 * (-1) + 1 * 0 - 0 : ℝ) ≤ 1 * 1 + 1 * 0 - 0
      norm_num
  · intro x _ t z y hy
    change 0 < z + z^3 - (y + y^3) + (z - y) * 0
    nlinarith [mul_pos (sub_pos.mpr hy) (show 0 < 1 + z^2 + z*y + y^2 by
      nlinarith [sq_nonneg (z+y), sq_nonneg z, sq_nonneg y])]


section CoupledEquations

def unit : Domain1D := ⟨0, 1, by norm_num⟩

/-- The constant spatial jet used to instantiate the explicit barriers. -/
def flatJet (D : Domain1D) (c : ℝ) : SpaceJet2On D (fun _ => c) :=
  ⟨0, 0, fun x _ => ⟨hasDerivAt_const x c, hasDerivAt_const x 0⟩,
    (hasDerivAt_const _ c).hasDerivWithinAt, (hasDerivAt_const _ c).hasDerivWithinAt⟩

private def steady {D : Domain1D} {t₀ t₁ : ℝ} {u : ℝ → ℝ} (J : SpaceJet2On D u) :
    WeakParabolicWindowOn D t₀ t₁ (fun x _ => u x) where
  continuous := J.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)
  space _ _ := J
  ut _ _ := 0
  time x _ t _ := (hasDerivAt_const t (u x)).hasDerivWithinAt

/-- Reactions with own slope 3 and cross slopes −1 and `s`. -/
def f1 : ℝ → ℝ → ℝ → ℝ := Function.const ℝ (fun u v => 3 * u - v - 2)

def f2 (s : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  Function.const ℝ (fun u v => 3 * v + s * (u - 1) - 3)

private theorem diagonal {s : ℝ} (hs : |s| = 1) :
    CoupledDiagonalBoundsOn unit (fun _ _ => 0) (fun _ _ => 2) (f1)
      (f2 s) 3 3 1 1 := by
  constructor
  · intros; simp only [f1, Function.const_apply]; linarith
  · intros; simp only [f2, Function.const_apply]; linarith
  · intro x hx u v v' hu hv hv'
    simp only [f1, Function.const_apply]
    rw [show 3 * u - v' - 2 - (3 * u - v - 2) = -(v' - v) by ring, abs_neg, one_mul]
  · intro x hx u u' v hu hu' hv
    simp only [f2, Function.const_apply]
    rw [show 3 * v + s * (u' - 1) - 3 - (3 * v + s * (u - 1) - 3) = s * (u' - u) by ring,
      abs_mul, hs]

/-- cooperativeElliptic: two nonzero Dirichlet traces, a nonzero source and both cooperative
cross terms; uniqueness is in the certified order interval. -/
theorem cooperativeElliptic :
    ∃ z, IsProductDirichletSolution unit (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (reaction2 f1 (f2 (-1))) z ∧
      (∀ i x, x ∈ unit.closed → 0 ≤ z i x ∧ z i x ≤ 2) ∧
      (∀ w, IsProductDirichletSolution unit (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (reaction2 f1 (f2 (-1))) w →
        (∀ i x, x ∈ unit.closed → 0 ≤ w i x ∧ w i x ≤ 2) →
        ∀ i, EqOn (w i) (z i) unit.closed) ∧ 0 < z false 0 := by
  let req := M8bRequest.nnEllipticUnique.{0,0} (ν := fun _ => 1) (c := fun _ => 3)
    (ga := fun _ => 1) (gb := fun _ => 1) (α := fun _ _ => 0) (β := fun _ _ => 2)
    (f₁ := f1) (f₂ := f2 (-1))
    (by intro i; norm_num) (by intro i; norm_num) (fun _ => flatJet unit 0)
    (fun _ => flatJet unit 2) (by intros; norm_num) (by intros; norm_num)
    (by intros; norm_num) (by intro i x hx; cases i <;> norm_num [reaction2, components2, flatJet, f1, f2])
    (by intro i x hx; cases i <;> norm_num [reaction2, components2, flatJet, f1, f2])
    (by intro i; apply Continuous.continuousOn; cases i <;> unfold reaction2 components2 f1 f2 <;> fun_prop)
    (by intro i x hx a ha b hb hab; have h0 := hab false; have h1 := hab true
        cases i <;> dsimp [reaction2, components2, f1, f2] <;> linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (diagonal (by norm_num))
  obtain ⟨z, hz, hbox, hu⟩ := (routeM8b req).certified_proof rfl
  obtain ⟨_, ha, _, _⟩ := hz false
  exact ⟨z, hz, hbox, hu, by change z false 0 = 1 at ha; rw [ha]; norm_num⟩

private def npLowerJet (i : Fin 4) : SpaceJet2On unit (lowerNP (fun _ _ => 0) (fun _ _ => 2) i) :=
  flatJet unit (lowerNP (fun _ _ => 0) (fun _ _ => 2) i 0)

private theorem npLowerResidual : ∀ i x, x ∈ unit.interior →
    -(duplicateNP (fun _ => 1)) i * (npLowerJet i).fxx x +
      reactionNP f1 (f2 1) i (x, fun j => lowerNP (fun _ _ => 0) (fun _ _ => 2) j x) ≤ 0 := by
  intro i x hx
  fin_cases i <;> norm_num [npLowerJet, flatJet, lowerNP, duplicateNP, reactionNP, f1, f2]

private theorem npContinuous : ∀ i, ContinuousOn (reactionNP f1 (f2 1) i)
    (coupledGreenBox unit (lowerNP (fun _ _ => 0) (fun _ _ => 2))
      (upperNP (fun _ _ => 0) (fun _ _ => 2))) := by
  intro i
  apply Continuous.continuousOn
  fin_cases i <;> change Continuous (fun p : ℝ × (Fin 4 → ℝ) => _) <;>
    simp [reactionNP, f1, f2] <;> fun_prop

private theorem npMonotone : ∀ i x, x ∈ unit.closed → MonotoneOn
    (fun s => duplicateNP (fun _ => 3) i * s i - reactionNP f1 (f2 1) i (x, s))
    (Icc (fun j => lowerNP (fun _ _ => 0) (fun _ _ => 2) j x)
      (fun j => upperNP (fun _ _ => 0) (fun _ _ => 2) j x)) := by
  intro i x hx a ha b hb hab
  have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; have h3 := hab 3
  fin_cases i <;> simp [duplicateNP, reactionNP, f1, f2] <;> linarith

/-- Mixed signs: the four mixed profiles collapse in pairs to a true
solution with both nonzero trace values. -/
theorem mixedElliptic : ∃ u v uHi vHi,
    IsNPEllipticQuasisolution unit (fun _ => 1) (fun _ => 1) (fun _ => 1)
      f1 (f2 1) u v uHi vHi ∧
    EqOn u uHi unit.closed ∧ EqOn v vHi unit.closed ∧
    IsProductDirichletSolution unit (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (reaction2 f1 (f2 1)) (components2 u v) ∧ 0 < u 0 ∧ 0 < v 0 := by
  let req := M8bRequest.npEllipticCoincidence.{0,0} (ν := fun _ => 1) (c := fun _ => 3)
    (ga := fun _ => 1) (gb := fun _ => 1) (by intro i; norm_num) (by intro i; norm_num)
    npLowerJet (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    npLowerResidual npContinuous npMonotone (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (diagonal (by norm_num))
  obtain ⟨u, v, uh, vh, hq, hu, hv, hs, _, _⟩ := (routeM8b req).certified_proof rfl
  obtain ⟨_, ha, _, _⟩ := hs false
  obtain ⟨_, hb, _, _⟩ := hs true
  change u 0 = 1 at ha
  change v 0 = 1 at hb
  exact ⟨u, v, uh, vh, hq, hu, hv, hs, by rw [ha]; norm_num, by rw [hb]; norm_num⟩

def parabolic (s μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) : ParabolicProductRows Bool :=
  .ofTwo unit (fun _ => μ) (fun _ => ε) (fun _ => hμ) (fun _ => hε) (fun _ _ _ => 0)
    (fun _ => .dirichlet (fun _ => 1)) (fun _ => .dirichlet (fun _ => 1))
    (by intro i; exact ⟨one_pos, le_rfl⟩) (by intro i; exact ⟨one_pos, le_rfl⟩)
    (fun x _ => f1 x) (fun x _ => f2 s x)

/-- The nonstationary symmetric Dirichlet mode of the coupled NN system. -/
def mode : Bool → ℝ → ℝ → ℝ := Function.const Bool (fun x t =>
  1 + Real.sin (Real.pi * x) * Real.exp (-(Real.pi ^ 2 + 2) * t))

private def modeSpace (t : ℝ) : SpaceJet2On unit (fun x => mode false x t) := by
  let e := Real.exp (-(Real.pi ^ 2 + 2) * t)
  have h₁ (x : ℝ) : HasDerivAt (fun y => mode false y t)
      (Real.cos (Real.pi * x) * Real.pi * e) x := by
    have H := (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    simpa [mode, e, Function.comp_def] using (H.mul_const e).const_add 1
  have h₂ (x : ℝ) : HasDerivAt (fun y => Real.cos (Real.pi * y) * Real.pi * e)
      (-(Real.pi ^ 2) * Real.sin (Real.pi * x) * e) x := by
    have H := (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    convert (H.mul_const Real.pi).mul_const e using 1 <;> first | rfl | ring
  exact ⟨_, _, fun x _ => ⟨h₁ x, h₂ x⟩, (h₁ _).hasDerivWithinAt, (h₁ _).hasDerivWithinAt⟩

private def modeWindow (i : Bool) : WeakParabolicWindowOn unit 0 1 (mode i) where
  continuous := by apply Continuous.continuousOn; unfold mode; fun_prop
  space t _ := modeSpace t
  ut x t := Real.sin (Real.pi * x) * (Real.exp (-(Real.pi ^ 2 + 2) * t) * (-(Real.pi ^ 2 + 2)))
  time x _ t _ := by
    have H := (Real.hasDerivAt_exp (-(Real.pi ^ 2 + 2) * t)).comp t
      ((hasDerivAt_id t).const_mul (-(Real.pi ^ 2 + 2)))
    unfold mode
    simpa only [Function.const, Function.comp_def, mul_one] using
      ((H.const_mul (Real.sin (Real.pi * x))).const_add 1).hasDerivWithinAt (s := Icc 0 1)

private theorem nnGap {u v : Bool → ℝ → ℝ → ℝ} :
    ParabolicRowGap (parabolic (-1) 1 1 one_pos one_pos) (-1) (fun _ => 1) (Ioc 0 1) u v := by
  intro i x hx t ht hp hm
  have h0 := hm false; have h1 := hm true
  simp only [div_one] at h0 h1
  cases i <;> norm_num [parabolic, ParabolicProductRows.ofTwo, components2, f1, f2] <;> linarith

/-- Parabolic system: distinct exact solutions with identical nonzero walls
are certified with positive decay rate 1 (engine sign convention `k = -1`). -/
theorem coupledExponentialDecay :
    (∀ i x, x ∈ unit.closed → ∀ t ∈ Icc (0 : ℝ) 1,
      |mode i x t - 1| ≤ Real.exp (-t)) ∧ mode false (1 / 2) 0 = 2 := by
  let P := parabolic (-1) 1 1 one_pos one_pos
  let V (i : Bool) := steady (t₀ := 0) (t₁ := 1) (flatJet unit ((fun _ : Bool => (1 : ℝ)) i))
  have h : ProductWindowResidualLE P modeWindow V := by
    constructor
    · intros; simp [P, parabolic, unit, ParabolicProductRows.ofTwo, BoundaryOp1D.evalLeft,
        BoundaryOp1D.dirichlet, mode]
    · intros; simp [P, parabolic, unit, ParabolicProductRows.ofTwo, BoundaryOp1D.evalRight,
        BoundaryOp1D.dirichlet, mode]
    · intro i x hx t ht
      cases i <;> simp [P, V, parabolic, ParabolicProductRows.ofTwo, ParabolicProductRows.residual,
        mode, modeWindow, modeSpace, steady, flatJet, components2, f1, f2] <;> ring_nf <;> rfl
  have h' : ProductWindowResidualLE P V modeWindow := by
    constructor
    · intros; simp [P, parabolic, unit, ParabolicProductRows.ofTwo, BoundaryOp1D.evalLeft,
        BoundaryOp1D.dirichlet, mode]
    · intros; simp [P, parabolic, unit, ParabolicProductRows.ofTwo, BoundaryOp1D.evalRight,
        BoundaryOp1D.dirichlet, mode]
    · intro i x hx t ht
      cases i <;> simp [P, V, parabolic, ParabolicProductRows.ofTwo, ParabolicProductRows.residual,
        mode, modeWindow, modeSpace, steady, flatJet, components2, f1, f2] <;> ring_nf <;> rfl
  let req := M8bRequest.parabolicContraction.{0,0} h h' (fun _ => one_pos) (M := 1)
    (by intro i x hx; simpa [mode] using Real.abs_sin_le_one (Real.pi * x)) nnGap nnGap
  refine ⟨?_, ?_⟩
  · intro i x hx t ht
    simpa using (routeM8b req).certified_proof rfl i x hx t ht
  · rw [mode, Function.const, mul_zero, Real.exp_zero, mul_one, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]; norm_num

/-- At multiplicity two, solve `ε² u'' = u² − ε` with traces 1 and 2. -/
theorem quadraticRootBVP (ε : ℝ) (hε : 0 < ε) :
    ∃ z, ContinuousOn z (Icc (0 : ℝ) 1) ∧ z 0 = 1 ∧ z 1 = 2 ∧
      ∃ z', ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt z (z' x) x ∧
        HasDerivAt z' ((z x ^ 2 - ε) / ε ^ 2) x := by
  let req := M8bRequest.multipleRootBVP.{0,0} (q := fun _ => 1) (m := 2) (h := 1)
    (q_min := 1) (q_max := 1) (A := 1) (B := 2) unit (by norm_num) one_pos one_pos
    continuousOn_const (by intros; exact ⟨le_rfl, le_rfl⟩) (by norm_num) (by norm_num) hε
  obtain ⟨z, z', hc, ha, hb, _, _, hode, _, _⟩ :=
    (routeM8b req).certified_proof rfl
  refine ⟨z, hc, ha, hb, z', fun x hx => ?_⟩
  simpa only [one_mul, mul_one] using hode x hx

/-- The order-two profiles have algebraic, not exponential, tails. -/
theorem quadraticPowerLaw : PowerLawTarget 1 1 1 2 :=
  (routeM8b (.powerLawNotExponential.{0,0} (by norm_num) one_pos one_pos one_pos)).certified_proof rfl

/-- The nonzero corner is regularized by the constant source `q = 1`.
The admissible positive-parameter window comes from the routed barrier theorem. -/
theorem regularizedCrossing : A1RegularizedBVPTarget 1 1 1 0 0 (fun _ => 1) := by
  let req := M8bRequest.a1RegularizedBVP.{0,0} (q := fun _ => 1) (q' := fun _ => 0) (q'' := fun _ => 0)
    (Q0 := 1) (Q1 := 0) (Q2 := 0) one_pos one_pos
    (fun x _ => (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt)
    (fun x _ => hasDerivAt_const x (0 : ℝ))
    (fun _ _ => ⟨le_rfl, le_rfl⟩) (by intros; simp) (by intros; simp)
  exact routeM8b_certified_sound req rfl


def crossData : A1ExchangeCauchyData where
  dom := ⟨-1, 1, by norm_num⟩
  x0 := 0
  crossing_mem := by change -1 < (0 : ℝ) ∧ 0 < 1; norm_num
  m := 0
  m' := 0
  d := id
  d' := fun _ => 1
  hm1 x _ := (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt
  hd1 x _ := (hasDerivAt_id x).hasDerivWithinAt
  hd0 := rfl
  c_d := 1
  hc_d := one_pos
  hd_trans := by intros; simp
  M_slope := 1
  hslope_bound := by intros; simp
  h := fun _ _ => 1
  g := fun x u ε => if 0 ≤ u then 2 else 1 - x / Real.sqrt (x ^ 2 + ε)
  h_min := 1
  h_max := 1
  M_g := 2
  R0 := 1
  ε0 := 1
  L := 4
  hh_min := one_pos
  hR0 := one_pos
  hε0 := one_pos
  hh_cont := continuousOn_const
  hh_bounds := by intros; exact ⟨le_rfl, le_rfl⟩
  hg_cont := by
    intro ε hε
    refine (continuousOn_const (c := (2 : ℝ))).congr ?_
    intro p hp
    exact ite_eq_left ((abs_nonneg p.1).trans (by simpa using hp.2.1))
  hg_bound := by
    intro ε hε x hx u hl hu
    rw [ite_eq_left ((abs_nonneg x).trans (by simpa using hl))]
    norm_num
  hf_lip := by
    intro ε hε x hx y z hyl hyu hzl hzu
    have hy : 0 ≤ y := (abs_nonneg x).trans (by simpa using hyl)
    have hz : 0 ≤ z := (abs_nonneg x).trans (by simpa using hzl)
    have hx' : |x| ≤ 1 := abs_le.mpr hx
    simp only [ite_eq_left hy, ite_eq_left hz, Pi.zero_apply, sub_zero, id_eq, neg_mul, one_mul]
    rw [show -(y ^ 2 - x ^ 2) + ε * 2 - (-(z ^ 2 - x ^ 2) + ε * 2) =
      (y - z) * (-(y + z)) by ring, abs_mul, abs_neg, abs_of_nonneg (add_nonneg hy hz), mul_comm]
    have hz' : y + z ≤ (4 : ℝ) := by
      have hyu' : y ≤ |x| + 1 := by simpa using hyu
      have hzu' : z ≤ |x| + 1 := by simpa using hzu
      linarith
    exact mul_le_mul_of_nonneg_right hz' (abs_nonneg _)
  η0 := 1
  hη0 := one_pos
  hslope_select := by
    intro ε hε x hx u hl hu
    rw [ite_eq_left ((abs_nonneg x).trans (by simpa using hl))]
    norm_num

private theorem crossLower (ε x : ℝ) :
    crossData.lowerBarrier ε x = Real.sqrt (x ^ 2 + ε / 2) := by
  unfold A1ExchangeCauchyData.lowerBarrier A1ExchangeCauchyData.Amin
  change (0 : ℝ) + Real.sqrt (x ^ 2 + ((1 : ℝ) / (2 * 1)) * ε) = _
  rw [zero_add]
  congr 1
  ring

private theorem crossUpper (ε x : ℝ) :
    crossData.upperBarrier ε x = Real.sqrt (x ^ 2 + 4 * ε) := by
  unfold A1ExchangeCauchyData.upperBarrier A1ExchangeCauchyData.Amax
  change 0 + Real.sqrt (x ^ 2 + ((2 + 1 + 1) / 1) * ε) = _
  norm_num

/-- cauchyBranchSelection: a strictly positive initial excess with no order-one initial layer;
 all-domain square-root and fixed right far-field linear bounds. -/
theorem cauchyBranchSelection : ∃ εstar ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc 0 εstar,
    ∃ u : ℝ → ℝ, u (-1) = Real.sqrt (1 + ε) ∧ 1 < u (-1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, crossData.lowerBarrier ε x ≤ u x ∧ u x ≤ crossData.upperBarrier ε x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt u (crossData.rhs ε x (u x) / ε) (Icc (-1) 1) x) ∧
      (∀ v : ℝ → ℝ, v (-1) = Real.sqrt (1 + ε) →
        (∀ x ∈ Icc (-1 : ℝ) 1, crossData.lowerBarrier ε x ≤ v x ∧ v x ≤ crossData.upperBarrier ε x) →
        (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt v (crossData.rhs ε x (v x) / ε) (Icc (-1) 1) x) →
        EqOn v u (Icc (-1) 1)) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 < u x - |x| ∧ u x - |x| ≤ Real.sqrt (4 * ε)) ∧
      (∀ δ > 0, ∀ x ∈ Icc δ 1, 0 < u x - |x| ∧ u x - |x| ≤ 4 / (2 * δ) * ε) := by
  let req := M8bRequest.a1CauchySelection.{0,0} crossData
  obtain ⟨εstar, hstar, H⟩ := routeM8b_certified_sound req rfl
  refine ⟨εstar, hstar, ?_⟩
  intro ε hε
  have hlo : crossData.lowerBarrier ε (-1) ≤ Real.sqrt (1 + ε) := by
    rw [crossLower]
    apply Real.sqrt_le_sqrt
    nlinarith [hε.1]
  have hhi : Real.sqrt (1 + ε) ≤ crossData.upperBarrier ε (-1) := by
    rw [crossUpper]
    apply Real.sqrt_le_sqrt
    nlinarith [hε.1]
  obtain ⟨u, _, ha, htrap, hode, huniq, hn, hf⟩ := H ε hε _ hlo hhi
  refine ⟨u, ha, ?_, htrap, hode, huniq, ?_, ?_⟩
  · change u crossData.a > 1
    rw [ha]
    exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [hε.1])
  · intro x hx
    have H := hn x hx
    change 0 < u x - (0 + |x|) ∧ u x - (0 + |x|) ≤ Real.sqrt (((2 + 1 + 1) / 1) * ε) at H
    rw [zero_add, show ((2 + 1 + 1) / 1 : ℝ) = 4 by norm_num] at H
    exact H
  · intro δ hδ x hx
    have hx0 : 0 ≤ x := hδ.le.trans hx.1
    have hxd : δ ≤ |x - crossData.x0| := by
      change δ ≤ |x - 0|
      rw [sub_zero, abs_of_nonneg hx0]
      exact hx.1
    have hb : x ∈ Icc crossData.a crossData.b := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx0, hx.2⟩
    have H := hf δ hδ x hb hxd
    change 0 < u x - (0 + |x|) ∧ u x - (0 + |x|) ≤ ((2 + 1 + 1) / 1) / (2 * 1 * δ) * ε at H
    rw [zero_add, mul_one, show ((2 + 1 + 1) / 1 : ℝ) = 4 by norm_num] at H
    exact H

/-- The corner route certifies a classical solution between two barriers,
    whose split points may differ. -/
example {D : Domain1D} {ν c ga gb tα tβ : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (A : SingleCornerJet D tα α) (B : SingleCornerJet D tβ β)
    (htα : tα ∈ D.interior) (htβ : tβ ∈ D.interior)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hjumpA : A.fxL tα ≤ A.fxR tα) (hjumpB : B.fxR tβ ≤ B.fxL tβ)
    (hAL : ∀ x ∈ Ioo D.a tα, F x (α x) ≤ ν * A.fxxL x)
    (hAR : ∀ x ∈ Ioo tα D.b, F x (α x) ≤ ν * A.fxxR x)
    (hBL : ∀ x ∈ Ioo D.a tβ, ν * B.fxxL x ≤ F x (β x))
    (hBR : ∀ x ∈ Ioo tβ D.b, ν * B.fxxR x ≤ F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ D.closed, MonotoneOn (fun s => c * s - F x s) (Icc (α x) (β x))) :
    ∃ u, IsDirichletSemilinearSolution D ν ga gb F u ∧
      ∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ β x := by
  let req := M8bRequest.scalarCornerBarrierExists.{0,0} hν hc A B htα htβ
    hαβ hleft hright hjumpA hjumpB hAL hAR hBL hBR hF hmono
  have hcert : (routeM8b req).outcome.isCertified := rfl
  exact (routeM8b req).certified_proof hcert

example : routeM8b (.ofM8a robinUnitRequest) = routeM8a robinUnitRequest :=
  routeM8b_ofM8a_eq _

example : routeM8b (.ofM7Full oldRobinRequest) = routeFramework oldRobinRequest :=
  routeM8b_ofM7Full_eq _

end CoupledEquations

-- The scalar drift and weak interface comparison entries also resolve from the aggregate.
#check M7a1D.elliptic_1d_drift_semilinear_exists
#check M7a1D.elliptic_1d_drift_linear_exists_unique
#check M7a1D.Transmission.comparison
#check M7a1D.Transmission.squeeze

end
end FrameworkRouting
