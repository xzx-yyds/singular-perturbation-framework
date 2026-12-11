/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.OneDim.ParabolicExistence
import SingularPerturbation.Framework.TwoDim.Core
import SingularPerturbation.Framework.SpectralControl.Core

/-! Goal-indexed certificates and affine transport for the one-dimensional engines. -/
namespace M7Full

open M7a1D Set Function
noncomputable section

inductive FrameworkGoal
  | existence1D
  | comparisonClamping1D
  | criticalNeumann1D
  | comparison2D
  | coordinatePullback2D
  | existence2D
  | spectralEscape
  | stabilityDecay
  | boundaryControl
  | layerEnergyL1

inductive FrameworkHonestyTag
  | unconditional
  | separableExplicit
  | nonzeroInhomogeneousDrained
  | conditionalContract
  | engineNotConstructed

def FrameworkHonestyTag.of2D : M6a2D.Existence2DHonestyTag → FrameworkHonestyTag
  | .conditionalImplicationProved => .conditionalContract
  | .explicitSeparableWitnessInstantiated => .separableExplicit
  | .generalCurveNotConstructed => .engineNotConstructed
  | .nonZeroInhomogeneousConsumerDrained => .nonzeroInhomogeneousDrained

def FrameworkHonestyTag.ofM6b : M6bSpecCtrl.M6bHonestyTag → FrameworkHonestyTag
  | .unconditionalClosedFormOrComparison => .unconditional
  | .conditionalContractImplication | .orderUnitSpectralContract => .conditionalContract
  | .generalNonlinearNotConstructed => .engineNotConstructed

theorem FrameworkHonestyTag.of2D_injective : Injective of2D := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

theorem FrameworkHonestyTag.of2D_notConstructed (t : M6a2D.Existence2DHonestyTag) :
    of2D t = .engineNotConstructed ↔ t = .generalCurveNotConstructed := by
  cases t <;> simp [of2D]

theorem FrameworkHonestyTag.ofM6b_notConstructed (t : M6bSpecCtrl.M6bHonestyTag) :
    ofM6b t = .engineNotConstructed ↔ t = .generalNonlinearNotConstructed := by
  cases t <;> simp [ofM6b]

inductive StabilityKind
  | fixedEps
  | uniformEps

theorem StabilityKind.fixed_ne_uniform : fixedEps ≠ uniformEps := by intro h; cases h
inductive ControlRoleTag
  | givenInterfaceValue
  | freeFrontPosition

theorem ControlRoleTag.given_ne_free : givenInterfaceValue ≠ freeFrontPosition := by intro h; cases h

/-- The selected kind determines the quantification in the estimate. -/
def StabilityEvidence (k : StabilityKind) (mode : M6bSpecCtrl.DecayMode) (ε : ℝ)
    (estimate : ℝ → ℝ → ℝ → Prop) : Type :=
  match k with
  | .fixedEps => M6bSpecCtrl.FixedEpsExpStable mode ε (estimate ε)
  | .uniformEps => M6bSpecCtrl.UniformEpsExpStable mode ε estimate

inductive CertificateSource
  | upstream2D (tag : M6a2D.Existence2DHonestyTag)
  | upstreamM6b (tag : M6bSpecCtrl.M6bHonestyTag) (upstream2D : Option M6a2D.Existence2DHonestyTag)

structure UnifiedCertificate (g : FrameworkGoal) (Target : Prop) where
  outcome : DispatchOutcome Target
  honesty : FrameworkHonestyTag
  notConstructed_isMissing : honesty = .engineNotConstructed → outcome.isMissing = true
  source : Option CertificateSource := none

def unifiedCertified {g Target} (proof : Target) (honesty : FrameworkHonestyTag)
    (h : honesty ≠ .engineNotConstructed) : UnifiedCertificate g Target :=
  ⟨.certified proof, honesty, fun e => (h e).elim, none⟩

def unifiedMissing {g Target} (reason : MissingReason) (honesty : FrameworkHonestyTag) :
    UnifiedCertificate g Target := ⟨.missing reason, honesty, fun _ => rfl, none⟩

def unifiedNotConstructed {g Target} (reason : MissingReason) : UnifiedCertificate g Target :=
  unifiedMissing reason .engineNotConstructed

def unifiedInapplicable {g Target} (premise : Prop) (h : ¬ premise) : UnifiedCertificate g Target :=
  ⟨.inapplicable premise h, .unconditional, (by intro e; cases e), none⟩

def unifiedNoSolution {g Target} (h : ¬ Target) (honesty : FrameworkHonestyTag)
    (hn : honesty ≠ .engineNotConstructed) : UnifiedCertificate g Target :=
  ⟨.noSolution h, honesty, fun e => (hn e).elim, none⟩

namespace UnifiedCertificate

theorem certified_proof {g Target} (c : UnifiedCertificate g Target) (h : c.outcome.isCertified) :
    Target := c.outcome.certified_proof h

theorem noSolution_disproof {g Target} (c : UnifiedCertificate g Target) (h : c.outcome.isNoSolution) :
    ¬ Target := c.outcome.noSolution_disproof h

theorem pairwise_exclusive {g Target} (c : UnifiedCertificate g Target) :
    (c.outcome.isCertified → ¬ c.outcome.isMissing) ∧
    (c.outcome.isCertified → ¬ c.outcome.isInapplicable) ∧
    (c.outcome.isCertified → ¬ c.outcome.isNoSolution) ∧
    (c.outcome.isMissing → ¬ c.outcome.isInapplicable) ∧
    (c.outcome.isMissing → ¬ c.outcome.isNoSolution) ∧
    (c.outcome.isInapplicable → ¬ c.outcome.isNoSolution) := c.outcome.pairwise_exclusive

def mapCertified {g Target Next} (c : UnifiedCertificate g Target) (e : Target ↔ Next) :
    UnifiedCertificate g Next :=
  ⟨c.outcome.mapCertified e, c.honesty, fun h => by
    have hm := c.notConstructed_isMissing h
    cases hc : c.outcome <;> rw [hc] at hm <;> exact hm, c.source⟩

theorem mapCertified_spec {g Target Next} (c : UnifiedCertificate g Target) (e : Target ↔ Next) :
    (c.mapCertified e).outcome = c.outcome.mapCertified e ∧
    (c.mapCertified e).honesty = c.honesty ∧ (c.mapCertified e).source = c.source :=
  ⟨rfl, rfl, rfl⟩

def ofHonest2D {Target} (c : M6a2D.Honest2DDispatch Target) :
    UnifiedCertificate .existence2D Target :=
  ⟨c.outcome, .of2D c.tag, fun h => by
    rw [c.generalCurve_isMissing ((FrameworkHonestyTag.of2D_notConstructed _).mp h)]
    rfl, some (.upstream2D c.tag)⟩

theorem ofHonest2D_spec {Target} (c : M6a2D.Honest2DDispatch Target) :
    (ofHonest2D c).outcome.isCertified = c.outcome.isCertified ∧
    (ofHonest2D c).outcome.isMissing = c.outcome.isMissing ∧
    (ofHonest2D c).outcome.isNoSolution = c.outcome.isNoSolution ∧
    (ofHonest2D c).outcome.isInapplicable = c.outcome.isInapplicable ∧
    (ofHonest2D c).honesty = .of2D c.tag ∧ (ofHonest2D c).source = some (.upstream2D c.tag) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def ofHonestM6b {Target} (g : FrameworkGoal) (c : M6bSpecCtrl.HonestM6bDispatch Target) :
    UnifiedCertificate g Target :=
  ⟨c.outcome, .ofM6b c.tag, fun h =>
    c.notConstructed ((FrameworkHonestyTag.ofM6b_notConstructed _).mp h),
    some (.upstreamM6b c.tag c.upstream2D)⟩

theorem ofHonestM6b_spec {Target} (g : FrameworkGoal) (c : M6bSpecCtrl.HonestM6bDispatch Target) :
    (ofHonestM6b g c).outcome = c.outcome ∧ (ofHonestM6b g c).honesty = .ofM6b c.tag ∧
    (ofHonestM6b g c).source = some (.upstreamM6b c.tag c.upstream2D) := ⟨rfl, rfl, rfl⟩

end UnifiedCertificate

def TimeModeMatchesPeriodic (P : Parabolic1DProblem) (T : ℝ) : Prop :=
  ∃ hT : 0 < T, P.timeMode = .periodic T hT

def TimeModeMatchesWindow (P : Parabolic1DProblem) (t0 t1 : ℝ) : Prop :=
  ∃ ht : t0 < t1, P.timeMode = .ivp t0 t1 ht

theorem TimeModeMatchesPeriodic.pos {P T} (h : TimeModeMatchesPeriodic P T) : 0 < T :=
  h.elim fun hT _ => hT

theorem TimeModeMatchesWindow.lt {P t0 t1} (h : TimeModeMatchesWindow P t0 t1) : t0 < t1 :=
  h.elim fun ht _ => ht

theorem TimeModeMatchesPeriodic.not_stationary {P T} (h : P.timeMode = .stationary) :
    ¬ TimeModeMatchesPeriodic P T := by simp [TimeModeMatchesPeriodic, h]

theorem TimeModeMatchesPeriodic.not_ivp {P T t0 t1} {ht : t0 < t1}
    (h : P.timeMode = .ivp t0 t1 ht) : ¬ TimeModeMatchesPeriodic P T := by
  simp [TimeModeMatchesPeriodic, h]

theorem TimeModeMatchesPeriodic.not_other_period {P T S} {hS : 0 < S}
    (h : P.timeMode = .periodic S hS) (hne : S ≠ T) : ¬ TimeModeMatchesPeriodic P T := by
  simp [TimeModeMatchesPeriodic, h, hne]

theorem TimeModeMatchesWindow.not_stationary {P t0 t1} (h : P.timeMode = .stationary) :
    ¬ TimeModeMatchesWindow P t0 t1 := by simp [TimeModeMatchesWindow, h]

theorem TimeModeMatchesWindow.not_periodic {P T t0 t1} {hT : 0 < T}
    (h : P.timeMode = .periodic T hT) : ¬ TimeModeMatchesWindow P t0 t1 := by
  simp [TimeModeMatchesWindow, h]

theorem TimeModeMatchesWindow.not_other_window {P t0 t1 s0 s1} {hs : s0 < s1}
    (h : P.timeMode = .ivp s0 s1 hs) (hne : s0 ≠ t0 ∨ s1 ≠ t1) :
    ¬ TimeModeMatchesWindow P t0 t1 := by
  rcases hne with hne | hne <;> simp [TimeModeMatchesWindow, h, hne]

theorem TimeModeMatchesPeriodic.toUnitDomain (P : Parabolic1DProblem) (T : ℝ) :
    TimeModeMatchesPeriodic P.toUnitDomain T ↔ TimeModeMatchesPeriodic P T := Iff.rfl

theorem TimeModeMatchesWindow.toUnitDomain (P : Parabolic1DProblem) (t0 t1 : ℝ) :
    TimeModeMatchesWindow P.toUnitDomain t0 t1 ↔ TimeModeMatchesWindow P t0 t1 := Iff.rfl

def HasPowerDiffusivity (P : Parabolic1DProblem) (p : ℕ) (c : ℝ) : Prop :=
  P.nu = c * P.eps ^ p

theorem HasPowerDiffusivity.coeff_pos {P : Parabolic1DProblem} {p : ℕ} {c : ℝ}
    (h : HasPowerDiffusivity P p c) : 0 < c := by
  have hn := P.hnu
  change P.nu = c * P.eps ^ p at h
  rw [h] at hn
  exact pos_of_mul_pos_left hn (pow_pos P.heps _).le

theorem HasPowerDiffusivity.toUnitDomain {P p c} (h : HasPowerDiffusivity P p c) :
    HasPowerDiffusivity P.toUnitDomain p (c / P.dom.length ^ 2) := by
  change P.nu = c * P.eps ^ p at h
  change P.nu / P.dom.length ^ 2 = (c / P.dom.length ^ 2) * P.eps ^ p
  rw [h, mul_div_right_comm]

def domainToUnit (D : Domain1D) (x : ℝ) : ℝ := (x - D.a) / D.length

@[simp] theorem toUnit_fromUnit (D : Domain1D) (y : ℝ) : domainToUnit D (D.fromUnit y) = y := by
  unfold domainToUnit Domain1D.fromUnit
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ D.length_pos.ne']

@[simp] theorem fromUnit_toUnit (D : Domain1D) (x : ℝ) : D.fromUnit (domainToUnit D x) = x := by
  unfold domainToUnit Domain1D.fromUnit
  rw [mul_div_cancel₀ _ D.length_pos.ne', add_sub_cancel]

theorem toUnit_mapsTo (D : Domain1D) : MapsTo (domainToUnit D) D.closed Domain1D.unit.closed := by
  intro x hx
  change 0 ≤ domainToUnit D x ∧ domainToUnit D x ≤ 1
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) D.length_pos.le,
    (div_le_iff₀ D.length_pos).mpr (by simpa [Domain1D.length] using sub_le_sub_right hx.2 D.a)⟩

theorem toUnit_mapsTo_interior (D : Domain1D) :
    MapsTo (domainToUnit D) D.interior Domain1D.unit.interior := by
  intro x hx
  change 0 < domainToUnit D x ∧ domainToUnit D x < 1
  exact ⟨div_pos (sub_pos.mpr hx.1) D.length_pos,
    (div_lt_iff₀ D.length_pos).mpr (by simpa [Domain1D.length] using sub_lt_sub_right hx.2 D.a)⟩

@[simp] theorem toUnit_a (D : Domain1D) : domainToUnit D D.a = 0 := by
  rw [← D.fromUnit_zero, toUnit_fromUnit]

@[simp] theorem toUnit_b (D : Domain1D) : domainToUnit D D.b = 1 := by
  rw [← D.fromUnit_one, toUnit_fromUnit]

def pushforwardFn (D : Domain1D) (v : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x t => v (domainToUnit D x) t

@[simp] theorem pullback_pushforward_eq (D : Domain1D) (v : ℝ → ℝ → ℝ) :
    pullbackFn D (pushforwardFn D v) = v := by funext y t; simp [pullbackFn, pushforwardFn]

@[simp] theorem pushforward_pullback_eq (D : Domain1D) (u : ℝ → ℝ → ℝ) :
    pushforwardFn D (pullbackFn D u) = u := by funext x t; simp [pullbackFn, pushforwardFn]

theorem pullback_flux_eq (P : Parabolic1DProblem) (ux : ℝ) :
    P.dom.length * P.toUnitDomain.stdFlux (P.dom.length * ux) = P.stdFlux ux := by
  unfold Parabolic1DProblem.stdFlux
  change P.dom.length * (-(P.nu / P.dom.length ^ 2) * (P.dom.length * ux)) = -P.nu * ux
  field_simp [P.dom.length_pos.ne']

theorem FluxEq.toUnitDomain {P I extFlux} (h : M7a1D.FluxEq P I extFlux) :
    M7a1D.FluxEq P.toUnitDomain I (fun y t z => extFlux (P.dom.fromUnit y) t (z / P.dom.length) / P.dom.length) := by
  constructor
  intro y hy t ht z
  rw [h.eqOn _ (P.dom.fromUnit_mapsTo hy) t ht]
  apply (div_eq_iff P.dom.length_pos.ne').2
  rw [mul_comm, ← pullback_flux_eq P (z / P.dom.length), mul_div_cancel₀ _ P.dom.length_pos.ne']

private theorem inverseDeriv (D : Domain1D) (x : ℝ) :
    HasDerivAt (domainToUnit D) (D.length⁻¹) x := by
  unfold domainToUnit
  simp only [div_eq_mul_inv]
  have h := ((hasDerivAt_id x).sub_const D.a).mul_const D.length⁻¹
  rw [one_mul] at h
  exact h

private theorem forwardDeriv (D : Domain1D) (y : ℝ) :
    HasDerivAt D.fromUnit D.length y := by
  have h := ((hasDerivAt_id y).const_mul D.length).const_add D.a
  rw [mul_one] at h
  exact h

private theorem continuousOn_changeSpace {A B : Domain1D} {f : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    {I : Set ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (A.closed ×ˢ I))
    (ha : Continuous a) (hm : MapsTo a B.closed A.closed) :
    ContinuousOn (fun p : ℝ × ℝ => f (a p.1) p.2) (B.closed ×ˢ I) :=
  hf.comp ((ha.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun p hp => show (a p.1, p.2) ∈ A.closed ×ˢ I from ⟨hm hp.1, hp.2⟩)

abbrev SpaceJet2On.toUnit {D f} (J : M7a1D.SpaceJet2On D f) := J.unitPullback

def SpaceJet2On.fromUnit {D f} (J : M7a1D.SpaceJet2On Domain1D.unit f) :
    M7a1D.SpaceJet2On D (f ∘ domainToUnit D) where
  fx x := D.length⁻¹ * J.fx (domainToUnit D x)
  fxx x := (D.length⁻¹)^2 * J.fxx (domainToUnit D x)
  interior_deriv x hx := by
    have H := J.interior_deriv _ (toUnit_mapsTo_interior D hx)
    refine ⟨?_, ?_⟩
    · simpa only [mul_comm] using H.1.comp x (inverseDeriv D x)
    · have hscale : D.length⁻¹ * (J.fxx (domainToUnit D x) * D.length⁻¹) =
          (D.length⁻¹)^2 * J.fxx (domainToUnit D x) := by ring
      have h := ((H.2.comp x (inverseDeriv D x)).const_mul D.length⁻¹)
      rw [hscale] at h
      exact h
  left_deriv := by
    have H := J.hasDerivWithinAt (toUnit_mapsTo D (x := D.a) ⟨le_rfl, D.hab.le⟩)
    simpa only [mul_comm] using H.comp D.a (inverseDeriv D D.a).hasDerivWithinAt (toUnit_mapsTo D)
  right_deriv := by
    have H := J.hasDerivWithinAt (toUnit_mapsTo D (x := D.b) ⟨D.hab.le, le_rfl⟩)
    simpa only [mul_comm] using H.comp D.b (inverseDeriv D D.b).hasDerivWithinAt (toUnit_mapsTo D)

def WeakParabolicPeriodicOn.toUnit {D T u} (J : M7a1D.WeakParabolicPeriodicOn D T u) :
    M7a1D.WeakParabolicPeriodicOn Domain1D.unit T (pullbackFn D u) where
  periodic _ hy := J.periodic _ (D.fromUnit_mapsTo hy)
  continuous := continuousOn_changeSpace J.continuous
    (continuous_iff_continuousAt.mpr fun y => (forwardDeriv D y).continuousAt) D.fromUnit_mapsTo
  space t := SpaceJet2On.toUnit (J.space t)
  ut := pullbackFn D J.ut
  time _ hy := J.time _ (D.fromUnit_mapsTo_interior hy)

def WeakParabolicPeriodicOn.fromUnit {D T v} (J : M7a1D.WeakParabolicPeriodicOn Domain1D.unit T v) :
    M7a1D.WeakParabolicPeriodicOn D T (pushforwardFn D v) where
  periodic _ hx := J.periodic _ (toUnit_mapsTo D hx)
  continuous := continuousOn_changeSpace J.continuous
    (continuous_iff_continuousAt.mpr fun x => (inverseDeriv D x).continuousAt) (toUnit_mapsTo D)
  space t := SpaceJet2On.fromUnit (J.space t)
  ut := pushforwardFn D J.ut
  time _ hx := J.time _ (toUnit_mapsTo_interior D hx)

private def classicalChangeSpace {A B : Domain1D} {T u} (J : M7a1D.ParabolicC21PeriodicOn A T u)
    (a : ℝ → ℝ) (s : ℝ) (ha : ∀ x, HasDerivAt a s x) (hm : MapsTo a B.closed A.closed) :
    M7a1D.ParabolicC21PeriodicOn B T (fun x t => u (a x) t) where
  periodic _ hx := J.periodic _ (hm hx)
  continuous := continuousOn_changeSpace J.continuous
    (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt) hm
  ux x t := s * J.ux (a x) t
  uxx x t := s^2 * J.uxx (a x) t
  ut x t := J.ut (a x) t
  continuous_ux := continuousOn_const.mul (continuousOn_changeSpace J.continuous_ux
    (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt) hm)
  continuous_uxx := continuousOn_const.mul (continuousOn_changeSpace J.continuous_uxx
    (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt) hm)
  continuous_ut := continuousOn_changeSpace J.continuous_ut
    (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt) hm
  space1 x hx t := by
    have h := (J.space1 _ (hm hx) t).comp x (ha x).hasDerivWithinAt hm
    rw [mul_comm] at h
    exact h
  space2 x hx t := by
    have hscale : s * (J.uxx (a x) t * s) = s^2 * J.uxx (a x) t := by ring
    have h := ((J.space2 _ (hm hx) t).comp x (ha x).hasDerivWithinAt hm).const_mul s
    rw [hscale] at h
    exact h
  time _ hx := J.time _ (hm hx)

def ParabolicC21PeriodicOn.toUnit {D T u} (J : M7a1D.ParabolicC21PeriodicOn D T u) :
    M7a1D.ParabolicC21PeriodicOn Domain1D.unit T (pullbackFn D u) :=
  classicalChangeSpace J _ _ (forwardDeriv D) D.fromUnit_mapsTo

def ParabolicC21PeriodicOn.fromUnit {D T v} (J : M7a1D.ParabolicC21PeriodicOn Domain1D.unit T v) :
    M7a1D.ParabolicC21PeriodicOn D T (pushforwardFn D v) :=
  classicalChangeSpace J _ _ (inverseDeriv D) (toUnit_mapsTo D)

def WeakParabolicWindowOn.toUnit {D t0 t1 u} (J : M7a1D.WeakParabolicWindowOn D t0 t1 u) :
    M7a1D.WeakParabolicWindowOn Domain1D.unit t0 t1 (pullbackFn D u) where
  continuous := continuousOn_changeSpace J.continuous
    (continuous_iff_continuousAt.mpr fun y => (forwardDeriv D y).continuousAt) D.fromUnit_mapsTo
  space t ht := SpaceJet2On.toUnit (J.space t ht)
  ut := pullbackFn D J.ut
  time _ hy := J.time _ (D.fromUnit_mapsTo_interior hy)

def WeakParabolicWindowOn.fromUnit {D t0 t1 v} (J : M7a1D.WeakParabolicWindowOn Domain1D.unit t0 t1 v) :
    M7a1D.WeakParabolicWindowOn D t0 t1 (pushforwardFn D v) where
  continuous := continuousOn_changeSpace J.continuous
    (continuous_iff_continuousAt.mpr fun x => (inverseDeriv D x).continuousAt) (toUnit_mapsTo D)
  space t ht := SpaceJet2On.fromUnit (J.space t ht)
  ut := pushforwardFn D J.ut
  time _ hx := J.time _ (toUnit_mapsTo_interior D hx)

private theorem cancelScale (D : Domain1D) (z : ℝ) :
    D.length * (D.length⁻¹ * z) = z := by field_simp [D.length_pos.ne']

private theorem cancelScaleSq (D : Domain1D) (z : ℝ) :
    D.length ^ 2 * (D.length⁻¹ ^ 2 * z) = z := by field_simp [D.length_pos.ne']

private theorem pushforward_residual_eq (P : Parabolic1DProblem) (x t z zt zx zxx : ℝ) :
    P.stdResidual x t z zt (P.dom.length⁻¹ * zx) (P.dom.length⁻¹ ^ 2 * zxx) =
      P.toUnitDomain.stdResidual (domainToUnit P.dom x) t z zt zx zxx := by
  have h := pullback_residual_eq P (domainToUnit P.dom x) t z zt (P.dom.length⁻¹ * zx)
      (P.dom.length⁻¹ ^ 2 * zxx)
  rw [fromUnit_toUnit, cancelScale P.dom, cancelScaleSq P.dom] at h
  exact h.symm

private theorem pushforward_bc_eq (P : Parabolic1DProblem) (t l lx r rx : ℝ) :
    P.toUnitDomain.bcLeft.evalLeft l lx t = P.bcLeft.evalLeft l (P.dom.length⁻¹ * lx) t ∧
    P.toUnitDomain.bcRight.evalRight r rx t = P.bcRight.evalRight r (P.dom.length⁻¹ * rx) t := by
  simpa only [cancelScale] using pullback_bc_eq P t l (P.dom.length⁻¹ * lx) r (P.dom.length⁻¹ * rx)

private theorem unit_dom (P : Parabolic1DProblem) : P.toUnitDomain.dom = Domain1D.unit := rfl

private theorem fromUnit_left (D : Domain1D) : D.fromUnit Domain1D.unit.a = D.a := D.fromUnit_zero
private theorem fromUnit_right (D : Domain1D) : D.fromUnit Domain1D.unit.b = D.b := D.fromUnit_one
private theorem toUnit_left (D : Domain1D) : domainToUnit D D.a = Domain1D.unit.a := toUnit_a D
private theorem toUnit_right (D : Domain1D) : domainToUnit D D.b = Domain1D.unit.b := toUnit_b D

theorem isWeakPeriodicSolution_iff_toUnit {P T u} :
    IsWeakPeriodicSolution P T u ↔
    IsWeakPeriodicSolution P.toUnitDomain T (pullbackFn P.dom u) := by
  constructor
  · rintro ⟨J, hJ, hL, hR⟩
    refine ⟨WeakParabolicPeriodicOn.toUnit J, ?_, ?_, ?_⟩
    · intro y hy t
      exact (pullback_residual_eq P y t _ _ _ _).trans (hJ _ (P.dom.fromUnit_mapsTo_interior hy) t)
    · intro t
      simpa only [WeakParabolicPeriodicOn.toUnit, WeakParabolicPeriodicOn.ux, SpaceJet2On.toUnit, SpaceJet2On.unitPullback, pullbackFn, unit_dom, fromUnit_left] using
        (pullback_bc_eq P t _ _ 0 0).1.trans (hL t)
    · intro t
      simpa only [WeakParabolicPeriodicOn.toUnit, WeakParabolicPeriodicOn.ux, SpaceJet2On.toUnit, SpaceJet2On.unitPullback, pullbackFn, unit_dom, fromUnit_right] using
        (pullback_bc_eq P t 0 0 _ _).2.trans (hR t)
  · rintro ⟨J, hJ, hL, hR⟩
    have h : IsWeakPeriodicSolution P T (pushforwardFn P.dom (pullbackFn P.dom u)) := by
      refine ⟨WeakParabolicPeriodicOn.fromUnit J, ?_, ?_, ?_⟩
      · intro x hx t
        exact (pushforward_residual_eq P x t _ _ _ _).trans (hJ _ (toUnit_mapsTo_interior P.dom hx) t)
      · intro t
        simpa only [WeakParabolicPeriodicOn.fromUnit, WeakParabolicPeriodicOn.ux, SpaceJet2On.fromUnit, pushforwardFn, unit_dom, toUnit_left] using
          (pushforward_bc_eq P t _ _ 0 0).1.symm.trans (hL t)
      · intro t
        simpa only [WeakParabolicPeriodicOn.fromUnit, WeakParabolicPeriodicOn.ux, SpaceJet2On.fromUnit, pushforwardFn, unit_dom, toUnit_right] using
          (pushforward_bc_eq P t 0 0 _ _).2.symm.trans (hR t)
    simpa only [pushforward_pullback_eq] using h

theorem isClassicalPeriodicSolution_iff_toUnit {P T u} :
    IsClassicalPeriodicSolution P T u ↔
    IsClassicalPeriodicSolution P.toUnitDomain T (pullbackFn P.dom u) := by
  constructor
  · rintro ⟨J, hJ, hL, hR⟩
    refine ⟨ParabolicC21PeriodicOn.toUnit J, ?_, ?_, ?_⟩
    · intro y hy t
      exact (pullback_residual_eq P y t _ _ _ _).trans (hJ _ (P.dom.fromUnit_mapsTo_interior hy) t)
    · intro t
      simpa only [ParabolicC21PeriodicOn.toUnit, classicalChangeSpace, pullbackFn, unit_dom, fromUnit_left] using
        (pullback_bc_eq P t _ _ 0 0).1.trans (hL t)
    · intro t
      simpa only [ParabolicC21PeriodicOn.toUnit, classicalChangeSpace, pullbackFn, unit_dom, fromUnit_right] using
        (pullback_bc_eq P t 0 0 _ _).2.trans (hR t)
  · rintro ⟨J, hJ, hL, hR⟩
    have h : IsClassicalPeriodicSolution P T (pushforwardFn P.dom (pullbackFn P.dom u)) := by
      refine ⟨ParabolicC21PeriodicOn.fromUnit J, ?_, ?_, ?_⟩
      · intro x hx t
        exact (pushforward_residual_eq P x t _ _ _ _).trans (hJ _ (toUnit_mapsTo_interior P.dom hx) t)
      · intro t
        simpa only [ParabolicC21PeriodicOn.fromUnit, classicalChangeSpace, pushforwardFn, unit_dom, toUnit_left] using
          (pushforward_bc_eq P t _ _ 0 0).1.symm.trans (hL t)
      · intro t
        simpa only [ParabolicC21PeriodicOn.fromUnit, classicalChangeSpace, pushforwardFn, unit_dom, toUnit_right] using
          (pushforward_bc_eq P t 0 0 _ _).2.symm.trans (hR t)
    simpa only [pushforward_pullback_eq] using h

theorem isWeakWindowSolution_iff_toUnit {P t0 t1 u u0} :
    IsWeakWindowSolution P t0 t1 u u0 ↔
    IsWeakWindowSolution P.toUnitDomain t0 t1 (pullbackFn P.dom u) (u0 ∘ P.dom.fromUnit) := by
  constructor
  · rintro ⟨J, h0, hJ, hL, hR⟩
    refine ⟨WeakParabolicWindowOn.toUnit J, pullback_init_eq h0, ?_, ?_, ?_⟩
    · intro y hy t ht
      exact (pullback_residual_eq P y t _ _ _ _).trans (hJ _ (P.dom.fromUnit_mapsTo_interior hy) t ht)
    · intro t ht
      simpa only [WeakParabolicWindowOn.toUnit, SpaceJet2On.toUnit, SpaceJet2On.unitPullback, pullbackFn, unit_dom, fromUnit_left] using
        (pullback_bc_eq P t _ _ 0 0).1.trans (hL t ht)
    · intro t ht
      simpa only [WeakParabolicWindowOn.toUnit, SpaceJet2On.toUnit, SpaceJet2On.unitPullback, pullbackFn, unit_dom, fromUnit_right] using
        (pullback_bc_eq P t 0 0 _ _).2.trans (hR t ht)
  · rintro ⟨J, h0, hJ, hL, hR⟩
    have h : IsWeakWindowSolution P t0 t1 (pushforwardFn P.dom (pullbackFn P.dom u)) u0 := by
      refine ⟨WeakParabolicWindowOn.fromUnit J, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simpa only [pushforwardFn, comp_apply, fromUnit_toUnit] using h0 (toUnit_mapsTo P.dom hx)
      · intro x hx t ht
        exact (pushforward_residual_eq P x t _ _ _ _).trans (hJ _ (toUnit_mapsTo_interior P.dom hx) t ht)
      · intro t ht
        simpa only [WeakParabolicWindowOn.fromUnit, SpaceJet2On.fromUnit, pushforwardFn, unit_dom, toUnit_left] using
          (pushforward_bc_eq P t _ _ 0 0).1.symm.trans (hL t ht)
      · intro t ht
        simpa only [WeakParabolicWindowOn.fromUnit, SpaceJet2On.fromUnit, pushforwardFn, unit_dom, toUnit_right] using
          (pushforward_bc_eq P t 0 0 _ _).2.symm.trans (hR t ht)
    simpa only [pushforward_pullback_eq] using h

private theorem driftScale (P : Parabolic1DProblem) (y : ℝ) :
    -P.toUnitDomain.drift y * (2 * y - 1) =
      (-P.drift (P.dom.fromUnit y) * (2 * P.dom.fromUnit y - P.dom.a - P.dom.b)) /
        P.dom.length ^ 2 := by
  have hy : P.dom.length * (2 * y - 1) = 2 * P.dom.fromUnit y - P.dom.a - P.dom.b := by
    unfold Domain1D.fromUnit Domain1D.length
    ring
  change -(P.drift (P.dom.fromUnit y) / P.dom.length) * (2 * y - 1) = _
  rw [← hy]
  field_simp [P.dom.length_pos.ne']

theorem quadraticBarrierDriftAt_iff_toUnit (P : Parabolic1DProblem) (C : ℝ) :
    (∀ x ∈ P.dom.interior, -P.drift x * (2 * x - P.dom.a - P.dom.b) ≤ C) ↔
    (∀ y ∈ Domain1D.unit.interior, -P.toUnitDomain.drift y * (2 * y - 1) ≤ C / P.dom.length ^ 2) := by
  constructor
  · intro h y hy
    rw [driftScale]
    exact div_le_div_of_nonneg_right (h _ (P.dom.fromUnit_mapsTo_interior hy)) (by positivity)
  · intro h x hx
    have H := h _ (toUnit_mapsTo_interior P.dom hx)
    rw [driftScale, fromUnit_toUnit] at H
    exact (div_le_div_iff_of_pos_right (pow_pos P.dom.length_pos 2)).mp H

theorem quadraticBarrierDriftBound_iff_toUnit (P : Parabolic1DProblem) :
    QuadraticBarrierDriftBound P ↔ QuadraticBarrierDriftBound P.toUnitDomain := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / P.dom.length ^ 2, fun y hy => ?_⟩
    simpa only [unit_dom, Domain1D.unit, sub_zero] using (quadraticBarrierDriftAt_iff_toUnit P C).mp hC y hy
  · rintro ⟨C, hC⟩
    refine ⟨C * P.dom.length ^ 2, (quadraticBarrierDriftAt_iff_toUnit P _).mpr ?_⟩
    intro y hy
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ P.dom.length_pos.ne')]
    simpa only [unit_dom, Domain1D.unit, sub_zero] using hC y hy

theorem supError_pushforward_eq (D : Domain1D) (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    supError D (pushforwardFn D u) (pushforwardFn D v) t = supError Domain1D.unit u v t := by
  rw [← pullback_sup_error_eq D, pullback_pushforward_eq, pullback_pushforward_eq]

theorem periodicDirichletExistence_iff_toUnit {P T α β} :
    PeriodicDirichletExistence P T α β ↔
    PeriodicDirichletExistence P.toUnitDomain T (pullbackFn P.dom α) (pullbackFn P.dom β) := by
  constructor
  · rintro ⟨u, hu, hb, huniq⟩
    refine ⟨pullbackFn P.dom u, isClassicalPeriodicSolution_iff_toUnit.mp hu,
      fun y hy t => hb _ (P.dom.fromUnit_mapsTo hy) t, ?_⟩
    intro w hw hwb y hy t
    let v := pushforwardFn P.dom w
    have hv : IsWeakPeriodicSolution P T v := isWeakPeriodicSolution_iff_toUnit.mpr (by
      simpa only [v, pullback_pushforward_eq])
    have hvb (x) (hx : x ∈ P.dom.closed) (s) : α x s ≤ v x s ∧ v x s ≤ β x s := by
      simpa only [v, pullbackFn, pushforwardFn, fromUnit_toUnit] using hwb _ (toUnit_mapsTo P.dom hx) s
    simpa only [v, pushforwardFn, toUnit_fromUnit, pullbackFn] using
      huniq v hv hvb _ (P.dom.fromUnit_mapsTo hy) t
  · rintro ⟨v, hv, hb, huniq⟩
    let u := pushforwardFn P.dom v
    refine ⟨u, isClassicalPeriodicSolution_iff_toUnit.mpr (by simpa only [u, pullback_pushforward_eq]), ?_, ?_⟩
    · intro x hx t
      simpa only [u, pullbackFn, pushforwardFn, fromUnit_toUnit] using hb _ (toUnit_mapsTo P.dom hx) t
    · intro w hw hwb x hx t
      simpa only [u, pullbackFn, pushforwardFn, fromUnit_toUnit] using
        huniq (pullbackFn P.dom w) (isWeakPeriodicSolution_iff_toUnit.mp hw)
          (fun y hy s => hwb _ (P.dom.fromUnit_mapsTo hy) s) _ (toUnit_mapsTo P.dom hx) t

theorem external_classicalPeriodicSolution_of_bridges {P T u I extResidual extLeft extRight extFlux}
    (hr : ResidualEq P I extResidual) (hb : BoundaryEq P I extLeft extRight)
    (hf : M7a1D.FluxEq P I extFlux) (hu : IsClassicalPeriodicSolution P T u) :
    ∃ J : M7a1D.ParabolicC21PeriodicOn P.dom T u,
      (∀ x ∈ P.dom.interior, ∀ t ∈ I, extResidual x t (u x t) (J.ut x t) (J.ux x t) (J.uxx x t) = 0) ∧
      (∀ t ∈ I, extLeft (u P.dom.a t) (J.ux P.dom.a t) t = 0 ∧
        extRight (u P.dom.b t) (J.ux P.dom.b t) t = 0) ∧
      (∀ x ∈ P.dom.closed, ∀ t ∈ I, extFlux x t (J.ux x t) = P.stdFlux (J.ux x t)) := by
  obtain ⟨J, hJ, hL, hR⟩ := hu
  exact ⟨J, fun x hx t ht => solution_satisfies_external_residual hr hx ht (hJ x hx t),
    fun t ht => solution_satisfies_external_bc hb ht (hL t) (hR t),
    fun x hx t ht => hf.eqOn x hx t ht (J.ux x t)⟩

end
end M7Full


-- Public axiom inventory
