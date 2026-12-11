/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.Router.Catalog
import SingularPerturbation.Framework.Router.Router1D
import SingularPerturbation.Framework.Router.Router2D
import SingularPerturbation.Framework.Quasilinear.Core
import SingularPerturbation.Framework.Quasilinear.Interface
import SingularPerturbation.Framework.Quasilinear.RobinPeriodicExistence

namespace M8aRobinQL

open M7a1D M7Full Set

universe u v

/-- The periodic time-mode guard for equations with state-dependent drift. -/
def QLTimeModeMatchesPeriodic (P : QuasilinearParabolic1DProblem) (T : ℝ) : Prop :=
  ∃ hT : 0 < T, P.timeMode = .periodic T hT

theorem QLTimeModeMatchesPeriodic.pos {P T} (h : QLTimeModeMatchesPeriodic P T) : 0 < T :=
  h.elim fun hT _ => hT

/-- The finite-window time-mode guard for equations with state-dependent drift. -/
def QLTimeModeMatchesWindow (P : QuasilinearParabolic1DProblem) (t₀ t₁ : ℝ) : Prop :=
  ∃ ht : t₀ < t₁, P.timeMode = .ivp t₀ t₁ ht

/-- The input data of the drift engine, once time and boundary guards have passed. -/
structure PeriodicPositiveRobinWitness (P : Parabolic1DProblem) (T : ℝ)
    (lo hi : ℝ → ℝ → ℝ) : Prop where
  data : PeriodicRobinData P T
  drift_smooth : ContDiff ℝ 1 P.drift
  barriers : PeriodicRobinBarriers P T lo hi
  sampling : PeriodicDirichletSampling P lo hi

def PositiveRobinBoundary (P : Parabolic1DProblem) : Prop :=
  P.bcLeft.IsStrictRobinOrDirichlet ∧ P.bcRight.IsStrictRobinOrDirichlet

def PositiveLiouvilleBoundary (P : Parabolic1DProblem) : Prop :=
  0 < (toLiouvilleRobin P).bcLeft.alpha ∧ 0 < (toLiouvilleRobin P).bcRight.alpha

def QLPeriodicRobinExistence (P : QuasilinearParabolic1DProblem) (T : ℝ)
    (lo hi : ℝ → ℝ → ℝ) : Prop :=
  ∃ u, IsQLClassicalPeriodicSolution P T u ∧
    (∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ u x t ∧ u x t ≤ hi x t) ∧
    ∀ v, IsQLWeakPeriodicSolution P T v →
      (∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ v x t ∧ v x t ≤ hi x t) →
      ∀ x ∈ P.dom.closed, ∀ t, v x t = u x t

/-- Spatial and temporal pullback derivatives and the corresponding relative-drift residuals. -/
def MovingInterfacePullback (P : TwoRegionTransmissionProblem1D) : Prop :=
  (∀ (f : ℝ → ℝ) t ξ (J : TwoRegionMovingSpaceJet1D P.iface t f), ξ ∈ Ioo (0 : ℝ) 1 →
    HasDerivAt (fun y => f (leftFromUnit P.iface y t))
      (P.iface.leftLen t * J.uxL (leftFromUnit P.iface ξ t)) ξ ∧
    HasDerivAt (fun y => P.iface.leftLen t * J.uxL (leftFromUnit P.iface y t))
      (P.iface.leftLen t ^ 2 * J.uxxL (leftFromUnit P.iface ξ t)) ξ) ∧
  (∀ (f : ℝ → ℝ) t ξ (J : TwoRegionMovingSpaceJet1D P.iface t f), ξ ∈ Ioo (0 : ℝ) 1 →
    HasDerivAt (fun y => f (rightFromUnit P.iface y t))
      (P.iface.rightLen t * J.uxR (rightFromUnit P.iface ξ t)) ξ ∧
    HasDerivAt (fun y => P.iface.rightLen t * J.uxR (rightFromUnit P.iface y t))
      (P.iface.rightLen t ^ 2 * J.uxxR (rightFromUnit P.iface ξ t)) ξ) ∧
  (∀ (f : ℝ → ℝ → ℝ) ξ t zx zt,
    HasFDerivAt (Function.uncurry f) (spaceTimeDifferential zx zt) (leftFromUnit P.iface ξ t, t) →
    HasDerivAt (fun s => f (leftFromUnit P.iface ξ s) s) (zt + zx * (P.iface.x0' t * ξ)) t) ∧
  (∀ (f : ℝ → ℝ → ℝ) ξ t zx zt,
    HasFDerivAt (Function.uncurry f) (spaceTimeDifferential zx zt) (rightFromUnit P.iface ξ t, t) →
    HasDerivAt (fun s => f (rightFromUnit P.iface ξ s) s) (zt + zx * ((1 - ξ) * P.iface.x0' t)) t) ∧
  (∀ ξ t z zt zx zxx, P.leftUnitResidual ξ t z (zt + zx * (P.iface.x0' t * ξ))
    (P.iface.leftLen t * zx) (P.iface.leftLen t ^ 2 * zxx) =
      P.leftResidual (leftFromUnit P.iface ξ t) t z zt zx zxx) ∧
  ∀ ξ t z zt zx zxx, P.rightUnitResidual ξ t z (zt + zx * ((1 - ξ) * P.iface.x0' t))
    (P.iface.rightLen t * zx) (P.iface.rightLen t ^ 2 * zxx) =
      P.rightResidual (rightFromUnit P.iface ξ t) t z zt zx zxx

/-- The target fixes the domain, time span, fields and conclusion of each engine call. -/
inductive M8aRequest : FrameworkGoal → Prop → Type (max (u + 1) (v + 1))
  | ofM7Full {g Target} (req : FrameworkRequest.{u,v} g Target) : M8aRequest g Target
  | periodicPositiveRobinNoDrift {P T lo hi} (hm : TimeModeMatchesPeriodic P T)
      (h0 : P.drift = 0) (A : PeriodicRobinData P T) (hb : PositiveRobinBoundary P)
      (hbar : PeriodicRobinBarriers P T lo hi) (hbox : PeriodicDirichletSampling P lo hi) :
      M8aRequest .existence1D (PeriodicDirichletExistence P T lo hi)
  | periodicPositiveRobinWithDrift {P T lo hi} (hm : TimeModeMatchesPeriodic P T)
      (hb : PositiveRobinBoundary P) (he : PositiveLiouvilleBoundary P)
      (H : PeriodicPositiveRobinWitness P T lo hi) :
      M8aRequest .existence1D (PeriodicDirichletExistence P T lo hi)
  | periodicPositiveRobinViaUnit {P T lo hi} (hm : TimeModeMatchesPeriodic P T)
      (hb : PositiveRobinBoundary P.toUnitDomain) (he : PositiveLiouvilleBoundary P.toUnitDomain)
      (H : PeriodicPositiveRobinWitness P.toUnitDomain T (pullbackFn P.dom lo) (pullbackFn P.dom hi)) :
      M8aRequest .existence1D (PeriodicDirichletExistence P T lo hi)
  | periodicQuasilinearRobin {P T lo hi} (hm : QLTimeModeMatchesPeriodic P T)
      (H : @QuasilinearPeriodicRobinHyp P T ⟨hm.pos⟩) (L : WeakParabolicPeriodicOn P.dom T lo)
      (R : WeakParabolicPeriodicOn P.dom T hi)
      (hbar : QLPeriodicBarriers P T (@QuasilinearPeriodicRobinHyp.M P T ⟨hm.pos⟩ H) L R) :
      M8aRequest .existence1D (QLPeriodicRobinExistence P T lo hi)
  | periodicRobinTimeModeMismatch {P T lo hi} (hn : ¬ TimeModeMatchesPeriodic P T) :
      M8aRequest .existence1D (PeriodicDirichletExistence P T lo hi)
  | periodicNonPositiveRobinMissing {P T lo hi} (hm : TimeModeMatchesPeriodic P T)
      (hn : ¬ (PositiveRobinBoundary P ∧ PositiveLiouvilleBoundary P)) :
      M8aRequest .existence1D (PeriodicDirichletExistence P T lo hi)
  | periodicRobinWitnessMissing {P T lo hi} (hm : TimeModeMatchesPeriodic P T)
      (hb : PositiveRobinBoundary P) (he : PositiveLiouvilleBoundary P) :
      M8aRequest .existence1D (PeriodicDirichletExistence P T lo hi)
  | quasilinearPeriodicComparison {P T f k} (hm : QLTimeModeMatchesPeriodic P T)
      (U : WeakParabolicPeriodicOn P.dom T f) (V : WeakParabolicPeriodicOn P.dom T k)
      (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
      (ho : QLPeriodicResidualLE (P := P) U V) (he : QLEffectiveStrict P V.ux) :
      M8aRequest .comparisonClamping1D (∀ x ∈ P.dom.closed, ∀ t, f x t ≤ k x t)
  | quasilinearPeriodicUniqueness {P T f k} (hm : QLTimeModeMatchesPeriodic P T)
      (hu : IsQLWeakPeriodicSolution P T f) (hv : IsQLMonotoneWeakPeriodicSolution P T k)
      (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet) :
      M8aRequest .comparisonClamping1D (∀ x ∈ P.dom.closed, ∀ t, f x t = k x t)
  | quasilinearWindowComparison {P t₀ t₁ γ f k} (hm : QLTimeModeMatchesWindow P t₀ t₁)
      (U : WeakParabolicWindowOn P.dom t₀ t₁ f) (V : WeakParabolicWindowOn P.dom t₀ t₁ k)
      (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
      (hD : QLQuadraticBarrierDriftBound P t₀ t₁ f) (ho : QLWindowResidualLE (P := P) U V)
      (h0 : ∀ x ∈ P.dom.closed, f x t₀ ≤ k x t₀)
      (he : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t₀ t₁), k x t < f x t →
        γ * (f x t - k x t) ≤ effectiveDifference P.reaction P.drift x t
          (f x t) (k x t) ((V.space t ht).fx x)) :
      M8aRequest .comparisonClamping1D (∀ x ∈ P.dom.closed, ∀ t ∈ Icc t₀ t₁, f x t ≤ k x t)
  | quasilinearWindowExpContraction {P t₀ t₁ γ M f k} (hm : QLTimeModeMatchesWindow P t₀ t₁)
      (U : WeakParabolicWindowOn P.dom t₀ t₁ f) (V : WeakParabolicWindowOn P.dom t₀ t₁ k)
      (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
      (hDu : QLQuadraticBarrierDriftBound P t₀ t₁ f) (hDv : QLQuadraticBarrierDriftBound P t₀ t₁ k)
      (huv : QLWindowResidualLE (P := P) U V) (hvu : QLWindowResidualLE (P := P) V U)
      (h0 : ∀ x ∈ P.dom.closed, |f x t₀ - k x t₀| ≤ M)
      (heuv : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t₀ t₁), k x t < f x t →
        γ * (f x t - k x t) ≤ effectiveDifference P.reaction P.drift x t
          (f x t) (k x t) ((V.space t ht).fx x))
      (hevu : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t₀ t₁), f x t < k x t →
        γ * (k x t - f x t) ≤ effectiveDifference P.reaction P.drift x t
          (k x t) (f x t) ((U.space t ht).fx x)) :
      M8aRequest .comparisonClamping1D
        (∀ x ∈ P.dom.closed, ∀ t ∈ Icc t₀ t₁, |f x t - k x t| ≤ M * Real.exp (-γ * (t - t₀)))
  | twoRegionMovingPeriodicStrictJump {P f k}
      (U : TwoRegionMovingPeriodicJet1D P.iface f) (V : TwoRegionMovingPeriodicJet1D P.iface k)
      (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
      (ho : MovingPeriodicResidualLE (P := P) U V) (he : MovingEffectiveStrict (P := P) V)
      (hj : ∀ t, P.fluxJumpResidual (V.space t).uxIfaceL (V.space t).uxIfaceR t <
        P.fluxJumpResidual (U.space t).uxIfaceL (U.space t).uxIfaceR t) :
      M8aRequest .comparisonClamping1D (∀ x ∈ P.iface.dom.closed, ∀ t, f x t ≤ k x t)
  | twoRegionMovingPeriodicNonstrictJump {P f k r}
      (U : TwoRegionMovingPeriodicJet1D P.iface f) (V : TwoRegionMovingPeriodicJet1D P.iface k)
      (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
      (ho : MovingPeriodicResidualLE (P := P) U V) (hj : MovingPeriodicJumpLE (P := P) U V)
      (hpos : 0 < r) (he : MovingPeriodicEffectiveSecant (P := P) V r)
      (hb : MovingDriftSpeedBoundOn P univ f) :
      M8aRequest .comparisonClamping1D (∀ x ∈ P.iface.dom.closed, ∀ t, f x t ≤ k x t)
  | twoRegionMovingPeriodicUniqueness {P f k r}
      (hf : IsTwoRegionPeriodicSolution P f) (hk : IsMovingUniformPeriodicSolution P r k)
      (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
      (hpos : 0 < r) (hb : MovingDriftSpeedBoundOn P univ f) :
      M8aRequest .comparisonClamping1D (∀ x ∈ P.iface.dom.closed, ∀ t, f x t = k x t)
  | twoRegionMovingWindowStrictJump {P f k t₀ t₁ r}
      (U : TwoRegionMovingWindowJet1D P.iface t₀ t₁ f) (V : TwoRegionMovingWindowJet1D P.iface t₀ t₁ k)
      (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
      (ho : MovingWindowResidualLE (P := P) U V) (he : MovingWindowEffectiveSecant (P := P) V f r)
      (hj : ∀ t (ht : t ∈ Ioc t₀ t₁), P.fluxJumpResidual (V.space t ht).uxIfaceL (V.space t ht).uxIfaceR t <
        P.fluxJumpResidual (U.space t ht).uxIfaceL (U.space t ht).uxIfaceR t)
      (h0 : ∀ x ∈ P.iface.dom.closed, f x t₀ ≤ k x t₀) :
      M8aRequest .comparisonClamping1D (∀ x ∈ P.iface.dom.closed, ∀ t ∈ Icc t₀ t₁, f x t ≤ k x t)
  | twoRegionMovingWindowExpContraction {P f k t₀ t₁ r M}
      (U : TwoRegionMovingWindowJet1D P.iface t₀ t₁ f) (V : TwoRegionMovingWindowJet1D P.iface t₀ t₁ k)
      (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
      (huv : MovingWindowResidualLE (P := P) U V) (hvu : MovingWindowResidualLE (P := P) V U)
      (hjuv : MovingWindowJumpLE (P := P) U V) (hjvu : MovingWindowJumpLE (P := P) V U)
      (heuv : MovingWindowEffectiveSecant (P := P) V f r) (hevu : MovingWindowEffectiveSecant (P := P) U k r)
      (hbu : MovingDriftSpeedBoundOn P (Ioc t₀ t₁) f) (hbv : MovingDriftSpeedBoundOn P (Ioc t₀ t₁) k)
      (h0 : ∀ x ∈ P.iface.dom.closed, |f x t₀ - k x t₀| ≤ M) :
      M8aRequest .comparisonClamping1D
        (∀ x ∈ P.iface.dom.closed, ∀ t ∈ Icc t₀ t₁, |f x t - k x t| ≤ M * Real.exp (-r * (t - t₀)))
  | movingInterfacePullbackBridge (P : TwoRegionTransmissionProblem1D) :
      M8aRequest .comparisonClamping1D (MovingInterfacePullback P)
  | movingInterfacePullbackNotDifferentiable (I : MovingInterface1D) (f : ℝ → ℝ → ℝ) (ξ t : ℝ)
      (hn : ¬ DifferentiableAt ℝ (Function.uncurry f) (leftFromUnit I ξ t, t)) :
      M8aRequest .comparisonClamping1D
        (HasDerivAt (fun s => f (leftFromUnit I ξ s) s)
          (deriv (f (leftFromUnit I ξ t)) t +
            deriv (fun x => f x t) (leftFromUnit I ξ t) * (I.x0' t * ξ)) t)
  | movingInterfaceClearanceMismatch (D : Domain1D) (T : ℝ) (x₀ : ℝ → ℝ)
      (hn : ¬ ∀ t, x₀ t ∈ D.interior) :
      M8aRequest .comparisonClamping1D (∃ d > 0, ∀ t ∈ Icc 0 T, d ≤ x₀ t - D.a ∧ d ≤ D.b - x₀ t)

private def certify {g Target} (h : Target) : UnifiedCertificate g Target :=
  unifiedCertified h .unconditional (by intro h; cases h)

noncomputable def routeM8a {g : FrameworkGoal} {Target : Prop} :
    M8aRequest.{u,v} g Target → UnifiedCertificate g Target
  | .ofM7Full req => routeFramework req
  | .periodicPositiveRobinNoDrift hm h0 A hb hbar hbox =>
      certify (parabolic_periodic_robin_nodrift_exists_unique hm.pos h0 A hb.1 hb.2 hbar hbox)
  | .periodicPositiveRobinWithDrift hm hb he H =>
      certify (parabolic_periodic_robin_exists_unique hm.pos H.data H.drift_smooth hb.1 hb.2
        he.1 he.2 H.barriers H.sampling)
  | .periodicPositiveRobinViaUnit hm hb he H =>
      certify (periodicDirichletExistence_iff_toUnit.mpr
        (parabolic_periodic_robin_exists_unique hm.pos H.data H.drift_smooth hb.1 hb.2
          he.1 he.2 H.barriers H.sampling))
  | @M8aRequest.periodicQuasilinearRobin P T lo hi hm H L R hbar =>
      certify (@quasilinear_periodic_robin_exists_unique P T ⟨hm.pos⟩ lo hi H L R hbar)
  | .periodicRobinTimeModeMismatch hn => unifiedInapplicable _ hn
  | .periodicNonPositiveRobinMissing _ _ => unifiedNotConstructed .robinPeriodicExistenceEngine
  | .periodicRobinWitnessMissing _ _ _ =>
      unifiedMissing (.witnessNotProvided "periodic positive Robin barrier and sampling data") .unconditional
  | .quasilinearPeriodicComparison hm U V hl hr ho he =>
      certify (quasilinear_periodic_comparison hm.pos U V hl hr ho he)
  | .quasilinearPeriodicUniqueness hm hf hk hl hr =>
      certify (quasilinear_periodic_uniqueness hm.pos hf hk hl hr)
  | .quasilinearWindowComparison _ U V hl hr hD ho h0 he =>
      certify (quasilinear_window_comparison U V hl hr hD ho h0 he)
  | .quasilinearWindowExpContraction _ U V hl hr hDu hDv huv hvu h0 heuv hevu =>
      certify (quasilinear_window_exp_contraction U V hl hr hDu hDv huv hvu h0 heuv hevu)
  | .twoRegionMovingPeriodicStrictJump U V hl hr ho he hj =>
      certify (two_region_moving_periodic_comparison_strict_jump U V hl hr ho he hj)
  | .twoRegionMovingPeriodicNonstrictJump U V hl hr ho hj hpos he hb =>
      certify (two_region_moving_periodic_comparison_nonstrict_jump U V hl hr ho hj hpos he hb)
  | .twoRegionMovingPeriodicUniqueness hf hk hl hr hpos hb =>
      certify (two_region_moving_periodic_uniqueness hf hk hl hr hpos hb)
  | .twoRegionMovingWindowStrictJump U V hl hr ho he hj h0 =>
      certify (two_region_moving_window_comparison_strict_jump U V hl hr ho he hj h0)
  | .twoRegionMovingWindowExpContraction U V hl hr huv hvu hjuv hjvu heuv hevu hbu hbv h0 =>
      certify (two_region_moving_window_exp_contraction U V hl hr huv hvu hjuv hjvu heuv hevu hbu hbv h0)
  | .movingInterfacePullbackBridge P => certify (show MovingInterfacePullback P from
      ⟨fun _ _ _ J hξ => leftPullback_space J hξ, fun _ _ _ J hξ => rightPullback_space J hξ,
        fun _ _ _ _ _ h => leftPullback_time h, fun _ _ _ _ _ h => rightPullback_time h,
        leftPullback_residual_eq P, rightPullback_residual_eq P⟩)
  | .movingInterfacePullbackNotDifferentiable _ _ _ _ hn => unifiedInapplicable _ hn
  | .movingInterfaceClearanceMismatch _ _ _ hn => unifiedInapplicable _ hn

theorem routeM8a_ofM7Full_eq {g Target} (req : FrameworkRequest.{u,v} g Target) :
    routeM8a (.ofM7Full req) = routeFramework req := rfl

noncomputable def dispatch1DPeriodicPositiveRobinExistence {P T lo hi}
    (w : Option (PLift (PeriodicPositiveRobinWitness P T lo hi))) :
    UnifiedCertificate .existence1D (PeriodicDirichletExistence P T lo hi) := by
  classical
  exact routeM8a (show M8aRequest.{0,0} .existence1D (PeriodicDirichletExistence P T lo hi) from
    if hm : TimeModeMatchesPeriodic P T then
      if hb : PositiveRobinBoundary P then
        if he : PositiveLiouvilleBoundary P then
          match w with
          | some H => .periodicPositiveRobinWithDrift hm hb he H.down
          | none => .periodicRobinWitnessMissing hm hb he
        else .periodicNonPositiveRobinMissing hm (fun h => he h.2)
      else .periodicNonPositiveRobinMissing hm (fun h => hb h.1)
    else .periodicRobinTimeModeMismatch hm)

theorem dispatch1DPeriodicPositiveRobinExistence_mismatch {P T lo hi}
    (w : Option (PLift (PeriodicPositiveRobinWitness P T lo hi))) (hn : ¬ TimeModeMatchesPeriodic P T) :
    (dispatch1DPeriodicPositiveRobinExistence w).outcome = .inapplicable (TimeModeMatchesPeriodic P T) hn ∧
    (dispatch1DPeriodicPositiveRobinExistence w).honesty = .unconditional := by
  rw [dispatch1DPeriodicPositiveRobinExistence, dite_eq_right hn]
  exact ⟨rfl, rfl⟩

theorem dispatch1DPeriodicPositiveRobinExistence_boundary {P T lo hi}
    (w : Option (PLift (PeriodicPositiveRobinWitness P T lo hi))) (hm : TimeModeMatchesPeriodic P T)
    (hn : ¬ (PositiveRobinBoundary P ∧ PositiveLiouvilleBoundary P)) :
    (dispatch1DPeriodicPositiveRobinExistence w).outcome = .missing .robinPeriodicExistenceEngine ∧
    (dispatch1DPeriodicPositiveRobinExistence w).honesty = .engineNotConstructed := by
  by_cases hb : PositiveRobinBoundary P
  · have he : ¬ PositiveLiouvilleBoundary P := fun e => hn ⟨hb, e⟩
    rw [dispatch1DPeriodicPositiveRobinExistence, dite_eq_left hm, dite_eq_left hb, dite_eq_right he]
    exact ⟨rfl, rfl⟩
  · rw [dispatch1DPeriodicPositiveRobinExistence, dite_eq_left hm, dite_eq_right hb]
    exact ⟨rfl, rfl⟩

theorem dispatch1DPeriodicPositiveRobinExistence_some {P T lo hi} (hm : TimeModeMatchesPeriodic P T)
    (hb : PositiveRobinBoundary P) (he : PositiveLiouvilleBoundary P) (H : PeriodicPositiveRobinWitness P T lo hi) :
    (dispatch1DPeriodicPositiveRobinExistence (some ⟨H⟩)).outcome =
      .certified (parabolic_periodic_robin_exists_unique hm.pos H.data H.drift_smooth hb.1 hb.2
        he.1 he.2 H.barriers H.sampling) ∧
    (dispatch1DPeriodicPositiveRobinExistence (some ⟨H⟩)).honesty = .unconditional := by
  rw [dispatch1DPeriodicPositiveRobinExistence, dite_eq_left hm, dite_eq_left hb, dite_eq_left he]
  exact ⟨rfl, rfl⟩

theorem dispatch1DPeriodicPositiveRobinExistence_none {P T lo hi} (hm : TimeModeMatchesPeriodic P T)
    (hb : PositiveRobinBoundary P) (he : PositiveLiouvilleBoundary P) :
    let c := dispatch1DPeriodicPositiveRobinExistence (P := P) (T := T) (lo := lo) (hi := hi) none
    c.outcome = .missing (.witnessNotProvided "periodic positive Robin barrier and sampling data") ∧
      c.honesty = .unconditional := by
  dsimp only
  rw [dispatch1DPeriodicPositiveRobinExistence, dite_eq_left hm, dite_eq_left hb, dite_eq_left he]
  exact ⟨rfl, rfl⟩

theorem routeM8a_certified_sound {g Target} (req : M8aRequest.{u,v} g Target)
    (h : (routeM8a req).outcome.isCertified) : Target := (routeM8a req).certified_proof h

theorem routeM8a_noSolution_sound {g Target} (req : M8aRequest.{u,v} g Target)
    (h : (routeM8a req).outcome.isNoSolution) : ¬ Target := (routeM8a req).noSolution_disproof h

theorem routeM8a_notConstructed_isMissing {g Target} (req : M8aRequest.{u,v} g Target)
    (h : (routeM8a req).honesty = .engineNotConstructed) : (routeM8a req).outcome.isMissing :=
  (routeM8a req).notConstructed_isMissing h

theorem routeM8a_pairwise_exclusive {g Target} (req : M8aRequest.{u,v} g Target) :
    let o := (routeM8a req).outcome
    (o.isCertified → ¬ o.isMissing) ∧ (o.isCertified → ¬ o.isInapplicable) ∧
    (o.isCertified → ¬ o.isNoSolution) ∧ (o.isMissing → ¬ o.isInapplicable) ∧
    (o.isMissing → ¬ o.isNoSolution) ∧ (o.isInapplicable → ¬ o.isNoSolution) :=
  (routeM8a req).pairwise_exclusive

end M8aRobinQL

