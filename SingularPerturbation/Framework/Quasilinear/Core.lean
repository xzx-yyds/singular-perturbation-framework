/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.Router.Catalog

/-! # State-dependent parabolic drift and moving transmission geometry -/

noncomputable section

open Set Function M7a1D
open scoped Topology

namespace M8aRobinQL

structure QuasilinearParabolic1DProblem where
  dom : Domain1D
  timeMode : TimeMode
  eps : ℝ
  heps : 0 < eps
  nu : ℝ
  hnu : 0 < nu
  drift : ℝ → ℝ → ℝ → ℝ
  reaction : ℝ → ℝ → ℝ → ℝ
  source : ℝ → ℝ → ℝ
  bcLeft : BoundaryOp1D
  bcRight : BoundaryOp1D

def QuasilinearParabolic1DProblem.stdResidual (P : QuasilinearParabolic1DProblem)
    (x t z zt zx zxx : ℝ) : ℝ :=
  zt - P.nu * zxx + P.drift x t z * zx + P.reaction x t z - P.source x t

def QuasilinearParabolic1DProblem.stdFlux (P : QuasilinearParabolic1DProblem) (zx : ℝ) : ℝ :=
  -P.nu * zx

structure QLResidualEq (P : QuasilinearParabolic1DProblem) (I : Set ℝ)
    (ext : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  eqOn : ∀ x ∈ P.dom.interior, ∀ t ∈ I, ∀ z zt zx zxx,
    ext x t z zt zx zxx = P.stdResidual x t z zt zx zxx

structure QLBoundaryEq (P : QuasilinearParabolic1DProblem) (I : Set ℝ)
    (extLeft extRight : ℝ → ℝ → ℝ → ℝ) : Prop where
  left : ∀ t ∈ I, ∀ z zx, extLeft z zx t = P.bcLeft.evalLeft z zx t
  right : ∀ t ∈ I, ∀ z zx, extRight z zx t = P.bcRight.evalRight z zx t

structure QLFluxEq (P : QuasilinearParabolic1DProblem) (I : Set ℝ)
    (ext : ℝ → ℝ → ℝ → ℝ) : Prop where
  eqOn : ∀ x ∈ P.dom.closed, ∀ t ∈ I, ∀ zx, ext x t zx = P.stdFlux zx

theorem ql_solution_satisfies_external_residual {P I ext} (bridge : QLResidualEq P I ext)
    {x t z zt zx zxx : ℝ} (hx : x ∈ P.dom.interior) (ht : t ∈ I)
    (h : P.stdResidual x t z zt zx zxx = 0) : ext x t z zt zx zxx = 0 :=
  (bridge.eqOn x hx t ht z zt zx zxx).trans h

theorem ql_solution_satisfies_external_bc {P I extLeft extRight}
    (bridge : QLBoundaryEq P I extLeft extRight) {t l lx r rx : ℝ} (ht : t ∈ I)
    (hl : P.bcLeft.evalLeft l lx t = 0) (hr : P.bcRight.evalRight r rx t = 0) :
    extLeft l lx t = 0 ∧ extRight r rx t = 0 :=
  ⟨(bridge.left t ht l lx).trans hl, (bridge.right t ht r rx).trans hr⟩

theorem ql_flux_transfer {P I ext} (bridge : QLFluxEq P I ext)
    {x t zx q : ℝ} (hx : x ∈ P.dom.closed) (ht : t ∈ I) (h : P.stdFlux zx = q) :
    ext x t zx = q :=
  (bridge.eqOn x hx t ht zx).trans h

end M8aRobinQL

def M7a1D.Parabolic1DProblem.toQuasilinear (P : Parabolic1DProblem) :
    M8aRobinQL.QuasilinearParabolic1DProblem :=
  ⟨P.dom, P.timeMode, P.eps, P.heps, P.nu, P.hnu, fun x _ _ => P.drift x,
    P.reaction, P.source, P.bcLeft, P.bcRight⟩

namespace M8aRobinQL

theorem toQuasilinear_residual (P : Parabolic1DProblem) (x t z zt zx zxx : ℝ) :
    P.toQuasilinear.stdResidual x t z zt zx zxx = P.stdResidual x t z zt zx zxx := rfl

theorem toQuasilinear_boundary (P : Parabolic1DProblem) :
    P.toQuasilinear.bcLeft = P.bcLeft ∧ P.toQuasilinear.bcRight = P.bcRight := ⟨rfl, rfl⟩

theorem toQuasilinear_flux (P : Parabolic1DProblem) (zx : ℝ) :
    P.toQuasilinear.stdFlux zx = P.stdFlux zx := rfl

def IsQLWeakPeriodicSolution (P : QuasilinearParabolic1DProblem) (T : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ J : WeakParabolicPeriodicOn P.dom T u,
    (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (u x t) (J.ut x t) (J.ux x t) (J.uxx x t) = 0) ∧
    (∀ t, P.bcLeft.evalLeft (u P.dom.a t) (J.ux P.dom.a t) t = 0) ∧
    (∀ t, P.bcRight.evalRight (u P.dom.b t) (J.ux P.dom.b t) t = 0)

def IsQLClassicalPeriodicSolution (P : QuasilinearParabolic1DProblem) (T : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ J : ParabolicC21PeriodicOn P.dom T u,
    (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (u x t) (J.ut x t) (J.ux x t) (J.uxx x t) = 0) ∧
    (∀ t, P.bcLeft.evalLeft (u P.dom.a t) (J.ux P.dom.a t) t = 0) ∧
    (∀ t, P.bcRight.evalRight (u P.dom.b t) (J.ux P.dom.b t) t = 0)

def IsQLWeakWindowSolution (P : QuasilinearParabolic1DProblem) (t0 t1 : ℝ)
    (u : ℝ → ℝ → ℝ) (u0 : ℝ → ℝ) : Prop :=
  ∃ J : WeakParabolicWindowOn P.dom t0 t1 u,
    EqOn (fun x => u x t0) u0 P.dom.closed ∧
    (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1),
      P.stdResidual x t (u x t) (J.ut x t) ((J.space t ht).fx x) ((J.space t ht).fxx x) = 0) ∧
    (∀ t (ht : t ∈ Ioc t0 t1), P.bcLeft.evalLeft (u P.dom.a t) ((J.space t ht).fx P.dom.a) t = 0) ∧
    (∀ t (ht : t ∈ Ioc t0 t1), P.bcRight.evalRight (u P.dom.b t) ((J.space t ht).fx P.dom.b) t = 0)

theorem toQuasilinear_weakPeriodic_iff (P : Parabolic1DProblem) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsQLWeakPeriodicSolution P.toQuasilinear T u ↔ IsWeakPeriodicSolution P T u := Iff.rfl

theorem toQuasilinear_classicalPeriodic_iff (P : Parabolic1DProblem) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsQLClassicalPeriodicSolution P.toQuasilinear T u ↔ IsClassicalPeriodicSolution P T u := Iff.rfl

theorem toQuasilinear_weakWindow_iff (P : Parabolic1DProblem) (t0 t1 : ℝ)
    (u : ℝ → ℝ → ℝ) (u0 : ℝ → ℝ) :
    IsQLWeakWindowSolution P.toQuasilinear t0 t1 u u0 ↔ IsWeakWindowSolution P t0 t1 u u0 := Iff.rfl

def QuasilinearParabolic1DProblem.toUnitDomain (P : QuasilinearParabolic1DProblem) :
    QuasilinearParabolic1DProblem where
  dom := Domain1D.unit
  timeMode := P.timeMode
  eps := P.eps
  heps := P.heps
  nu := P.nu / P.dom.length ^ 2
  hnu := div_pos P.hnu (pow_pos P.dom.length_pos _)
  drift y t z := P.drift (P.dom.fromUnit y) t z / P.dom.length
  reaction := P.reaction ∘ P.dom.fromUnit
  source := P.source ∘ P.dom.fromUnit
  bcLeft := P.bcLeft.toUnitDomain P.dom
  bcRight := P.bcRight.toUnitDomain P.dom

private theorem scaled (p c q : ℝ) (hc : c ≠ 0) : p / c * (c * q) = p * q := by
  field_simp

theorem ql_pullback_residual_eq (P : QuasilinearParabolic1DProblem) (y t z zt zx zxx : ℝ) :
    P.toUnitDomain.stdResidual y t z zt (P.dom.length * zx) (P.dom.length ^ 2 * zxx) =
      P.stdResidual (P.dom.fromUnit y) t z zt zx zxx := by
  dsimp [QuasilinearParabolic1DProblem.toUnitDomain, QuasilinearParabolic1DProblem.stdResidual]
  rw [scaled _ _ _ (pow_ne_zero _ P.dom.length_pos.ne'), scaled _ _ _ P.dom.length_pos.ne']

theorem ql_pullback_bc_eq (P : QuasilinearParabolic1DProblem) (t l lx r rx : ℝ) :
    P.toUnitDomain.bcLeft.evalLeft l (P.dom.length * lx) t = P.bcLeft.evalLeft l lx t ∧
    P.toUnitDomain.bcRight.evalRight r (P.dom.length * rx) t = P.bcRight.evalRight r rx t := by
  dsimp [QuasilinearParabolic1DProblem.toUnitDomain, BoundaryOp1D.toUnitDomain,
    BoundaryOp1D.evalLeft, BoundaryOp1D.evalRight]
  rw [scaled _ _ _ P.dom.length_pos.ne', scaled _ _ _ P.dom.length_pos.ne']
  exact ⟨rfl, rfl⟩

/-- The normalized diffusive flux is the physical flux divided by the domain length. -/
theorem ql_pullback_flux_eq (P : QuasilinearParabolic1DProblem) (zx : ℝ) :
    P.toUnitDomain.stdFlux (P.dom.length * zx) = P.stdFlux zx / P.dom.length := by
  dsimp [QuasilinearParabolic1DProblem.toUnitDomain, QuasilinearParabolic1DProblem.stdFlux]
  field_simp [P.dom.length_pos.ne']

private def ununit (D : Domain1D) (x : ℝ) : ℝ := (x - D.a) / D.length

private theorem fromUnit_ununit (D : Domain1D) (x : ℝ) : D.fromUnit (ununit D x) = x := by
  unfold Domain1D.fromUnit ununit
  field_simp [D.length_pos.ne']
  ring

@[simp] private theorem ununit_left (D : Domain1D) : ununit D D.a = 0 := by
  simp [ununit]

@[simp] private theorem ununit_right (D : Domain1D) : ununit D D.b = 1 :=
  div_self D.length_pos.ne'

private theorem ununit_closed (D : Domain1D) : MapsTo (ununit D) D.closed Domain1D.unit.closed := by
  intro x hx
  change 0 ≤ ununit D x ∧ ununit D x ≤ 1
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) D.length_pos.le,
    (div_le_iff₀ D.length_pos).mpr (by simpa [Domain1D.length] using sub_le_sub_right hx.2 D.a)⟩

private theorem ununit_interior (D : Domain1D) :
    MapsTo (ununit D) D.interior Domain1D.unit.interior := by
  intro x hx
  change 0 < ununit D x ∧ ununit D x < 1
  exact ⟨div_pos (sub_pos.mpr hx.1) D.length_pos,
    (div_lt_iff₀ D.length_pos).mpr (by simpa [Domain1D.length] using sub_lt_sub_right hx.2 D.a)⟩

/-- The private chart is oriented: left and right traces are transported without a sign change. -/
private structure Chart (D E : Domain1D) where
  f : ℝ → ℝ
  scale : ℝ
  diff : ∀ x, HasDerivAt f scale x
  closed : MapsTo f D.closed E.closed
  interior : MapsTo f D.interior E.interior
  left : f D.a = E.a
  right : f D.b = E.b

private def into (D : Domain1D) : Chart Domain1D.unit D where
  f := D.fromUnit
  scale := D.length
  diff x := by
    have h := ((hasDerivAt_id x).const_mul D.length).const_add D.a
    rw [mul_one] at h
    exact h
  closed := D.fromUnit_mapsTo
  interior := D.fromUnit_mapsTo_interior
  left := D.fromUnit_zero
  right := D.fromUnit_one

private def outof (D : Domain1D) : Chart D Domain1D.unit where
  f := ununit D
  scale := D.length⁻¹
  diff x := by
    have h := ((hasDerivAt_id x).sub_const D.a).div_const D.length
    rw [one_div] at h
    exact h
  closed := ununit_closed D
  interior := ununit_interior D
  left := ununit_left D
  right := ununit_right D

private theorem chart_cont {D E : Domain1D} (A : Chart D E) {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (h : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (E.closed ×ˢ I)) :
    ContinuousOn (fun p : ℝ × ℝ => u (A.f p.1) p.2) (D.closed ×ˢ I) :=
  h.comp (Continuous.prodMk ((continuous_iff_continuousAt.mpr fun x =>
    (A.diff x).continuousAt).comp continuous_fst) continuous_snd).continuousOn
    (fun _ hx => ⟨A.closed hx.1, hx.2⟩)

private theorem chart_space1 {D E : Domain1D} (A : Chart D E) {f : ℝ → ℝ} {x d : ℝ}
    (h : HasDerivWithinAt f d E.closed (A.f x)) :
    HasDerivWithinAt (f ∘ A.f) (A.scale * d) D.closed x := by
  simpa only [mul_comm] using h.comp x (A.diff x).hasDerivWithinAt A.closed

private theorem chart_space2 {D E : Domain1D} (A : Chart D E) {f : ℝ → ℝ} {x d : ℝ}
    (h : HasDerivWithinAt f d E.closed (A.f x)) :
    HasDerivWithinAt (fun y => A.scale * f (A.f y)) (A.scale ^ 2 * d) D.closed x := by
  convert (chart_space1 A h).const_mul A.scale using 1 <;> first | rfl | ring

private def chart_space {D E : Domain1D} (A : Chart D E) {f : ℝ → ℝ} (J : SpaceJet2On E f) :
    SpaceJet2On D (f ∘ A.f) where
  fx x := A.scale * J.fx (A.f x)
  fxx x := A.scale ^ 2 * J.fxx (A.f x)
  interior_deriv x hx := by
    have h := J.interior_deriv _ (A.interior hx)
    refine ⟨?_, ?_⟩
    · simpa only [mul_comm] using h.1.comp x (A.diff x)
    · convert (h.2.comp x (A.diff x)).const_mul A.scale using 1 <;> first | rfl | ring
  left_deriv := chart_space1 A (A.left.symm ▸ J.left_deriv)
  right_deriv := chart_space1 A (A.right.symm ▸ J.right_deriv)

private def chart_weak {D E : Domain1D} (A : Chart D E) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (J : WeakParabolicPeriodicOn E T u) : WeakParabolicPeriodicOn D T (fun x => u (A.f x)) where
  periodic x hx := J.periodic (A.f x) (A.closed hx)
  continuous := chart_cont A J.continuous
  space t := chart_space A (J.space t)
  ut x := J.ut (A.f x)
  time x hx := J.time (A.f x) (A.interior hx)

private def chart_classical {D E : Domain1D} (A : Chart D E) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (J : ParabolicC21PeriodicOn E T u) : ParabolicC21PeriodicOn D T (fun x => u (A.f x)) where
  periodic x hx := J.periodic (A.f x) (A.closed hx)
  continuous := chart_cont A J.continuous
  ux x t := A.scale * J.ux (A.f x) t
  uxx x t := A.scale ^ 2 * J.uxx (A.f x) t
  ut x := J.ut (A.f x)
  continuous_ux := continuousOn_const.mul (chart_cont A J.continuous_ux)
  continuous_uxx := continuousOn_const.mul (chart_cont A J.continuous_uxx)
  continuous_ut := chart_cont A J.continuous_ut
  space1 x hx t := chart_space1 A (J.space1 (A.f x) (A.closed hx) t)
  space2 x hx t := chart_space2 A (J.space2 (A.f x) (A.closed hx) t)
  time x hx := J.time (A.f x) (A.closed hx)

private def chart_window {D E : Domain1D} (A : Chart D E) {t0 t1 : ℝ} {u : ℝ → ℝ → ℝ}
    (J : WeakParabolicWindowOn E t0 t1 u) : WeakParabolicWindowOn D t0 t1 (fun x => u (A.f x)) where
  continuous := chart_cont A J.continuous
  space t ht := chart_space A (J.space t ht)
  ut x := J.ut (A.f x)
  time x hx := J.time (A.f x) (A.interior hx)

private theorem ununit_pullback (D : Domain1D) (u : ℝ → ℝ → ℝ) :
    (fun x => pullbackFn D u (ununit D x)) = u := by
  funext x t
  simp [pullbackFn, fromUnit_ununit]

private theorem residual_back (P : QuasilinearParabolic1DProblem) (x t z zt zx zxx : ℝ) :
    P.stdResidual x t z zt (P.dom.length⁻¹ * zx) ((P.dom.length⁻¹) ^ 2 * zxx) =
      P.toUnitDomain.stdResidual (ununit P.dom x) t z zt zx zxx := by
  rw [← fromUnit_ununit P.dom x, ← ql_pullback_residual_eq]
  have hs : P.dom.length * (P.dom.length⁻¹ * zx) = zx := by
    field_simp [P.dom.length_pos.ne']
  have hss : P.dom.length ^ 2 * (P.dom.length⁻¹ ^ 2 * zxx) = zxx := by
    field_simp [P.dom.length_pos.ne']
  rw [hs, hss, fromUnit_ununit]

private theorem bc_back (P : QuasilinearParabolic1DProblem) (t l lx r rx : ℝ) :
    P.bcLeft.evalLeft l (P.dom.length⁻¹ * lx) t = P.toUnitDomain.bcLeft.evalLeft l lx t ∧
    P.bcRight.evalRight r (P.dom.length⁻¹ * rx) t = P.toUnitDomain.bcRight.evalRight r rx t := by
  obtain ⟨hl, hr⟩ := ql_pullback_bc_eq P t l (P.dom.length⁻¹ * lx) r (P.dom.length⁻¹ * rx)
  have hs (z : ℝ) : P.dom.length * (P.dom.length⁻¹ * z) = z := by field_simp [P.dom.length_pos.ne']
  exact ⟨by simpa only [hs] using hl.symm, by simpa only [hs] using hr.symm⟩

@[simp] private theorem unit_left (P : QuasilinearParabolic1DProblem) : P.toUnitDomain.dom.a = 0 := rfl

@[simp] private theorem unit_right (P : QuasilinearParabolic1DProblem) : P.toUnitDomain.dom.b = 1 := rfl

theorem isQLWeakPeriodicSolution_iff_toUnit (P : QuasilinearParabolic1DProblem) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsQLWeakPeriodicSolution P T u ↔
      IsQLWeakPeriodicSolution P.toUnitDomain T (pullbackFn P.dom u) := by
  constructor
  · rintro ⟨J, h, hl, hr⟩
    refine ⟨chart_weak (into P.dom) J, fun y hy t => ?_, fun t => ?_, fun t => ?_⟩
    · exact (ql_pullback_residual_eq P y t _ _ _ _).trans (h _ (P.dom.fromUnit_mapsTo_interior hy) t)
    · simpa only [chart_weak, WeakParabolicPeriodicOn.ux, chart_space, into, unit_left,
        pullbackFn, P.dom.fromUnit_zero] using
        (ql_pullback_bc_eq P t _ (J.ux P.dom.a t) 0 0).1.trans (hl t)
    · simpa only [chart_weak, WeakParabolicPeriodicOn.ux, chart_space, into, unit_right,
        pullbackFn, P.dom.fromUnit_one] using
        (ql_pullback_bc_eq P t 0 0 _ (J.ux P.dom.b t)).2.trans (hr t)
  · rintro ⟨J, h, hl, hr⟩
    have hb : IsQLWeakPeriodicSolution P T (fun x => pullbackFn P.dom u (ununit P.dom x)) := by
      refine ⟨chart_weak (outof P.dom) J, fun x hx t => ?_, fun t => ?_, fun t => ?_⟩
      · exact (residual_back P x t _ _ _ _).trans (h _ (ununit_interior P.dom hx) t)
      · simpa only [chart_weak, WeakParabolicPeriodicOn.ux, chart_space, outof, ununit_left, unit_left] using
          (bc_back P t _ (J.ux 0 t) 0 0).1.trans (hl t)
      · simpa only [chart_weak, WeakParabolicPeriodicOn.ux, chart_space, outof, ununit_right, unit_right] using
          (bc_back P t 0 0 _ (J.ux 1 t)).2.trans (hr t)
    simpa only [ununit_pullback] using hb

theorem isQLClassicalPeriodicSolution_iff_toUnit (P : QuasilinearParabolic1DProblem) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsQLClassicalPeriodicSolution P T u ↔
      IsQLClassicalPeriodicSolution P.toUnitDomain T (pullbackFn P.dom u) := by
  constructor
  · rintro ⟨J, h, hl, hr⟩
    refine ⟨chart_classical (into P.dom) J, fun y hy t => ?_, fun t => ?_, fun t => ?_⟩
    · exact (ql_pullback_residual_eq P y t _ _ _ _).trans (h _ (P.dom.fromUnit_mapsTo_interior hy) t)
    · simpa only [chart_classical, into, unit_left, pullbackFn, P.dom.fromUnit_zero] using
        (ql_pullback_bc_eq P t _ (J.ux P.dom.a t) 0 0).1.trans (hl t)
    · simpa only [chart_classical, into, unit_right, pullbackFn, P.dom.fromUnit_one] using
        (ql_pullback_bc_eq P t 0 0 _ (J.ux P.dom.b t)).2.trans (hr t)
  · rintro ⟨J, h, hl, hr⟩
    have hb : IsQLClassicalPeriodicSolution P T (fun x => pullbackFn P.dom u (ununit P.dom x)) := by
      refine ⟨chart_classical (outof P.dom) J, fun x hx t => ?_, fun t => ?_, fun t => ?_⟩
      · exact (residual_back P x t _ _ _ _).trans (h _ (ununit_interior P.dom hx) t)
      · simpa only [chart_classical, outof, ununit_left, unit_left] using
          (bc_back P t _ (J.ux 0 t) 0 0).1.trans (hl t)
      · simpa only [chart_classical, outof, ununit_right, unit_right] using
          (bc_back P t 0 0 _ (J.ux 1 t)).2.trans (hr t)
    simpa only [ununit_pullback] using hb

theorem isQLWeakWindowSolution_iff_toUnit (P : QuasilinearParabolic1DProblem) (t0 t1 : ℝ)
    (u : ℝ → ℝ → ℝ) (u0 : ℝ → ℝ) :
    IsQLWeakWindowSolution P t0 t1 u u0 ↔
      IsQLWeakWindowSolution P.toUnitDomain t0 t1 (pullbackFn P.dom u) (u0 ∘ P.dom.fromUnit) := by
  constructor
  · rintro ⟨J, hi, h, hl, hr⟩
    refine ⟨chart_window (into P.dom) J, pullback_init_eq hi, fun y hy t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩
    · exact (ql_pullback_residual_eq P y t _ _ _ _).trans (h _ (P.dom.fromUnit_mapsTo_interior hy) t ht)
    · simpa only [chart_window, chart_space, into, unit_left, pullbackFn, P.dom.fromUnit_zero] using
        (ql_pullback_bc_eq P t _ ((J.space t ht).fx P.dom.a) 0 0).1.trans (hl t ht)
    · simpa only [chart_window, chart_space, into, unit_right, pullbackFn, P.dom.fromUnit_one] using
        (ql_pullback_bc_eq P t 0 0 _ ((J.space t ht).fx P.dom.b)).2.trans (hr t ht)
  · rintro ⟨J, hi, h, hl, hr⟩
    have hb : IsQLWeakWindowSolution P t0 t1 (fun x => pullbackFn P.dom u (ununit P.dom x)) u0 := by
      refine ⟨chart_window (outof P.dom) J, fun x hx => ?_, fun x hx t ht => ?_,
        fun t ht => ?_, fun t ht => ?_⟩
      · exact (hi (ununit_closed P.dom hx)).trans (congrArg u0 (fromUnit_ununit P.dom x))
      · exact (residual_back P x t _ _ _ _).trans (h _ (ununit_interior P.dom hx) t ht)
      · simpa only [chart_window, chart_space, outof, ununit_left, unit_left] using
          (bc_back P t _ ((J.space t ht).fx 0) 0 0).1.trans (hl t ht)
      · simpa only [chart_window, chart_space, outof, ununit_right, unit_right] using
          (bc_back P t 0 0 _ ((J.space t ht).fx 1)).2.trans (hr t ht)
    simpa only [ununit_pullback] using hb

def reflectCoord (D : Domain1D) (x : ℝ) : ℝ := D.a + D.b - x

theorem reflectCoord_involutive (D : Domain1D) : Involutive (reflectCoord D) := by
  intro x
  unfold reflectCoord
  ring

def QuasilinearParabolic1DProblem.reflect (P : QuasilinearParabolic1DProblem) :
    QuasilinearParabolic1DProblem :=
  { P with
    drift := fun x t z => -P.drift (reflectCoord P.dom x) t z
    reaction := P.reaction ∘ reflectCoord P.dom
    source := P.source ∘ reflectCoord P.dom
    bcLeft := P.bcRight
    bcRight := P.bcLeft }

end M8aRobinQL

def M7a1D.Parabolic1DProblem.reflect (P : Parabolic1DProblem) : Parabolic1DProblem :=
  { P with
    drift := fun x => -P.drift (M8aRobinQL.reflectCoord P.dom x)
    reaction := P.reaction ∘ M8aRobinQL.reflectCoord P.dom
    source := P.source ∘ M8aRobinQL.reflectCoord P.dom
    bcLeft := P.bcRight
    bcRight := P.bcLeft }

namespace M8aRobinQL

theorem toQuasilinear_reflect (P : Parabolic1DProblem) :
    P.reflect.toQuasilinear = P.toQuasilinear.reflect := rfl

theorem ql_reflect_residual (P : QuasilinearParabolic1DProblem) (x t z zt zx zxx : ℝ) :
    P.reflect.stdResidual x t z zt (-zx) zxx = P.stdResidual (reflectCoord P.dom x) t z zt zx zxx := by
  simp [QuasilinearParabolic1DProblem.stdResidual, QuasilinearParabolic1DProblem.reflect]

theorem ql_reflect_boundary (P : QuasilinearParabolic1DProblem) (t l lx r rx : ℝ) :
    P.reflect.bcLeft.evalLeft r (-rx) t = P.bcRight.evalRight r rx t ∧
    P.reflect.bcRight.evalRight l (-lx) t = P.bcLeft.evalLeft l lx t := by
  simp [QuasilinearParabolic1DProblem.reflect, BoundaryOp1D.evalLeft, BoundaryOp1D.evalRight, sub_eq_add_neg]

theorem ql_reflect_flux (P : QuasilinearParabolic1DProblem) (zx : ℝ) :
    P.reflect.stdFlux (-zx) = -P.stdFlux zx := by
  simp [QuasilinearParabolic1DProblem.stdFlux, QuasilinearParabolic1DProblem.reflect]

structure MovingInterface1D where
  dom : Domain1D
  T : ℝ
  hT : 0 < T
  x0 : ℝ → ℝ
  x0' : ℝ → ℝ
  periodic : Periodic x0 T
  hasDeriv : ∀ t, HasDerivAt x0 (x0' t) t
  in_interior : ∀ t, x0 t ∈ dom.interior

def MovingInterface1D.leftLen (I : MovingInterface1D) (t : ℝ) : ℝ := I.x0 t - I.dom.a

def MovingInterface1D.rightLen (I : MovingInterface1D) (t : ℝ) : ℝ := I.dom.b - I.x0 t

theorem MovingInterface1D.leftLen_pos (I : MovingInterface1D) (t : ℝ) : 0 < I.leftLen t :=
  sub_pos.mpr (I.in_interior t).1

theorem MovingInterface1D.rightLen_pos (I : MovingInterface1D) (t : ℝ) : 0 < I.rightLen t :=
  sub_pos.mpr (I.in_interior t).2

theorem MovingInterface1D.continuous (I : MovingInterface1D) : Continuous I.x0 :=
  continuous_iff_continuousAt.mpr fun t => (I.hasDeriv t).continuousAt

theorem MovingInterface1D.exists_uniform_clearance (I : MovingInterface1D) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, d ≤ I.leftLen t ∧ d ≤ I.rightLen t := by
  let m := fun t => min (I.leftLen t) (I.rightLen t)
  have hc : Continuous m := (I.continuous.sub continuous_const).min (continuous_const.sub I.continuous)
  have hp : Periodic m I.T := by
    intro t
    simp only [m, MovingInterface1D.leftLen, MovingInterface1D.rightLen, I.periodic t]
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr I.hT.le) hc.continuousOn
  refine ⟨m s, lt_min (I.leftLen_pos s) (I.rightLen_pos s), fun t => le_min_iff.mp ?_⟩
  obtain ⟨t', ht', he⟩ := hp.exists_mem_Ico₀ I.hT t
  exact (hs (Ico_subset_Icc_self ht')).trans_eq he.symm

def MovingInterface1D.leftOpen (I : MovingInterface1D) (t : ℝ) : Set ℝ := Ioo I.dom.a (I.x0 t)

def MovingInterface1D.rightOpen (I : MovingInterface1D) (t : ℝ) : Set ℝ := Ioo (I.x0 t) I.dom.b

/-- The spatial regularity shared by periodic and window jets, at a single time. -/
structure TwoRegionMovingSpaceJet1D (I : MovingInterface1D) (t : ℝ) (f : ℝ → ℝ) where
  uxL : ℝ → ℝ
  uxxL : ℝ → ℝ
  uxR : ℝ → ℝ
  uxxR : ℝ → ℝ
  uxIfaceL : ℝ
  uxIfaceR : ℝ
  uxOuterL : ℝ
  uxOuterR : ℝ
  spaceL : ∀ x ∈ I.leftOpen t, HasDerivAt f (uxL x) x ∧ HasDerivAt uxL (uxxL x) x
  spaceR : ∀ x ∈ I.rightOpen t, HasDerivAt f (uxR x) x ∧ HasDerivAt uxR (uxxR x) x
  ifaceL : HasDerivWithinAt f uxIfaceL (Iic (I.x0 t)) (I.x0 t)
  ifaceR : HasDerivWithinAt f uxIfaceR (Ici (I.x0 t)) (I.x0 t)
  outerL : HasDerivWithinAt f uxOuterL (Ici I.dom.a) I.dom.a
  outerR : HasDerivWithinAt f uxOuterR (Iic I.dom.b) I.dom.b

structure TwoRegionMovingPeriodicJet1D (I : MovingInterface1D) (u : ℝ → ℝ → ℝ) where
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (I.dom.closed ×ˢ univ)
  periodic : ∀ x ∈ I.dom.closed, Periodic (u x) I.T
  space : ∀ t, TwoRegionMovingSpaceJet1D I t (fun x => u x t)
  utL : ℝ → ℝ → ℝ
  utR : ℝ → ℝ → ℝ
  timeL : ∀ t, ∀ x ∈ I.leftOpen t, HasDerivAt (u x) (utL x t) t
  timeR : ∀ t, ∀ x ∈ I.rightOpen t, HasDerivAt (u x) (utR x t) t

structure TwoRegionMovingWindowJet1D (I : MovingInterface1D) (t0 t1 : ℝ)
    (u : ℝ → ℝ → ℝ) where
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (I.dom.closed ×ˢ Icc t0 t1)
  space : ∀ t ∈ Ioc t0 t1, TwoRegionMovingSpaceJet1D I t (fun x => u x t)
  utL : ℝ → ℝ → ℝ
  utR : ℝ → ℝ → ℝ
  timeL : ∀ t ∈ Ioc t0 t1, ∀ x ∈ I.leftOpen t, HasDerivWithinAt (u x) (utL x t) (Icc t0 t1) t
  timeR : ∀ t ∈ Ioc t0 t1, ∀ x ∈ I.rightOpen t, HasDerivWithinAt (u x) (utR x t) (Icc t0 t1) t

structure TwoRegionTransmissionProblem1D where
  iface : MovingInterface1D
  eps : ℝ
  heps : 0 < eps
  nuL : ℝ
  nuR : ℝ
  hnuL : 0 < nuL
  hnuR : 0 < nuR
  driftL : ℝ → ℝ → ℝ → ℝ
  driftR : ℝ → ℝ → ℝ → ℝ
  reactionL : ℝ → ℝ → ℝ → ℝ
  reactionR : ℝ → ℝ → ℝ → ℝ
  sourceL : ℝ → ℝ → ℝ
  sourceR : ℝ → ℝ → ℝ
  bcLeft : BoundaryOp1D
  bcRight : BoundaryOp1D
  fluxJumpTarget : ℝ → ℝ

def TwoRegionTransmissionProblem1D.leftResidual (P : TwoRegionTransmissionProblem1D)
    (x t z zt zx zxx : ℝ) : ℝ :=
  zt - P.nuL * zxx + P.driftL x t z * zx + P.reactionL x t z - P.sourceL x t

def TwoRegionTransmissionProblem1D.rightResidual (P : TwoRegionTransmissionProblem1D)
    (x t z zt zx zxx : ℝ) : ℝ :=
  zt - P.nuR * zxx + P.driftR x t z * zx + P.reactionR x t z - P.sourceR x t

def TwoRegionTransmissionProblem1D.fluxJumpResidual (P : TwoRegionTransmissionProblem1D)
    (uxL uxR t : ℝ) : ℝ := P.nuR * uxR - P.nuL * uxL - P.fluxJumpTarget t

def IsTwoRegionPeriodicSolution (P : TwoRegionTransmissionProblem1D) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ J : TwoRegionMovingPeriodicJet1D P.iface u,
    (∀ t, ∀ x ∈ P.iface.leftOpen t,
      P.leftResidual x t (u x t) (J.utL x t) ((J.space t).uxL x) ((J.space t).uxxL x) = 0) ∧
    (∀ t, ∀ x ∈ P.iface.rightOpen t,
      P.rightResidual x t (u x t) (J.utR x t) ((J.space t).uxR x) ((J.space t).uxxR x) = 0) ∧
    (∀ t, P.bcLeft.evalLeft (u P.iface.dom.a t) (J.space t).uxOuterL t = 0) ∧
    (∀ t, P.bcRight.evalRight (u P.iface.dom.b t) (J.space t).uxOuterR t = 0) ∧
    (∀ t, P.fluxJumpResidual (J.space t).uxIfaceL (J.space t).uxIfaceR t = 0)

def IsTwoRegionWindowSolution (P : TwoRegionTransmissionProblem1D) (t0 t1 : ℝ)
    (u : ℝ → ℝ → ℝ) (u0 : ℝ → ℝ) : Prop :=
  ∃ J : TwoRegionMovingWindowJet1D P.iface t0 t1 u,
    EqOn (fun x => u x t0) u0 P.iface.dom.closed ∧
    (∀ t (ht : t ∈ Ioc t0 t1), ∀ x ∈ P.iface.leftOpen t,
      P.leftResidual x t (u x t) (J.utL x t) ((J.space t ht).uxL x) ((J.space t ht).uxxL x) = 0) ∧
    (∀ t (ht : t ∈ Ioc t0 t1), ∀ x ∈ P.iface.rightOpen t,
      P.rightResidual x t (u x t) (J.utR x t) ((J.space t ht).uxR x) ((J.space t ht).uxxR x) = 0) ∧
    (∀ t (ht : t ∈ Ioc t0 t1), P.bcLeft.evalLeft (u P.iface.dom.a t) (J.space t ht).uxOuterL t = 0) ∧
    (∀ t (ht : t ∈ Ioc t0 t1), P.bcRight.evalRight (u P.iface.dom.b t) (J.space t ht).uxOuterR t = 0) ∧
    (∀ t (ht : t ∈ Ioc t0 t1), P.fluxJumpResidual (J.space t ht).uxIfaceL (J.space t ht).uxIfaceR t = 0)

def leftFromUnit (I : MovingInterface1D) (ξ t : ℝ) : ℝ := I.dom.a + I.leftLen t * ξ

def leftToUnit (I : MovingInterface1D) (x t : ℝ) : ℝ := (x - I.dom.a) / I.leftLen t

def rightFromUnit (I : MovingInterface1D) (ξ t : ℝ) : ℝ := I.x0 t + I.rightLen t * ξ

def rightToUnit (I : MovingInterface1D) (x t : ℝ) : ℝ := (x - I.x0 t) / I.rightLen t

theorem leftFromUnit_leftToUnit (I : MovingInterface1D) (x t : ℝ) :
    leftFromUnit I (leftToUnit I x t) t = x := by
  unfold leftFromUnit leftToUnit
  field_simp [(I.leftLen_pos t).ne']
  ring

theorem leftToUnit_leftFromUnit (I : MovingInterface1D) (ξ t : ℝ) :
    leftToUnit I (leftFromUnit I ξ t) t = ξ := by
  unfold leftFromUnit leftToUnit
  field_simp [(I.leftLen_pos t).ne']
  ring

theorem rightFromUnit_rightToUnit (I : MovingInterface1D) (x t : ℝ) :
    rightFromUnit I (rightToUnit I x t) t = x := by
  unfold rightFromUnit rightToUnit
  field_simp [(I.rightLen_pos t).ne']
  ring

theorem rightToUnit_rightFromUnit (I : MovingInterface1D) (ξ t : ℝ) :
    rightToUnit I (rightFromUnit I ξ t) t = ξ := by
  unfold rightFromUnit rightToUnit
  field_simp [(I.rightLen_pos t).ne']
  ring

private def leftDomain (I : MovingInterface1D) (t : ℝ) : Domain1D :=
  ⟨I.dom.a, I.x0 t, (I.in_interior t).1⟩

private def rightDomain (I : MovingInterface1D) (t : ℝ) : Domain1D :=
  ⟨I.x0 t, I.dom.b, (I.in_interior t).2⟩

theorem leftFromUnit_mapsTo (I : MovingInterface1D) (t : ℝ) :
    MapsTo (fun ξ => leftFromUnit I ξ t) (Icc 0 1) (Icc I.dom.a (I.x0 t)) :=
  (leftDomain I t).fromUnit_mapsTo

theorem rightFromUnit_mapsTo (I : MovingInterface1D) (t : ℝ) :
    MapsTo (fun ξ => rightFromUnit I ξ t) (Icc 0 1) (Icc (I.x0 t) I.dom.b) :=
  (rightDomain I t).fromUnit_mapsTo

theorem leftFromUnit_mapsTo_interior (I : MovingInterface1D) (t : ℝ) :
    MapsTo (fun ξ => leftFromUnit I ξ t) (Ioo 0 1) (I.leftOpen t) :=
  (leftDomain I t).fromUnit_mapsTo_interior

theorem rightFromUnit_mapsTo_interior (I : MovingInterface1D) (t : ℝ) :
    MapsTo (fun ξ => rightFromUnit I ξ t) (Ioo 0 1) (I.rightOpen t) :=
  (rightDomain I t).fromUnit_mapsTo_interior

theorem leftPullback_space {I : MovingInterface1D} {f : ℝ → ℝ} {t ξ : ℝ}
    (J : TwoRegionMovingSpaceJet1D I t f) (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => f (leftFromUnit I y t))
      (I.leftLen t * J.uxL (leftFromUnit I ξ t)) ξ ∧
    HasDerivAt (fun y => I.leftLen t * J.uxL (leftFromUnit I y t))
      (I.leftLen t ^ 2 * J.uxxL (leftFromUnit I ξ t)) ξ := by
  have h := J.spaceL _ (leftFromUnit_mapsTo_interior I t hξ)
  have hd : HasDerivAt (fun y => leftFromUnit I y t) (I.leftLen t) ξ :=
    (into (leftDomain I t)).diff ξ
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm, Function.comp_def] using h.1.comp ξ hd
  · convert (h.2.comp ξ hd).const_mul (I.leftLen t) using 1 <;> first | rfl | ring

theorem rightPullback_space {I : MovingInterface1D} {f : ℝ → ℝ} {t ξ : ℝ}
    (J : TwoRegionMovingSpaceJet1D I t f) (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => f (rightFromUnit I y t))
      (I.rightLen t * J.uxR (rightFromUnit I ξ t)) ξ ∧
    HasDerivAt (fun y => I.rightLen t * J.uxR (rightFromUnit I y t))
      (I.rightLen t ^ 2 * J.uxxR (rightFromUnit I ξ t)) ξ := by
  have h := J.spaceR _ (rightFromUnit_mapsTo_interior I t hξ)
  have hd : HasDerivAt (fun y => rightFromUnit I y t) (I.rightLen t) ξ :=
    (into (rightDomain I t)).diff ξ
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm, Function.comp_def] using h.1.comp ξ hd
  · convert (h.2.comp ξ hd).const_mul (I.rightLen t) using 1 <;> first | rfl | ring

private theorem leftFromUnit_time (I : MovingInterface1D) (ξ t : ℝ) :
    HasDerivAt (leftFromUnit I ξ) (I.x0' t * ξ) t :=
  (((I.hasDeriv t).sub_const I.dom.a).mul_const ξ).const_add I.dom.a

private theorem rightFromUnit_time (I : MovingInterface1D) (ξ t : ℝ) :
    HasDerivAt (rightFromUnit I ξ) ((1 - ξ) * I.x0' t) t := by
  have h := (I.hasDeriv t).add (((I.hasDeriv t).const_sub I.dom.b).mul_const ξ)
  convert h using 1 <;> first | rfl | ring

/-- The spatial and temporal components of a joint first differential. -/
def spaceTimeDifferential (zx zt : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  zx • ContinuousLinearMap.fst ℝ ℝ ℝ + zt • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem moving_time_within {u : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {t v zx zt : ℝ} {S : Set ℝ} (hf : HasDerivAt f v t)
    (hu : HasFDerivWithinAt (fun p : ℝ × ℝ => u p.1 p.2) (spaceTimeDifferential zx zt)
      (univ ×ˢ S) (f t, t)) :
    HasDerivWithinAt (fun s => u (f s) s) (zt + zx * v) S t := by
  have hc := (hf.hasDerivWithinAt (s := S)).prodMk (hasDerivAt_id t).hasDerivWithinAt
  have hd := hu.comp_hasDerivWithinAt_of_eq t hc (fun _ hs => ⟨mem_univ _, hs⟩) rfl
  simpa [spaceTimeDifferential, add_comm, smul_eq_mul, Function.comp_def] using hd

/-- The time chain rule needs a joint differential, not just the two partial derivatives. -/
theorem leftPullback_timeWithin {I : MovingInterface1D} {u : ℝ → ℝ → ℝ} {ξ t zx zt : ℝ}
    {S : Set ℝ}
    (hu : HasFDerivWithinAt (fun p : ℝ × ℝ => u p.1 p.2) (spaceTimeDifferential zx zt)
      (univ ×ˢ S) (leftFromUnit I ξ t, t)) :
    HasDerivWithinAt (fun s => u (leftFromUnit I ξ s) s) (zt + zx * (I.x0' t * ξ)) S t :=
  moving_time_within (leftFromUnit_time I ξ t) hu

theorem rightPullback_timeWithin {I : MovingInterface1D} {u : ℝ → ℝ → ℝ} {ξ t zx zt : ℝ}
    {S : Set ℝ}
    (hu : HasFDerivWithinAt (fun p : ℝ × ℝ => u p.1 p.2) (spaceTimeDifferential zx zt)
      (univ ×ˢ S) (rightFromUnit I ξ t, t)) :
    HasDerivWithinAt (fun s => u (rightFromUnit I ξ s) s) (zt + zx * ((1 - ξ) * I.x0' t)) S t :=
  moving_time_within (rightFromUnit_time I ξ t) hu

theorem leftPullback_time {I : MovingInterface1D} {u : ℝ → ℝ → ℝ} {ξ t zx zt : ℝ}
    (hu : HasFDerivAt (fun p : ℝ × ℝ => u p.1 p.2) (spaceTimeDifferential zx zt)
      (leftFromUnit I ξ t, t)) :
    HasDerivAt (fun s => u (leftFromUnit I ξ s) s) (zt + zx * (I.x0' t * ξ)) t :=
  hasDerivWithinAt_univ.mp (leftPullback_timeWithin hu.hasFDerivWithinAt)

theorem rightPullback_time {I : MovingInterface1D} {u : ℝ → ℝ → ℝ} {ξ t zx zt : ℝ}
    (hu : HasFDerivAt (fun p : ℝ × ℝ => u p.1 p.2) (spaceTimeDifferential zx zt)
      (rightFromUnit I ξ t, t)) :
    HasDerivAt (fun s => u (rightFromUnit I ξ s) s) (zt + zx * ((1 - ξ) * I.x0' t)) t :=
  hasDerivWithinAt_univ.mp (rightPullback_timeWithin hu.hasFDerivWithinAt)

/-- Fixed unit interval; diffusion remains time dependent while physical time is unchanged. -/
def TwoRegionTransmissionProblem1D.leftUnitResidual (P : TwoRegionTransmissionProblem1D)
    (ξ t z zt zξ zξξ : ℝ) : ℝ :=
  let L := P.iface.leftLen t
  let x := leftFromUnit P.iface ξ t
  zt - (P.nuL / L ^ 2) * zξξ + (P.driftL x t z / L - (P.iface.x0' t * ξ) / L) * zξ +
    P.reactionL x t z - P.sourceL x t

def TwoRegionTransmissionProblem1D.rightUnitResidual (P : TwoRegionTransmissionProblem1D)
    (ξ t z zt zξ zξξ : ℝ) : ℝ :=
  let L := P.iface.rightLen t
  let x := rightFromUnit P.iface ξ t
  zt - (P.nuR / L ^ 2) * zξξ + (P.driftR x t z / L - ((1 - ξ) * P.iface.x0' t) / L) * zξ +
    P.reactionR x t z - P.sourceR x t

theorem leftPullback_residual_eq (P : TwoRegionTransmissionProblem1D) (ξ t z zt zx zxx : ℝ) :
    P.leftUnitResidual ξ t z (zt + zx * (P.iface.x0' t * ξ))
      (P.iface.leftLen t * zx) (P.iface.leftLen t ^ 2 * zxx) =
    P.leftResidual (leftFromUnit P.iface ξ t) t z zt zx zxx := by
  dsimp [TwoRegionTransmissionProblem1D.leftUnitResidual, TwoRegionTransmissionProblem1D.leftResidual]
  rw [sub_mul, scaled _ _ _ (pow_ne_zero _ (P.iface.leftLen_pos t).ne'),
    scaled _ _ _ (P.iface.leftLen_pos t).ne', scaled _ _ _ (P.iface.leftLen_pos t).ne']
  ring

theorem rightPullback_residual_eq (P : TwoRegionTransmissionProblem1D) (ξ t z zt zx zxx : ℝ) :
    P.rightUnitResidual ξ t z (zt + zx * ((1 - ξ) * P.iface.x0' t))
      (P.iface.rightLen t * zx) (P.iface.rightLen t ^ 2 * zxx) =
    P.rightResidual (rightFromUnit P.iface ξ t) t z zt zx zxx := by
  dsimp [TwoRegionTransmissionProblem1D.rightUnitResidual, TwoRegionTransmissionProblem1D.rightResidual]
  rw [← sub_div, scaled _ _ _ (pow_ne_zero _ (P.iface.rightLen_pos t).ne'),
    scaled _ _ _ (P.iface.rightLen_pos t).ne']
  ring

end M8aRobinQL


