/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.Router.Catalog

/-! Data, residuals and transformations for two coupled scalar equations on an interval. -/

namespace M8bCoupledRoots

open M7a1D Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-- `N` denotes nonincreasing cross-reaction in the residual `-ν u″ + b u′ + f`;
    `P` denotes nondecreasing. Distinct tags need not have disjoint weak sign predicates. -/
inductive QuasimonotoneKind
  | cooperativeNN
  | antitoneFlipPP
  | mixedNP
  | mixedPN
  deriving DecidableEq

/-- Component reflection reverses both weak cross signs. -/
def QuasimonotoneKind.flip : QuasimonotoneKind → QuasimonotoneKind
  | .cooperativeNN => .antitoneFlipPP
  | .antitoneFlipPP => .cooperativeNN
  | .mixedNP => .mixedPN
  | .mixedPN => .mixedNP

theorem QuasimonotoneKind.flip_involutive : Function.Involutive QuasimonotoneKind.flip := by
  intro k
  cases k <;> rfl

theorem QuasimonotoneKind.tags_distinct :
    List.Nodup [cooperativeNN, antitoneFlipPP, mixedNP, mixedPN] := by decide

/-- The order predicates are weak; a reaction independent of the crossed argument
    satisfies both monotonicity directions. -/
def QuasimonotoneKind.Holds : QuasimonotoneKind → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | .cooperativeNN, p, q => Antitone p ∧ Antitone q
  | .antitoneFlipPP, p, q => Monotone p ∧ Monotone q
  | .mixedNP, p, q => Antitone p ∧ Monotone q
  | .mixedPN, p, q => Monotone p ∧ Antitone q

theorem QuasimonotoneKind.holds_flip_iff (k : QuasimonotoneKind) (p q : ℝ → ℝ) :
    k.flip.Holds (fun v => p (-v)) (fun u => -q u) ↔ k.Holds p q := by
  have pN : Antitone (fun v => p (-v)) ↔ Monotone p := by
    constructor
    · intro h a b hab
      simpa only [neg_neg] using h (neg_le_neg hab)
    · intro h a b hab
      exact h (neg_le_neg hab)
  have pP : Monotone (fun v => p (-v)) ↔ Antitone p := by
    constructor
    · intro h a b hab
      simpa only [neg_neg] using h (neg_le_neg hab)
    · intro h a b hab
      exact h (neg_le_neg hab)
  have qN : Antitone (fun u => -q u) ↔ Monotone q := by
    constructor
    · intro h a b hab
      exact neg_le_neg_iff.mp (h hab)
    · intro h a b hab
      exact neg_le_neg (h hab)
  have qP : Monotone (fun u => -q u) ↔ Antitone q := by
    constructor
    · intro h a b hab
      exact neg_le_neg_iff.mp (h hab)
    · intro h a b hab
      exact neg_le_neg (h hab)
  cases k <;> simp only [flip, Holds, pN, pP, qN, qP]

structure EllipticCoupled1DProblem where
  dom : Domain1D
  nu1 : ℝ
  nu2 : ℝ
  hnu1 : 0 < nu1
  hnu2 : 0 < nu2
  drift1 : ℝ → ℝ
  drift2 : ℝ → ℝ
  f1 : ℝ → ℝ → ℝ → ℝ
  f2 : ℝ → ℝ → ℝ → ℝ
  bcLeft1 : BoundaryOp1D
  bcRight1 : BoundaryOp1D
  bcLeft2 : BoundaryOp1D
  bcRight2 : BoundaryOp1D

def EllipticCoupled1DProblem.residual1 (P : EllipticCoupled1DProblem) (x u v ux uxx : ℝ) : ℝ :=
  -P.nu1 * uxx + P.drift1 x * ux + P.f1 x u v

def EllipticCoupled1DProblem.residual2 (P : EllipticCoupled1DProblem) (x u v vx vxx : ℝ) : ℝ :=
  -P.nu2 * vxx + P.drift2 x * vx + P.f2 x u v

def EllipticCoupled1DProblem.HasKind (P : EllipticCoupled1DProblem) (k : QuasimonotoneKind) : Prop :=
  ∀ x ∈ P.dom.interior, ∀ u v, k.Holds (P.f1 x u) (fun u' => P.f2 x u' v)

/-- The stationary trace data are evaluated at time zero. -/
structure CoupledEllipticEquations (P : EllipticCoupled1DProblem) {u v : ℝ → ℝ}
    (J : SpaceJet2On P.dom u) (K : SpaceJet2On P.dom v) : Prop where
  interior1 : ∀ x ∈ P.dom.interior, P.residual1 x (u x) (v x) (J.fx x) (J.fxx x) = 0
  interior2 : ∀ x ∈ P.dom.interior, P.residual2 x (u x) (v x) (K.fx x) (K.fxx x) = 0
  left1 : P.bcLeft1.evalLeft (u P.dom.a) (J.fx P.dom.a) 0 = 0
  right1 : P.bcRight1.evalRight (u P.dom.b) (J.fx P.dom.b) 0 = 0
  left2 : P.bcLeft2.evalLeft (v P.dom.a) (K.fx P.dom.a) 0 = 0
  right2 : P.bcRight2.evalRight (v P.dom.b) (K.fx P.dom.b) 0 = 0

def IsCoupledEllipticSolution (P : EllipticCoupled1DProblem) (u v : ℝ → ℝ) : Prop :=
  ∃ (J : SpaceJet2On P.dom u) (K : SpaceJet2On P.dom v), CoupledEllipticEquations P J K

def IsStrongCoupledEllipticSolution (P : EllipticCoupled1DProblem) (u v : ℝ → ℝ) : Prop :=
  ∃ (J : StrongSpaceC2On P.dom u) (K : StrongSpaceC2On P.dom v),
    CoupledEllipticEquations P J.toSpaceJet2On K.toSpaceJet2On

theorem IsStrongCoupledEllipticSolution.toWeak {P u v} (h : IsStrongCoupledEllipticSolution P u v) :
    IsCoupledEllipticSolution P u v :=
  let ⟨J, K, eq⟩ := h
  ⟨J.toSpaceJet2On, K.toSpaceJet2On, eq⟩

theorem QuasimonotoneKind.holds_const (k : QuasimonotoneKind) (p q : ℝ) :
    k.Holds (fun _ => p) (fun _ => q) := by
  cases k <;> exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩

/-- Change the sign of the prescribed trace without changing its Robin coefficients. -/
def negateBoundary (B : BoundaryOp1D) : BoundaryOp1D := {B with g := fun t => -B.g t}

private theorem negateBoundary_left (B : BoundaryOp1D) (z zx t : ℝ) :
    (negateBoundary B).evalLeft (-z) (-zx) t = -B.evalLeft z zx t := by
  simp [negateBoundary, BoundaryOp1D.evalLeft]
  ring

private theorem negateBoundary_right (B : BoundaryOp1D) (z zx t : ℝ) :
    (negateBoundary B).evalRight (-z) (-zx) t = -B.evalRight z zx t := by
  simp [negateBoundary, BoundaryOp1D.evalRight]
  ring

private def negateSpaceJet {D u} (J : SpaceJet2On D u) : SpaceJet2On D (fun x => -u x) where
  fx x := -J.fx x
  fxx x := -J.fxx x
  interior_deriv x hx := ⟨(J.interior_deriv x hx).1.neg, (J.interior_deriv x hx).2.neg⟩
  left_deriv := J.left_deriv.neg
  right_deriv := J.right_deriv.neg

def EllipticCoupled1DProblem.flipSecondComponent (P : EllipticCoupled1DProblem) :
    EllipticCoupled1DProblem :=
  { P with
    f1 := fun x u v => P.f1 x u (-v)
    f2 := fun x u v => -P.f2 x u (-v)
    bcLeft2 := negateBoundary P.bcLeft2
    bcRight2 := negateBoundary P.bcRight2 }

@[simp] theorem EllipticCoupled1DProblem.flipSecondComponent_twice (P : EllipticCoupled1DProblem) :
    P.flipSecondComponent.flipSecondComponent = P := by
  cases P
  simp [flipSecondComponent, negateBoundary]

theorem EllipticCoupled1DProblem.hasKind_flip_iff (P : EllipticCoupled1DProblem) (k : QuasimonotoneKind) :
    P.flipSecondComponent.HasKind k.flip ↔ P.HasKind k := by
  constructor
  · intro h x hx u v
    exact (k.holds_flip_iff (P.f1 x u) (fun z => P.f2 x z v)).mp
      (by simpa only [flipSecondComponent, neg_neg] using h x hx u (-v))
  · intro h x hx u v
    exact (k.holds_flip_iff (P.f1 x u) (fun z => P.f2 x z (-v))).mpr (h x hx u (-v))

private theorem elliptic_solution_flip {P u v} (h : IsCoupledEllipticSolution P u v) :
    IsCoupledEllipticSolution P.flipSecondComponent u (fun x => -v x) := by
  obtain ⟨J, K, E⟩ := h
  refine ⟨J, negateSpaceJet K, ⟨?_, ?_, E.left1, E.right1, ?_, ?_⟩⟩
  · intro x hx
    simpa [EllipticCoupled1DProblem.residual1, EllipticCoupled1DProblem.flipSecondComponent] using E.interior1 x hx
  · intro x hx
    have he := E.interior2 x hx
    simp only [EllipticCoupled1DProblem.residual2] at he
    simp only [EllipticCoupled1DProblem.residual2, EllipticCoupled1DProblem.flipSecondComponent,
      negateSpaceJet, neg_neg]
    linarith
  · simpa only [EllipticCoupled1DProblem.flipSecondComponent, negateSpaceJet, negateBoundary_left,
      neg_eq_zero] using E.left2
  · simpa only [EllipticCoupled1DProblem.flipSecondComponent, negateSpaceJet, negateBoundary_right,
      neg_eq_zero] using E.right2

theorem isCoupledEllipticSolution_flip_iff {P u v} :
    IsCoupledEllipticSolution P.flipSecondComponent u (fun x => -v x) ↔
    IsCoupledEllipticSolution P u v := by
  constructor
  · intro h
    simpa only [EllipticCoupled1DProblem.flipSecondComponent_twice, neg_neg] using elliptic_solution_flip h
  · exact elliptic_solution_flip

def EllipticCoupled1DProblem.toUnitDomain (P : EllipticCoupled1DProblem) :
    EllipticCoupled1DProblem where
  dom := Domain1D.unit
  nu1 := P.nu1 / P.dom.length ^ 2
  nu2 := P.nu2 / P.dom.length ^ 2
  hnu1 := div_pos P.hnu1 (pow_pos P.dom.length_pos _)
  hnu2 := div_pos P.hnu2 (pow_pos P.dom.length_pos _)
  drift1 y := P.drift1 (P.dom.fromUnit y) / P.dom.length
  drift2 y := P.drift2 (P.dom.fromUnit y) / P.dom.length
  f1 := P.f1 ∘ P.dom.fromUnit
  f2 := P.f2 ∘ P.dom.fromUnit
  bcLeft1 := P.bcLeft1.toUnitDomain P.dom
  bcRight1 := P.bcRight1.toUnitDomain P.dom
  bcLeft2 := P.bcLeft2.toUnitDomain P.dom
  bcRight2 := P.bcRight2.toUnitDomain P.dom

private theorem scaled_left (D : Domain1D) (B : BoundaryOp1D) (u ux t : ℝ) :
    (B.toUnitDomain D).evalLeft u (D.length * ux) t = B.evalLeft u ux t := by
  unfold BoundaryOp1D.toUnitDomain BoundaryOp1D.evalLeft
  field_simp [D.length_pos.ne']

private theorem scaled_right (D : Domain1D) (B : BoundaryOp1D) (u ux t : ℝ) :
    (B.toUnitDomain D).evalRight u (D.length * ux) t = B.evalRight u ux t := by
  unfold BoundaryOp1D.toUnitDomain BoundaryOp1D.evalRight
  field_simp [D.length_pos.ne']

theorem EllipticCoupled1DProblem.pullback_residual1 (P : EllipticCoupled1DProblem)
    (y u v ux uxx : ℝ) :
    P.toUnitDomain.residual1 y u v (P.dom.length * ux) (P.dom.length ^ 2 * uxx) =
      P.residual1 (P.dom.fromUnit y) u v ux uxx := by
  unfold toUnitDomain residual1
  dsimp
  field_simp [P.dom.length_pos.ne']

theorem EllipticCoupled1DProblem.pullback_residual2 (P : EllipticCoupled1DProblem)
    (y u v vx vxx : ℝ) :
    P.toUnitDomain.residual2 y u v (P.dom.length * vx) (P.dom.length ^ 2 * vxx) =
      P.residual2 (P.dom.fromUnit y) u v vx vxx := by
  unfold toUnitDomain residual2
  dsimp
  field_simp [P.dom.length_pos.ne']

private def reindexSpaceJet {D f g} (J : SpaceJet2On D f) (h : f = g) : SpaceJet2On D g where
  fx := J.fx
  fxx := J.fxx
  interior_deriv x hx := ⟨h ▸ (J.interior_deriv x hx).1, (J.interior_deriv x hx).2⟩
  left_deriv := h ▸ J.left_deriv
  right_deriv := h ▸ J.right_deriv

theorem isCoupledEllipticSolution_toUnit_iff {P u v} :
    IsCoupledEllipticSolution P.toUnitDomain (u ∘ P.dom.fromUnit) (v ∘ P.dom.fromUnit) ↔
    IsCoupledEllipticSolution P u v := by
  constructor
  · rintro ⟨J, K, E⟩
    have f (w : ℝ → ℝ) : (w ∘ P.dom.fromUnit) ∘ M7Full.domainToUnit P.dom = w := by
      funext x
      simp
    let U : SpaceJet2On P.dom u := reindexSpaceJet (M7Full.SpaceJet2On.fromUnit J) (f u)
    let V : SpaceJet2On P.dom v := reindexSpaceJet (M7Full.SpaceJet2On.fromUnit K) (f v)
    have Ux (x : ℝ) : U.fx x = P.dom.length⁻¹ * J.fx (M7Full.domainToUnit P.dom x) := rfl
    have Uxx (x : ℝ) : U.fxx x = (P.dom.length⁻¹)^2 * J.fxx (M7Full.domainToUnit P.dom x) := rfl
    have Vx (x : ℝ) : V.fx x = P.dom.length⁻¹ * K.fx (M7Full.domainToUnit P.dom x) := rfl
    have Vxx (x : ℝ) : V.fxx x = (P.dom.length⁻¹)^2 * K.fxx (M7Full.domainToUnit P.dom x) := rfl
    have hlen := P.dom.length_pos.ne'
    have scale1 (r : ℝ) : P.dom.length * (P.dom.length⁻¹ * r) = r := by
      rw [← mul_assoc, mul_inv_cancel₀ hlen, one_mul]
    have scale2 (r : ℝ) : P.dom.length ^ 2 * (P.dom.length⁻¹ ^ 2 * r) = r := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlen, one_pow, one_mul]
    refine ⟨U, V, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x hx
      have e := E.interior1 _ (M7Full.toUnit_mapsTo_interior P.dom hx)
      rw [← M7Full.fromUnit_toUnit P.dom x, ← P.pullback_residual1]
      simpa only [M7Full.fromUnit_toUnit, Ux, Uxx, scale1, scale2, Function.comp_apply] using e
    · intro x hx
      have e := E.interior2 _ (M7Full.toUnit_mapsTo_interior P.dom hx)
      rw [← M7Full.fromUnit_toUnit P.dom x, ← P.pullback_residual2]
      simpa only [M7Full.fromUnit_toUnit, Vx, Vxx, scale1, scale2, Function.comp_apply] using e
    · rw [← scaled_left P.dom, Ux, scale1, M7Full.toUnit_a]
      simpa only [EllipticCoupled1DProblem.toUnitDomain, Domain1D.unit, Function.comp_apply,
        P.dom.fromUnit_zero] using E.left1
    · rw [← scaled_right P.dom, Ux, scale1, M7Full.toUnit_b]
      simpa only [EllipticCoupled1DProblem.toUnitDomain, Domain1D.unit, Function.comp_apply,
        P.dom.fromUnit_one] using E.right1
    · rw [← scaled_left P.dom, Vx, scale1, M7Full.toUnit_a]
      simpa only [EllipticCoupled1DProblem.toUnitDomain, Domain1D.unit, Function.comp_apply,
        P.dom.fromUnit_zero] using E.left2
    · rw [← scaled_right P.dom, Vx, scale1, M7Full.toUnit_b]
      simpa only [EllipticCoupled1DProblem.toUnitDomain, Domain1D.unit, Function.comp_apply,
        P.dom.fromUnit_one] using E.right2
  · rintro ⟨J, K, E⟩
    refine ⟨J.unitPullback, K.unitPullback, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro y hy
      simpa only [SpaceJet2On.unitPullback, Function.comp_apply, P.pullback_residual1] using
        E.interior1 _ (P.dom.fromUnit_mapsTo_interior hy)
    · intro y hy
      simpa only [SpaceJet2On.unitPullback, Function.comp_apply, P.pullback_residual2] using
        E.interior2 _ (P.dom.fromUnit_mapsTo_interior hy)
    · simpa only [EllipticCoupled1DProblem.toUnitDomain, Domain1D.unit, SpaceJet2On.unitPullback,
        Function.comp_apply, P.dom.fromUnit_zero, scaled_left] using E.left1
    · simpa only [EllipticCoupled1DProblem.toUnitDomain, Domain1D.unit, SpaceJet2On.unitPullback,
        Function.comp_apply, P.dom.fromUnit_one, scaled_right] using E.right1
    · simpa only [EllipticCoupled1DProblem.toUnitDomain, Domain1D.unit, SpaceJet2On.unitPullback,
        Function.comp_apply, P.dom.fromUnit_zero, scaled_left] using E.left2
    · simpa only [EllipticCoupled1DProblem.toUnitDomain, Domain1D.unit, SpaceJet2On.unitPullback,
        Function.comp_apply, P.dom.fromUnit_one, scaled_right] using E.right2

structure ParabolicCoupled1DProblem where
  dom : Domain1D
  timeMode : TimeMode
  eps : ℝ
  heps : 0 < eps
  nu1 : ℝ
  nu2 : ℝ
  hnu1 : 0 < nu1
  hnu2 : 0 < nu2
  drift1 : ℝ → ℝ
  drift2 : ℝ → ℝ
  f1 : ℝ → ℝ → ℝ → ℝ → ℝ
  f2 : ℝ → ℝ → ℝ → ℝ → ℝ
  bcLeft1 : BoundaryOp1D
  bcRight1 : BoundaryOp1D
  bcLeft2 : BoundaryOp1D
  bcRight2 : BoundaryOp1D

def ParabolicCoupled1DProblem.residual1 (P : ParabolicCoupled1DProblem) (x t u v ut ux uxx : ℝ) : ℝ :=
  P.eps * ut - P.nu1 * uxx + P.drift1 x * ux + P.f1 x t u v

def ParabolicCoupled1DProblem.residual2 (P : ParabolicCoupled1DProblem) (x t u v vt vx vxx : ℝ) : ℝ :=
  P.eps * vt - P.nu2 * vxx + P.drift2 x * vx + P.f2 x t u v

structure CoupledWeakParabolicPeriodicOn (D : Domain1D) (T : ℝ) (u v : ℝ → ℝ → ℝ) where
  first : WeakParabolicPeriodicOn D T u
  second : WeakParabolicPeriodicOn D T v

structure CoupledWeakParabolicWindowOn (D : Domain1D) (t0 t1 : ℝ) (u v : ℝ → ℝ → ℝ) where
  first : WeakParabolicWindowOn D t0 t1 u
  second : WeakParabolicWindowOn D t0 t1 v

def ParabolicCoupled1DProblem.HasKind (P : ParabolicCoupled1DProblem) (I : Set ℝ)
    (k : QuasimonotoneKind) : Prop :=
  ∀ x ∈ P.dom.interior, ∀ t ∈ I, ∀ u v, k.Holds (P.f1 x t u) (fun u' => P.f2 x t u' v)

def ParabolicCoupled1DProblem.flipSecondComponent (P : ParabolicCoupled1DProblem) :
    ParabolicCoupled1DProblem :=
  { P with
    f1 := fun x t u v => P.f1 x t u (-v)
    f2 := fun x t u v => -P.f2 x t u (-v)
    bcLeft2 := negateBoundary P.bcLeft2
    bcRight2 := negateBoundary P.bcRight2 }

@[simp] theorem ParabolicCoupled1DProblem.flipSecondComponent_twice (P : ParabolicCoupled1DProblem) :
    P.flipSecondComponent.flipSecondComponent = P := by
  cases P
  simp [flipSecondComponent, negateBoundary]

theorem ParabolicCoupled1DProblem.hasKind_flip_iff (P : ParabolicCoupled1DProblem) (I : Set ℝ)
    (k : QuasimonotoneKind) : P.flipSecondComponent.HasKind I k.flip ↔ P.HasKind I k := by
  constructor
  · intro h x hx t ht u v
    exact (k.holds_flip_iff (P.f1 x t u) (fun z => P.f2 x t z v)).mp
      (by simpa only [flipSecondComponent, neg_neg] using h x hx t ht u (-v))
  · intro h x hx t ht u v
    exact (k.holds_flip_iff (P.f1 x t u) (fun z => P.f2 x t z (-v))).mpr (h x hx t ht u (-v))

/-- Scalar first equation, freezing the other field and dividing the residual by `eps`. -/
def ParabolicCoupled1DProblem.component1 (P : ParabolicCoupled1DProblem) (v : ℝ → ℝ → ℝ) :
    Parabolic1DProblem where
  dom := P.dom
  timeMode := P.timeMode
  eps := P.eps
  heps := P.heps
  nu := P.nu1 / P.eps
  hnu := div_pos P.hnu1 P.heps
  drift x := P.drift1 x / P.eps
  reaction x t z := P.f1 x t z (v x t) / P.eps
  source _ _ := 0
  bcLeft := P.bcLeft1
  bcRight := P.bcRight1

/-- Scalar second equation, freezing the other field and dividing the residual by `eps`. -/
def ParabolicCoupled1DProblem.component2 (P : ParabolicCoupled1DProblem) (u : ℝ → ℝ → ℝ) :
    Parabolic1DProblem where
  dom := P.dom
  timeMode := P.timeMode
  eps := P.eps
  heps := P.heps
  nu := P.nu2 / P.eps
  hnu := div_pos P.hnu2 P.heps
  drift x := P.drift2 x / P.eps
  reaction x t z := P.f2 x t (u x t) z / P.eps
  source _ _ := 0
  bcLeft := P.bcLeft2
  bcRight := P.bcRight2

theorem ParabolicCoupled1DProblem.component1_residual (P : ParabolicCoupled1DProblem)
    (v : ℝ → ℝ → ℝ) (x t z zt zx zxx : ℝ) :
    (P.component1 v).stdResidual x t z zt zx zxx = P.residual1 x t z (v x t) zt zx zxx / P.eps := by
  simp only [component1, residual1, Parabolic1DProblem.stdResidual, sub_zero, add_div, sub_div]
  rw [mul_comm P.eps zt, mul_div_cancel_right₀ _ P.heps.ne']
  ring

theorem ParabolicCoupled1DProblem.component2_residual (P : ParabolicCoupled1DProblem)
    (u : ℝ → ℝ → ℝ) (x t z zt zx zxx : ℝ) :
    (P.component2 u).stdResidual x t z zt zx zxx = P.residual2 x t (u x t) z zt zx zxx / P.eps := by
  simp only [component2, residual2, Parabolic1DProblem.stdResidual, sub_zero, add_div, sub_div]
  rw [mul_comm P.eps zt, mul_div_cancel_right₀ _ P.heps.ne']
  ring

def IsCoupledWeakPeriodicSolution (P : ParabolicCoupled1DProblem) (T : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsWeakPeriodicSolution (P.component1 v) T u ∧ IsWeakPeriodicSolution (P.component2 u) T v

def IsCoupledWeakWindowSolution (P : ParabolicCoupled1DProblem) (t0 t1 : ℝ)
    (u v : ℝ → ℝ → ℝ) (u0 v0 : ℝ → ℝ) : Prop :=
  IsWeakWindowSolution (P.component1 v) t0 t1 u u0 ∧ IsWeakWindowSolution (P.component2 u) t0 t1 v v0

private def negatePeriodicJet {D T v} (J : WeakParabolicPeriodicOn D T v) :
    WeakParabolicPeriodicOn D T (fun x t => -v x t) where
  periodic x hx t := congrArg Neg.neg (J.periodic x hx t)
  continuous := J.continuous.neg
  space t := negateSpaceJet (J.space t)
  ut x t := -J.ut x t
  time x hx t := (J.time x hx t).neg

private def negateWindowJet {D t0 t1 v} (J : WeakParabolicWindowOn D t0 t1 v) :
    WeakParabolicWindowOn D t0 t1 (fun x t => -v x t) where
  continuous := J.continuous.neg
  space t ht := negateSpaceJet (J.space t ht)
  ut x t := -J.ut x t
  time x hx t ht := (J.time x hx t ht).neg

private theorem component1_flip (P : ParabolicCoupled1DProblem) (v : ℝ → ℝ → ℝ) :
    P.flipSecondComponent.component1 (fun x t => -v x t) = P.component1 v := by
  simp [ParabolicCoupled1DProblem.flipSecondComponent, ParabolicCoupled1DProblem.component1]

private theorem component2_flip_residual (P : ParabolicCoupled1DProblem) (u : ℝ → ℝ → ℝ)
    (x t z zt zx zxx : ℝ) :
    (P.flipSecondComponent.component2 u).stdResidual x t (-z) (-zt) (-zx) (-zxx) =
      -(P.component2 u).stdResidual x t z zt zx zxx := by
  simp only [ParabolicCoupled1DProblem.component2, ParabolicCoupled1DProblem.flipSecondComponent,
    Parabolic1DProblem.stdResidual, neg_neg, neg_div, sub_zero]
  ring

private theorem periodic_solution_flip {P T u v} (h : IsCoupledWeakPeriodicSolution P T u v) :
    IsCoupledWeakPeriodicSolution P.flipSecondComponent T u (fun x t => -v x t) := by
  obtain ⟨hU, J, hR, hL, hB⟩ := h
  refine ⟨?_, negatePeriodicJet J, ?_, ?_, ?_⟩
  · rwa [component1_flip]
  · intro x hx t
    simpa only [negatePeriodicJet, negateSpaceJet, WeakParabolicPeriodicOn.ux,
      WeakParabolicPeriodicOn.uxx, component2_flip_residual, neg_eq_zero] using hR x hx t
  · intro t
    simpa only [negatePeriodicJet, negateSpaceJet, WeakParabolicPeriodicOn.ux,
      ParabolicCoupled1DProblem.component2, ParabolicCoupled1DProblem.flipSecondComponent,
      negateBoundary_left, neg_eq_zero] using hL t
  · intro t
    simpa only [negatePeriodicJet, negateSpaceJet, WeakParabolicPeriodicOn.ux,
      ParabolicCoupled1DProblem.component2, ParabolicCoupled1DProblem.flipSecondComponent,
      negateBoundary_right, neg_eq_zero] using hB t

private theorem window_solution_flip {P t0 t1 u v u0 v0}
    (h : IsCoupledWeakWindowSolution P t0 t1 u v u0 v0) :
    IsCoupledWeakWindowSolution P.flipSecondComponent t0 t1 u (fun x t => -v x t)
      u0 (fun x => -v0 x) := by
  obtain ⟨hU, J, h0, hR, hL, hB⟩ := h
  refine ⟨?_, negateWindowJet J, ?_, ?_, ?_, ?_⟩
  · rwa [component1_flip]
  · intro x hx
    exact congrArg Neg.neg (h0 hx)
  · intro x hx t ht
    simpa only [negateWindowJet, negateSpaceJet, component2_flip_residual, neg_eq_zero] using hR x hx t ht
  · intro t ht
    simpa only [negateWindowJet, negateSpaceJet, ParabolicCoupled1DProblem.component2,
      ParabolicCoupled1DProblem.flipSecondComponent, negateBoundary_left, neg_eq_zero] using hL t ht
  · intro t ht
    simpa only [negateWindowJet, negateSpaceJet, ParabolicCoupled1DProblem.component2,
      ParabolicCoupled1DProblem.flipSecondComponent, negateBoundary_right, neg_eq_zero] using hB t ht

theorem isCoupledWeakPeriodicSolution_flip_iff {P T u v} :
    IsCoupledWeakPeriodicSolution P.flipSecondComponent T u (fun x t => -v x t) ↔
    IsCoupledWeakPeriodicSolution P T u v := by
  constructor
  · intro h
    simpa only [ParabolicCoupled1DProblem.flipSecondComponent_twice, neg_neg] using periodic_solution_flip h
  · exact periodic_solution_flip

theorem isCoupledWeakWindowSolution_flip_iff {P t0 t1 u v u0 v0} :
    IsCoupledWeakWindowSolution P.flipSecondComponent t0 t1 u (fun x t => -v x t)
      u0 (fun x => -v0 x) ↔ IsCoupledWeakWindowSolution P t0 t1 u v u0 v0 := by
  constructor
  · intro h
    simpa only [ParabolicCoupled1DProblem.flipSecondComponent_twice, neg_neg] using window_solution_flip h
  · exact window_solution_flip

def ParabolicCoupled1DProblem.toUnitDomain (P : ParabolicCoupled1DProblem) :
    ParabolicCoupled1DProblem where
  dom := Domain1D.unit
  timeMode := P.timeMode
  eps := P.eps
  heps := P.heps
  nu1 := P.nu1 / P.dom.length ^ 2
  nu2 := P.nu2 / P.dom.length ^ 2
  hnu1 := div_pos P.hnu1 (pow_pos P.dom.length_pos _)
  hnu2 := div_pos P.hnu2 (pow_pos P.dom.length_pos _)
  drift1 y := P.drift1 (P.dom.fromUnit y) / P.dom.length
  drift2 y := P.drift2 (P.dom.fromUnit y) / P.dom.length
  f1 := P.f1 ∘ P.dom.fromUnit
  f2 := P.f2 ∘ P.dom.fromUnit
  bcLeft1 := P.bcLeft1.toUnitDomain P.dom
  bcRight1 := P.bcRight1.toUnitDomain P.dom
  bcLeft2 := P.bcLeft2.toUnitDomain P.dom
  bcRight2 := P.bcRight2.toUnitDomain P.dom

private theorem component1_unit (P : ParabolicCoupled1DProblem) (v : ℝ → ℝ → ℝ) :
    P.toUnitDomain.component1 (pullbackFn P.dom v) = (P.component1 v).toUnitDomain := by
  simp only [ParabolicCoupled1DProblem.toUnitDomain, ParabolicCoupled1DProblem.component1,
    Parabolic1DProblem.toUnitDomain, pullbackFn, Function.comp_def, div_right_comm _ _ P.eps]

private theorem component2_unit (P : ParabolicCoupled1DProblem) (u : ℝ → ℝ → ℝ) :
    P.toUnitDomain.component2 (pullbackFn P.dom u) = (P.component2 u).toUnitDomain := by
  simp only [ParabolicCoupled1DProblem.toUnitDomain, ParabolicCoupled1DProblem.component2,
    Parabolic1DProblem.toUnitDomain, pullbackFn, Function.comp_def, div_right_comm _ _ P.eps]

theorem isCoupledWeakPeriodicSolution_toUnit_iff {P T u v} :
    IsCoupledWeakPeriodicSolution P.toUnitDomain T (pullbackFn P.dom u) (pullbackFn P.dom v) ↔
    IsCoupledWeakPeriodicSolution P T u v := by
  unfold IsCoupledWeakPeriodicSolution
  rw [component1_unit, component2_unit]
  exact M7Full.isWeakPeriodicSolution_iff_toUnit.symm.and M7Full.isWeakPeriodicSolution_iff_toUnit.symm

theorem isCoupledWeakWindowSolution_toUnit_iff {P t0 t1 u v u0 v0} :
    IsCoupledWeakWindowSolution P.toUnitDomain t0 t1 (pullbackFn P.dom u) (pullbackFn P.dom v)
      (u0 ∘ P.dom.fromUnit) (v0 ∘ P.dom.fromUnit) ↔
    IsCoupledWeakWindowSolution P t0 t1 u v u0 v0 := by
  unfold IsCoupledWeakWindowSolution
  rw [component1_unit, component2_unit]
  exact M7Full.isWeakWindowSolution_iff_toUnit.symm.and M7Full.isWeakWindowSolution_iff_toUnit.symm

/-- Kernel of `-ν d²/dx² + c` with homogeneous Dirichlet traces. -/
def screenedGreen1D (D : Domain1D) (ν c x y : ℝ) : ℝ :=
  let k := Real.sqrt (c / ν)
  Real.sinh (k * (min x y - D.a)) * Real.sinh (k * (D.b - max x y)) /
    (ν * k * Real.sinh (k * D.length))

/-- Spatial derivative away from the pole; at the pole this formula takes the left branch. -/
def screenedGreen1DDeriv (D : Domain1D) (ν c x y : ℝ) : ℝ :=
  let k := Real.sqrt (c / ν)
  (if x ≤ y then Real.cosh (k * (x - D.a)) * Real.sinh (k * (D.b - y))
   else -(Real.sinh (k * (y - D.a)) * Real.cosh (k * (D.b - x)))) /
    (ν * Real.sinh (k * D.length))

def screenedGreenSolve (D : Domain1D) (ν c ga gb : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let k := Real.sqrt (c / ν)
  (ga * Real.sinh (k * (D.b - x)) + gb * Real.sinh (k * (x - D.a))) /
    Real.sinh (k * D.length) + ∫ y in D.a..D.b, screenedGreen1D D ν c x y * f y

theorem screenedGreen1D_continuous (D : Domain1D) (ν c : ℝ) :
    Continuous (fun p : ℝ × ℝ => screenedGreen1D D ν c p.1 p.2) := by
  unfold screenedGreen1D
  fun_prop

private theorem green_rate_pos {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    0 < Real.sqrt (c / ν) := Real.sqrt_pos.2 (div_pos hc hν)

theorem screenedGreen1D_nonneg {D : Domain1D} {ν c x y : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hx : x ∈ D.closed) (hy : y ∈ D.closed) : 0 ≤ screenedGreen1D D ν c x y := by
  have hk := green_rate_pos hν hc
  exact div_nonneg
    (mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr (le_min hx.1 hy.1))))
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr (max_le hx.2 hy.2)))))
    (mul_nonneg (mul_nonneg hν.le hk.le) (Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le D.length_pos.le)))

theorem screenedGreen1D_pos {D : Domain1D} {ν c x y : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hx : x ∈ D.interior) (hy : y ∈ D.interior) : 0 < screenedGreen1D D ν c x y := by
  have hk := green_rate_pos hν hc
  exact div_pos
    (mul_pos (Real.sinh_pos_iff.mpr (mul_pos hk (sub_pos.mpr (lt_min hx.1 hy.1))))
      (Real.sinh_pos_iff.mpr (mul_pos hk (sub_pos.mpr (max_lt hx.2 hy.2)))))
    (mul_pos (mul_pos hν hk) (Real.sinh_pos_iff.mpr (mul_pos hk D.length_pos)))

theorem screenedGreenSolve_endpoints (D : Domain1D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (ga gb : ℝ) (f : ℝ → ℝ) :
    screenedGreenSolve D ν c ga gb f D.a = ga ∧ screenedGreenSolve D ν c ga gb f D.b = gb := by
  have hk := green_rate_pos hν hc
  have hs := (Real.sinh_pos_iff.mpr (mul_pos hk D.length_pos)).ne'
  have i0 (x : ℝ) (hz : ∀ y ∈ D.closed, screenedGreen1D D ν c x y = 0) :
      (∫ y in D.a..D.b, screenedGreen1D D ν c x y * f y) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le D.hab.le] at hy
    simp only [hz y hy, zero_mul]
  have il := i0 D.a (fun y hy => by
    simp only [screenedGreen1D, min_eq_left hy.1, sub_self, mul_zero, Real.sinh_zero,
      zero_mul, zero_div])
  have ir := i0 D.b (fun y hy => by
    simp only [screenedGreen1D, max_eq_left hy.2, sub_self, mul_zero, Real.sinh_zero,
      mul_zero, zero_div])
  constructor
  · simp only [screenedGreenSolve, il, sub_self, mul_zero, Real.sinh_zero, add_zero]
    exact mul_div_cancel_right₀ _ hs
  · simp only [screenedGreenSolve, ir, sub_self, mul_zero, Real.sinh_zero, zero_add, add_zero]
    exact mul_div_cancel_right₀ _ hs

private def greenL (D : Domain1D) (k x : ℝ) : ℝ := Real.sinh (k * (x - D.a))
private def greenR (D : Domain1D) (k x : ℝ) : ℝ := Real.sinh (k * (D.b - x))
private def greenLc (D : Domain1D) (k x : ℝ) : ℝ := Real.cosh (k * (x - D.a))
private def greenRc (D : Domain1D) (k x : ℝ) : ℝ := Real.cosh (k * (D.b - x))
private def greenP (D : Domain1D) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in D.a..x, greenL D k y * f y
private def greenQ (D : Domain1D) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in x..D.b, greenR D k y * f y

private theorem greenL_deriv (D : Domain1D) (k x : ℝ) :
    HasDerivAt (greenL D k) (k * greenLc D k x) x := by
  have h := (((hasDerivAt_id x).sub_const D.a).const_mul k).sinh
  unfold greenL greenLc
  simpa [mul_comm] using h

private theorem greenR_deriv (D : Domain1D) (k x : ℝ) :
    HasDerivAt (greenR D k) (-k * greenRc D k x) x := by
  have h := (((hasDerivAt_id x).const_sub D.b).const_mul k).sinh
  unfold greenR greenRc
  simpa [mul_comm] using h

private theorem greenLc_deriv (D : Domain1D) (k x : ℝ) :
    HasDerivAt (greenLc D k) (k * greenL D k x) x := by
  have h := (((hasDerivAt_id x).sub_const D.a).const_mul k).cosh
  unfold greenLc greenL
  simpa [mul_comm] using h

private theorem greenRc_deriv (D : Domain1D) (k x : ℝ) :
    HasDerivAt (greenRc D k) (-k * greenR D k x) x := by
  have h := (((hasDerivAt_id x).const_sub D.b).const_mul k).cosh
  unfold greenRc greenR
  simpa [mul_comm] using h

private theorem green_kernel_split {D : Domain1D} {ν c x : ℝ} (hx : x ∈ D.closed)
    {f : ℝ → ℝ} (h : IntervalIntegrable (fun y => screenedGreen1D D ν c x y * f y) volume D.a D.b) :
    let k := Real.sqrt (c / ν)
    (∫ y in D.a..D.b, screenedGreen1D D ν c x y * f y) =
      (greenR D k x * greenP D k f x + greenL D k x * greenQ D k f x) /
        (ν * k * Real.sinh (k * D.length)) := by
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le D.hab.le, Domain1D.closed] using hx)))
    (h.mono_set (uIcc_subset_uIcc_right (by simpa only [uIcc_of_le D.hab.le, Domain1D.closed] using hx)))]
  let k := Real.sqrt (c / ν)
  let S := ν * k * Real.sinh (k * D.length)
  have hl : (∫ y in D.a..x, screenedGreen1D D ν c x y * f y) =
      (greenR D k x / S) * greenP D k f x := by
    rw [greenP, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp only [screenedGreen1D, min_eq_right hy.2, max_eq_left hy.2, greenR, greenL, k, S]
    ring
  have hr : (∫ y in x..D.b, screenedGreen1D D ν c x y * f y) =
      (greenL D k x / S) * greenQ D k f x := by
    rw [greenQ, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp only [screenedGreen1D, min_eq_left hy.1, max_eq_right hy.1, greenR, greenL, k, S]
    ring
  rw [hl, hr]
  change _ = (_ + _) / S
  ring

/-- The spatial derivative of the screened solver, including one-sided boundary traces. -/
def screenedGreenSolveDeriv (D : Domain1D) (ν c ga gb : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let k := Real.sqrt (c / ν)
  let S := Real.sinh (k * D.length)
  (-ga * k * Real.cosh (k * (D.b - x)) + gb * k * Real.cosh (k * (x - D.a))) / S +
    ∫ y in D.a..D.b, screenedGreen1DDeriv D ν c x y * f y

private theorem green_dkernel_split {D : Domain1D} {ν c x : ℝ} (hx : x ∈ D.closed)
    {f : ℝ → ℝ} (hf : ContinuousOn f D.closed) :
    let k := Real.sqrt (c / ν)
    (∫ y in D.a..D.b, screenedGreen1DDeriv D ν c x y * f y) =
      (-greenRc D k x * greenP D k f x + greenLc D k x * greenQ D k f x) /
        (ν * Real.sinh (k * D.length)) := by
  classical
  let k := Real.sqrt (c / ν)
  let S := ν * Real.sinh (k * D.length)
  let F : ℝ → ℝ := fun y => screenedGreen1DDeriv D ν c x y * f y
  let L : ℝ → ℝ := fun y => (-greenRc D k x / S) * (greenL D k y * f y)
  let R : ℝ → ℝ := fun y => (greenLc D k x / S) * (greenR D k y * f y)
  have hl : EqOn F L (Ioo D.a x) := by
    intro y hy
    simp only [F, L, screenedGreen1DDeriv, ite_eq_right hy.2.not_ge, k, S, greenRc, greenL]
    ring
  have hr : EqOn F R (Ioo x D.b) := by
    intro y hy
    simp only [F, R, screenedGreen1DDeriv, ite_eq_left hy.1.le, k, S, greenLc, greenR]
    ring
  have hL : IntervalIntegrable L volume D.a x :=
    (show ContinuousOn L D.closed from continuousOn_const.mul
      (ContinuousOn.mul (fun y _ => (greenL_deriv D k y).continuousAt.continuousWithinAt :
        ContinuousOn (greenL D k) D.closed) hf)).intervalIntegrable_of_Icc D.hab.le
      |>.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le D.hab.le, Domain1D.closed] using hx))
  have hR : IntervalIntegrable R volume x D.b :=
    (show ContinuousOn R D.closed from continuousOn_const.mul
      (ContinuousOn.mul (fun y _ => (greenR_deriv D k y).continuousAt.continuousWithinAt :
        ContinuousOn (greenR D k) D.closed) hf)).intervalIntegrable_of_Icc D.hab.le
      |>.mono_set (uIcc_subset_uIcc_right (by simpa only [uIcc_of_le D.hab.le, Domain1D.closed] using hx))
  have el : F =ᵐ[volume.restrict (Ι D.a x)] L := by
    rw [uIoc_of_le hx.1, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono hl
  have er : F =ᵐ[volume.restrict (Ι x D.b)] R := by
    rw [uIoc_of_le hx.2, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono hr
  change (∫ y in D.a..D.b, F y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hL.congr_ae el.symm) (hR.congr_ae er.symm),
    intervalIntegral.integral_congr_ae_restrict el, intervalIntegral.integral_congr_ae_restrict er]
  simp only [L, R, intervalIntegral.integral_const_mul]
  change _ = (_ + _) / S
  unfold greenP greenQ
  ring

set_option maxHeartbeats 800000 in
private theorem green_solve_split {D : Domain1D} {ν c ga gb : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f D.closed) :
    let k := Real.sqrt (c / ν)
    let S := Real.sinh (k * D.length)
    EqOn (screenedGreenSolve D ν c ga gb f)
      (fun x => (ga * greenR D k x + gb * greenL D k x) / S +
        (greenR D k x * greenP D k f x + greenL D k x * greenQ D k f x) / (ν * k * S)) D.closed := by
  intro k S x hx
  have hcont : Continuous fun y => screenedGreen1D D ν c x y :=
    (screenedGreen1D_continuous D ν c).comp (continuous_const.prodMk continuous_id)
  have hi := (hcont.continuousOn.mul hf).intervalIntegrable_of_Icc (μ := volume) D.hab.le
  rw [screenedGreenSolve, green_kernel_split hx hi]
  rfl

set_option maxHeartbeats 1200000 in
private def greenSolveJetImpl (D : Domain1D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (ga gb : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f D.closed) :
    StrongSpaceC2On D (screenedGreenSolve D ν c ga gb f) := by
  let k := Real.sqrt (c / ν)
  let S := Real.sinh (k * D.length)
  let U := fun x => (ga * greenR D k x + gb * greenL D k x) / S +
    (greenR D k x * greenP D k f x + greenL D k x * greenQ D k f x) / (ν * k * S)
  let V := fun x => (-ga * k * greenRc D k x + gb * k * greenLc D k x) / S +
    (-greenRc D k x * greenP D k f x + greenLc D k x * greenQ D k f x) / (ν * S)
  have hU : EqOn (screenedGreenSolve D ν c ga gb f) U D.closed := green_solve_split hf
  have hV : EqOn (screenedGreenSolveDeriv D ν c ga gb f) V D.closed := by
    intro x hx
    unfold screenedGreenSolveDeriv
    rw [green_dkernel_split hx hf]
    rfl
  have hk : 0 < k := green_rate_pos hν hc
  have hs : 0 < S := Real.sinh_pos_iff.mpr (mul_pos hk D.length_pos)
  have hk2 : k ^ 2 = c / ν := Real.sq_sqrt (div_pos hc hν).le
  let F : ℝ → ℝ := IccExtend D.hab.le (fun x : Icc D.a D.b => f x)
  have hF : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hf).Icc_extend'
  have hFf : EqOn F f D.closed := fun x hx => by
    dsimp only [F, IccExtend, Function.comp_apply]
    rw [projIcc_of_mem D.hab.le hx]
  have hP (x : ℝ) (hx : x ∈ D.closed) :
      HasDerivWithinAt (greenP D k f) (greenL D k x * f x) D.closed x := by
    have H := Continuous.integral_hasStrictDerivAt (Continuous.mul (f := greenL D k) (g := F)
      (continuous_iff_continuousAt.mpr fun y => (greenL_deriv D k y).continuousAt) hF) D.a x
    simp only [Pi.mul_apply, hFf hx] at H
    exact H.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun y hy => by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hy.1] at hz
      simp only [hFf ⟨hz.1, hz.2.trans hy.2⟩]) hx
  have hQ (x : ℝ) (hx : x ∈ D.closed) :
      HasDerivWithinAt (greenQ D k f) (-(greenR D k x * f x)) D.closed x := by
    have H := Continuous.integral_hasStrictDerivAt (Continuous.mul (f := greenR D k) (g := F)
      (continuous_iff_continuousAt.mpr fun y => (greenR_deriv D k y).continuousAt) hF) D.b x
    simp only [Pi.mul_apply, hFf hx] at H
    have H' := H.hasDerivAt.hasDerivWithinAt (s := D.closed) |>.fun_neg
    apply H'.congr_of_mem _ hx
    intro y hy
    change (∫ z in y..D.b, greenR D k z * f z) = -(∫ z in D.b..y, greenR D k z * F z)
    rw [← intervalIntegral.integral_symm (f := fun z => greenR D k z * F z) D.b y]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hy.2] at hz
    simp only [hFf ⟨hy.1.trans hz.1, hz.2⟩]
  refine {
    fx := screenedGreenSolveDeriv D ν c ga gb f
    fxx := fun x => (c * screenedGreenSolve D ν c ga gb f x - f x) / ν
    deriv := ?_
    deriv2 := ?_
    continuous_fxx := ?_ }
  · intro x hx
    have l := (greenL_deriv D k x).hasDerivWithinAt (s := D.closed)
    have r := (greenR_deriv D k x).hasDerivWithinAt (s := D.closed)
    have H := (((r.const_mul ga).add (l.const_mul gb)).div_const S).add
      (((r.mul (hP x hx)).add (l.mul (hQ x hx))).div_const (ν * k * S))
    apply ((H.congr_of_mem (fun y hy => hU hy) hx).congr_deriv _)
    rw [hV hx]
    dsimp only [V, Pi.add_apply]
    field_simp [hν.ne', hk.ne', hs.ne']
    ring
  · intro x hx
    have l := (greenLc_deriv D k x).hasDerivWithinAt (s := D.closed)
    have r := (greenRc_deriv D k x).hasDerivWithinAt (s := D.closed)
    have H := (((r.const_mul (-ga * k)).add (l.const_mul (gb * k))).div_const S).add
      (((r.neg.mul (hP x hx)).add (l.mul (hQ x hx))).div_const (ν * S))
    apply ((H.congr_of_mem (fun y hy => hV hy) hx).congr_deriv _)
    rw [hU hx]
    have hsum : greenRc D k x * greenL D k x + greenLc D k x * greenR D k x = S := by
      have he : k * (x - D.a) + k * (D.b - x) = k * D.length := by
        unfold Domain1D.length
        ring
      change _ = Real.sinh (k * D.length)
      rw [← he, Real.sinh_add]
      unfold greenRc greenL greenLc greenR
      ring
    have hc' : c = ν * k ^ 2 := by rw [hk2]; field_simp
    rw [hc']
    simp only [Pi.neg_apply]
    calc
      _ = (ν * k ^ 2 * U x) / ν -
          ((greenRc D k x * greenL D k x + greenLc D k x * greenR D k x) * f x) / (ν * S) := by
        dsimp only [U]
        field_simp [hν.ne', hk.ne', hs.ne']
        ring
      _ = _ := by
        rw [hsum]
        field_simp [hν.ne', hs.ne']
  · have hcont : ContinuousOn (screenedGreenSolve D ν c ga gb f) D.closed := by
      intro x hx
      have l := (greenL_deriv D k x).hasDerivWithinAt (s := D.closed)
      have r := (greenR_deriv D k x).hasDerivWithinAt (s := D.closed)
      have H := (((r.const_mul ga).add (l.const_mul gb)).div_const S).add
        (((r.mul (hP x hx)).add (l.mul (hQ x hx))).div_const (ν * k * S))
      exact (H.congr_of_mem (fun y hy => hU hy) hx).continuousWithinAt
    exact ((hcont.const_mul c).sub hf).div_const ν

/-- The Green formula gives a second-order spatial jet up to both endpoints. -/
def screenedGreenSolveJet (D : Domain1D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (ga gb : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f D.closed) :
    StrongSpaceC2On D (screenedGreenSolve D ν c ga gb f) := greenSolveJetImpl D hν hc ga gb hf

/-- For continuous forcing, the Green formula solves the screened equation with the given traces. -/
theorem screenedGreenSolve_equation (D : Domain1D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (ga gb : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f D.closed) :
    (∀ x ∈ D.closed, -ν * (screenedGreenSolveJet D hν hc ga gb hf).fxx x +
      c * screenedGreenSolve D ν c ga gb f x = f x) ∧
      screenedGreenSolve D ν c ga gb f D.a = ga ∧ screenedGreenSolve D ν c ga gb f D.b = gb := by
  refine ⟨fun x _ => ?_, screenedGreenSolve_endpoints D hν hc ga gb f⟩
  change -ν * ((c * screenedGreenSolve D ν c ga gb f x - f x) / ν) +
    c * screenedGreenSolve D ν c ga gb f x = f x
  field_simp
  ring

/-- The first and second spatial jets satisfy the usual interior maximum conditions. -/
theorem spaceJet2On_at_interior_max {D : Domain1D} {u : ℝ → ℝ} (J : SpaceJet2On D u)
    {x : ℝ} (hx : x ∈ D.interior) (hm : IsMaxOn u D.closed x) : J.fx x = 0 ∧ J.fxx x ≤ 0 := by
  have hdx := (hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero (J.interior_deriv x hx).1
  refine ⟨hdx, ?_⟩
  by_contra! hpos
  have hsd := (J.interior_deriv x hx).2.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  obtain ⟨b, hb, hsl⟩ := (nhdsGT_basis x).eventually_iff.mp (hsd.eventually (Ioi_mem_nhds hpos))
  obtain ⟨z, hxz, hz⟩ := exists_between (lt_min hb hx.2)
  have hzc := lt_min_iff.mp hz
  have hsub : Icc x z ⊆ D.closed := fun _ hy => ⟨hx.1.le.trans hy.1, hy.2.trans hzc.2.le⟩
  have hsub' : Ioo x z ⊆ D.interior := fun _ hy => ⟨hx.1.trans hy.1, hy.2.trans hzc.2⟩
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope u J.fx hxz
    (J.continuousOn.mono hsub) (fun y hy => (J.interior_deriv y (hsub' hy)).1)
  have hypos := hsl (show y ∈ Ioo x b from ⟨hy.1, hy.2.trans hzc.1⟩)
  rw [slope_def_field, hdx, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hy.1)] at hypos
  have hzle := hm (hsub (show z ∈ Icc x z from ⟨hxz.le, le_rfl⟩))
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hzle) (sub_nonneg.mpr hxz.le)))
    (he ▸ hypos)

/-- Dirichlet comparison with arbitrary drift and strictly positive damping. -/
theorem elliptic_1d_dirichlet_residual_comparison {D : Domain1D} {ν : ℝ} (hν : 0 < ν)
    {b c u v : ℝ → ℝ} (U : SpaceJet2On D u) (V : SpaceJet2On D v)
    (hends : u D.a ≤ v D.a ∧ u D.b ≤ v D.b)
    (hc : ∀ x ∈ D.interior, 0 < c x)
    (hres : ∀ x ∈ D.interior, -ν * U.fxx x + b x * U.fx x + c x * u x ≤
      -ν * V.fxx x + b x * V.fx x + c x * v x) : ∀ x ∈ D.closed, u x ≤ v x := by
  let w := fun x => u x - v x
  let J : SpaceJet2On D w := {
    fx := fun x => U.fx x - V.fx x
    fxx := fun x => U.fxx x - V.fxx x
    interior_deriv := fun x hx => ⟨((U.interior_deriv x hx).1.sub (V.interior_deriv x hx).1),
      ((U.interior_deriv x hx).2.sub (V.interior_deriv x hx).2)⟩
    left_deriv := U.left_deriv.sub V.left_deriv
    right_deriv := U.right_deriv.sub V.right_deriv }
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ J.continuousOn
  have hp : w x ≤ 0 := by
    by_contra! h
    have hi : x ∈ D.interior := by
      refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
      · intro he
        subst x
        exact (not_lt_of_ge (sub_nonpos.mpr hends.1)) h
      · intro he
        subst x
        exact (not_lt_of_ge (sub_nonpos.mpr hends.2)) h
    have hd := spaceJet2On_at_interior_max J hi hm
    have hd1 : U.fx x - V.fx x = 0 := hd.1
    have hd2 : U.fxx x - V.fxx x ≤ 0 := hd.2
    have hR := hres x hi
    nlinarith [mul_pos (hc x hi) h, mul_nonpos_of_nonneg_of_nonpos hν.le hd2,
      congrArg (b x * ·) hd1]
  exact fun y hy => sub_nonpos.mp ((hm hy).trans hp)

set_option maxHeartbeats 600000 in
private theorem green_integrand_cont (D : Domain1D) (ν c x : ℝ) :
    Continuous (fun y => screenedGreen1D D ν c x y) :=
  (screenedGreen1D_continuous D ν c).comp (continuous_const.prodMk continuous_id)

/-- Weak order of the Green solver in the source and in both traces. -/
theorem screenedGreenSolve_mono {D : Domain1D} {ν c ga₁ gb₁ ga₂ gb₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hf₁ : ContinuousOn f₁ D.closed) (hf₂ : ContinuousOn f₂ D.closed)
    (ha : ga₁ ≤ ga₂) (hb : gb₁ ≤ gb₂) (hf : ∀ y ∈ D.closed, f₁ y ≤ f₂ y) :
    ∀ x ∈ D.closed, screenedGreenSolve D ν c ga₁ gb₁ f₁ x ≤ screenedGreenSolve D ν c ga₂ gb₂ f₂ x := by
  intro x hx
  have hk := green_rate_pos hν hc
  have hl := Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr hx.1))
  have hr := Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr hx.2))
  have hs := (Real.sinh_pos_iff.mpr (mul_pos hk D.length_pos)).le
  have hcont := (green_integrand_cont D ν c x).continuousOn (s := D.closed)
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right ha hr) (mul_le_mul_of_nonneg_right hb hl)) hs)
    (intervalIntegral.integral_mono_on D.hab.le ((hcont.mul hf₁).intervalIntegrable_of_Icc D.hab.le)
      ((hcont.mul hf₂).intervalIntegrable_of_Icc D.hab.le)
      (fun y hy => mul_le_mul_of_nonneg_left (hf y hy) (screenedGreen1D_nonneg hν hc hx hy)))

/-- A strict datum inequality gives strict order at every interior point. -/
theorem screenedGreenSolve_strict_mono {D : Domain1D} {ν c ga₁ gb₁ ga₂ gb₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hf₁ : ContinuousOn f₁ D.closed) (hf₂ : ContinuousOn f₂ D.closed)
    (ha : ga₁ ≤ ga₂) (hb : gb₁ ≤ gb₂) (hf : ∀ y ∈ D.closed, f₁ y ≤ f₂ y)
    (hstrict : ga₁ < ga₂ ∨ gb₁ < gb₂ ∨ ∃ y ∈ D.interior, f₁ y < f₂ y) :
    ∀ x ∈ D.interior, screenedGreenSolve D ν c ga₁ gb₁ f₁ x < screenedGreenSolve D ν c ga₂ gb₂ f₂ x := by
  intro x hx
  have hxc : x ∈ D.closed := Ioo_subset_Icc_self hx
  have hk := green_rate_pos hν hc
  have hl := Real.sinh_pos_iff.mpr (mul_pos hk (sub_pos.mpr hx.1))
  have hr := Real.sinh_pos_iff.mpr (mul_pos hk (sub_pos.mpr hx.2))
  have hs := Real.sinh_pos_iff.mpr (mul_pos hk D.length_pos)
  have hcont := (green_integrand_cont D ν c x).continuousOn (s := D.closed)
  have h₁ := hcont.mul hf₁
  have h₂ := hcont.mul hf₂
  have hle : ∀ y ∈ D.closed, screenedGreen1D D ν c x y * f₁ y ≤ screenedGreen1D D ν c x y * f₂ y :=
    fun y hy => mul_le_mul_of_nonneg_left (hf y hy) (screenedGreen1D_nonneg hν hc hxc hy)
  have hi := intervalIntegral.integral_mono_on D.hab.le
    (h₁.intervalIntegrable_of_Icc (μ := volume) D.hab.le) (h₂.intervalIntegrable_of_Icc D.hab.le) hle
  rcases hstrict with h | h | ⟨y, hy, h⟩
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h hr) (mul_le_mul_of_nonneg_right hb hl.le)) hs) hi
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right ha hr.le) (mul_lt_mul_of_pos_right h hl)) hs) hi
  · have hs' := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt D.hab h₁ h₂
      (fun z hz => hle z ⟨hz.1.le, hz.2⟩) ⟨y, Ioo_subset_Icc_self hy,
        mul_lt_mul_of_pos_left h (screenedGreen1D_pos hν hc hx hy)⟩
    exact add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right ha hr.le) (mul_le_mul_of_nonneg_right hb hl.le)) hs.le) hs'

/-- The sharper maximum bound, with the larger of the trace and forcing bounds. -/
theorem screenedGreenSolve_abs_le_max {D : Domain1D} {ν c ga gb M : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hf : ContinuousOn f D.closed) (hM : ∀ y ∈ D.closed, |f y| ≤ M) :
    ∀ x ∈ D.closed, |screenedGreenSolve D ν c ga gb f x| ≤ max (max |ga| |gb|) (M / c) := by
  let K := max (max |ga| |gb|) (M / c)
  let C (r : ℝ) : SpaceJet2On D (fun _ => r) := {
    fx := fun _ => 0
    fxx := fun _ => 0
    interior_deriv := fun x _ => ⟨hasDerivAt_const x r, hasDerivAt_const x 0⟩
    left_deriv := hasDerivWithinAt_const _ _ _
    right_deriv := hasDerivWithinAt_const _ _ _ }
  let U := (screenedGreenSolveJet D hν hc ga gb hf).toSpaceJet2On
  obtain ⟨hode, ha, hb⟩ := screenedGreenSolve_equation D hν hc ga gb hf
  have hK : M ≤ c * K := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (le_max_right _ _)
  have hga := abs_le.mp ((le_max_left |ga| |gb|).trans (le_max_left (max |ga| |gb|) (M / c)))
  have hgb := abs_le.mp ((le_max_right |ga| |gb|).trans (le_max_left (max |ga| |gb|) (M / c)))
  have hup := elliptic_1d_dirichlet_residual_comparison hν (b := fun _ => 0) (c := fun _ => c)
    U (C K) ⟨ha.trans_le hga.2, hb.trans_le hgb.2⟩ (fun _ _ => hc) (fun y hy => by
      have he := hode y (Ioo_subset_Icc_self hy)
      change -ν * U.fxx y + c * screenedGreenSolve D ν c ga gb f y = f y at he
      change -ν * U.fxx y + 0 * U.fx y + c * screenedGreenSolve D ν c ga gb f y ≤ -ν * 0 + 0 * 0 + c * K
      simpa only [mul_zero, zero_mul, add_zero, zero_add, he] using (abs_le.mp (hM y (Ioo_subset_Icc_self hy))).2.trans hK)
  have hlo := elliptic_1d_dirichlet_residual_comparison hν (b := fun _ => 0) (c := fun _ => c)
    (C (-K)) U ⟨hga.1.trans_eq ha.symm, hgb.1.trans_eq hb.symm⟩ (fun _ _ => hc) (fun y hy => by
      have he := hode y (Ioo_subset_Icc_self hy)
      change -ν * U.fxx y + c * screenedGreenSolve D ν c ga gb f y = f y at he
      change -ν * 0 + 0 * 0 + c * (-K) ≤ -ν * U.fxx y + 0 * U.fx y + c * screenedGreenSolve D ν c ga gb f y
      simpa only [mul_zero, zero_mul, add_zero, zero_add, he, mul_neg] using
        (neg_le_neg hK).trans (abs_le.mp (hM y (Ioo_subset_Icc_self hy))).1)
  exact fun x hx => abs_le.mpr ⟨hlo x hx, hup x hx⟩

/-- The additive uniform maximum bound. -/
theorem screenedGreenSolve_abs_le {D : Domain1D} {ν c ga gb M : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hf : ContinuousOn f D.closed) (hM : ∀ y ∈ D.closed, |f y| ≤ M) :
    ∀ x ∈ D.closed, |screenedGreenSolve D ν c ga gb f x| ≤ max |ga| |gb| + M / c := by
  intro x hx
  have hM₀ := (abs_nonneg (f x)).trans (hM x hx)
  exact (screenedGreenSolve_abs_le_max hν hc hf hM x hx).trans
    (max_le (le_add_of_nonneg_right (div_nonneg hM₀ hc.le))
      (le_add_of_nonneg_left ((abs_nonneg ga).trans (le_max_left _ _))))

private theorem green_bound (D : Domain1D) (ν c : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ D.closed, ∀ y ∈ D.closed, ‖screenedGreen1D D ν c x y‖ ≤ B := by
  have hD : IsCompact D.closed := isCompact_Icc
  obtain ⟨B, hB⟩ := (hD.prod hD).exists_bound_of_continuousOn (screenedGreen1D_continuous D ν c).continuousOn
  exact ⟨max 0 B, le_max_left _ _, fun x hx y hy => (hB (x, y) ⟨hx, hy⟩).trans (le_max_right _ _)⟩

/-- An integrable source (in particular a bounded measurable source) yields a continuous solution. -/
theorem screenedGreenSolve_cont_of_integrable {D : Domain1D} {ν c ga gb : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f D.closed) : ContinuousOn (screenedGreenSolve D ν c ga gb f) D.closed := by
  intro x hx
  unfold screenedGreenSolve
  apply ContinuousWithinAt.add (Continuous.continuousWithinAt (by fun_prop))
  simp only [intervalIntegral.integral_of_le D.hab.le, restrict_Ioc_eq_restrict_Icc]
  obtain ⟨B, _, hB⟩ := green_bound D ν c
  apply tendsto_integral_filter_of_dominated_convergence (fun y => B * ‖f y‖)
  · exact Eventually.of_forall fun z => (green_integrand_cont D ν c z).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet D.closed)] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB z hz y hy) (norm_nonneg _)
  · exact hf.norm.const_mul B
  · filter_upwards with y
    apply Tendsto.mul_const
    exact ((screenedGreen1D_continuous D ν c).comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt

/-- Bounded measurable forcing on the closed interval. -/
theorem screenedGreenSolve_cont_of_meas_bound {D : Domain1D} {ν c ga gb M : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict D.closed)) (hM : ∀ x ∈ D.closed, |f x| ≤ M) :
    ContinuousOn (screenedGreenSolve D ν c ga gb f) D.closed := by
  let inst : IsFiniteMeasure (volume.restrict D.closed) := Real.isFiniteMeasure_restrict_Icc _ _
  apply screenedGreenSolve_cont_of_integrable
  exact (integrable_const M).mono' hf ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
    simpa only [Real.norm_eq_abs] using hM x hx)

/-- Dominated pointwise convergence of sources passes through the Green solution operator. -/
theorem screenedGreenSolve_tendsto_of_pointwise {D : Domain1D} {ν c ga gb M : ℝ}
    {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict D.closed))
    (hM : ∀ n y, y ∈ D.closed → |f n y| ≤ M)
    (hlim : ∀ y ∈ D.closed, Tendsto (fun n => f n y) atTop (𝓝 (F y))) (x : ℝ) :
    Tendsto (fun n => screenedGreenSolve D ν c ga gb (f n) x) atTop
      (𝓝 (screenedGreenSolve D ν c ga gb F x)) := by
  simp only [screenedGreenSolve, intervalIntegral.integral_of_le D.hab.le, restrict_Ioc_eq_restrict_Icc]
  apply Tendsto.const_add
  let K := fun y => screenedGreen1D D ν c x y
  have hK := green_integrand_cont D ν c x
  let inst : IsFiniteMeasure (volume.restrict D.closed) := Real.isFiniteMeasure_restrict_Icc _ _
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact D.closed).exists_bound_of_continuousOn hK.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => max 0 B * M)
  · exact Eventually.of_forall fun n => hK.aestronglyMeasurable.mul (hf n)
  · refine Eventually.of_forall fun n => (ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_
    rw [norm_mul, Real.norm_eq_abs (f n y)]
    exact mul_le_mul ((hB y hy).trans (le_max_right _ _)) (hM n y hy) (abs_nonneg _) (le_max_left _ _)
  · exact integrable_const _
  · exact (ae_restrict_mem measurableSet_Icc).mono fun y hy => (hlim y hy).const_mul (K y)

set_option maxHeartbeats 600000 in
/-- A bound for the spatial derivative uniform over all continuous sources with the same bound. -/
theorem screenedGreenSolveDeriv_uniform_bound (D : Domain1D) (ν c ga gb M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℝ, (∀ y ∈ D.closed, |f y| ≤ M) →
      ∀ x ∈ D.closed, |screenedGreenSolveDeriv D ν c ga gb f x| ≤ C := by
  let k := Real.sqrt (c / ν)
  let S := Real.sinh (k * D.length)
  let A := fun x => (-ga * k * Real.cosh (k * (D.b - x)) + gb * k * Real.cosh (k * (x - D.a))) / S
  let L := fun p : ℝ × ℝ => Real.cosh (k * (p.1 - D.a)) * Real.sinh (k * (D.b - p.2)) / (ν * S)
  let R := fun p : ℝ × ℝ => -(Real.sinh (k * (p.2 - D.a)) * Real.cosh (k * (D.b - p.1))) / (ν * S)
  have hcA : Continuous A := by dsimp only [A]; fun_prop
  have hcL : Continuous L := by dsimp only [L]; fun_prop
  have hcR : Continuous R := by dsimp only [R]; fun_prop
  have hD : IsCompact D.closed := isCompact_Icc
  obtain ⟨a, ha⟩ := hD.exists_bound_of_continuousOn hcA.continuousOn
  obtain ⟨l, hl⟩ := (hD.prod hD).exists_bound_of_continuousOn hcL.continuousOn
  obtain ⟨r, hr⟩ := (hD.prod hD).exists_bound_of_continuousOn hcR.continuousOn
  let B := max (max 0 l) r
  refine ⟨max 0 a + B * max 0 M * D.length, ?_, ?_⟩
  · exact add_nonneg (le_max_left _ _)
      (mul_nonneg (mul_nonneg ((le_max_left 0 l).trans (le_max_left _ _)) (le_max_left _ _)) D.length_pos.le)
  intro f hf x hx
  have hK (y : ℝ) (hy : y ∈ D.closed) : ‖screenedGreen1DDeriv D ν c x y‖ ≤ B := by
    by_cases h : x ≤ y
    · simpa only [screenedGreen1DDeriv, ite_eq_left h] using
        (hl (x, y) ⟨hx, hy⟩).trans ((le_max_right 0 l).trans (le_max_left (max 0 l) r))
    · simpa only [screenedGreen1DDeriv, ite_eq_right h] using (hr (x, y) ⟨hx, hy⟩).trans (le_max_right (max 0 l) r)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := D.a) (b := D.b) (C := B * max 0 M)
    (f := fun y => screenedGreen1DDeriv D ν c x y * f y) (fun y hy => by
      rw [uIoc_of_le D.hab.le] at hy
      rw [norm_mul, Real.norm_eq_abs (f y)]
      exact mul_le_mul (hK y ⟨hy.1.le, hy.2⟩) ((hf y ⟨hy.1.le, hy.2⟩).trans (le_max_right _ _))
        (abs_nonneg _) ((le_max_left 0 l).trans (le_max_left _ _)))
  rw [abs_of_pos (sub_pos.mpr D.hab)] at hi
  exact (norm_add_le (A x) _).trans (add_le_add ((ha x hx).trans (le_max_right _ _)) hi)

/-- Uniform Lipschitz control on the closed interval for a bounded family of continuous sources. -/
theorem screenedGreenSolve_uniform_lipschitz (D : Domain1D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (ga gb M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℝ, ContinuousOn f D.closed →
      (∀ y ∈ D.closed, |f y| ≤ M) → ∀ x ∈ D.closed, ∀ y ∈ D.closed,
      dist (screenedGreenSolve D ν c ga gb f x) (screenedGreenSolve D ν c ga gb f y) ≤ C * dist x y := by
  obtain ⟨C, hC, hbound⟩ := screenedGreenSolveDeriv_uniform_bound D ν c ga gb M
  refine ⟨C, hC, fun f hf hb x hx y hy => ?_⟩
  simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (screenedGreenSolveJet D hν hc ga gb hf).deriv
    (fun z hz => by
      change ‖screenedGreenSolveDeriv D ν c ga gb f z‖ ≤ C
      rw [Real.norm_eq_abs]
      exact hbound f hb z hz) (convex_Icc _ _) hy hx

/-- The first and second closed-interval derivatives of the Green solution. -/
theorem screenedGreenSolve_hasDerivWithinAt {D : Domain1D} {ν c ga gb : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hf : ContinuousOn f D.closed) {x : ℝ} (hx : x ∈ D.closed) :
    HasDerivWithinAt (screenedGreenSolve D ν c ga gb f) (screenedGreenSolveDeriv D ν c ga gb f x) D.closed x ∧
      HasDerivWithinAt (screenedGreenSolveDeriv D ν c ga gb f)
        ((c * screenedGreenSolve D ν c ga gb f x - f x) / ν) D.closed x := by
  let J := screenedGreenSolveJet D hν hc ga gb hf
  exact ⟨J.deriv x hx, J.deriv2 x hx⟩

/-- The linear Dirichlet solution is uniquely represented by the Green formula. -/
theorem screenedGreenSolve_eq_of_jet {D : Domain1D} {ν c ga gb : ℝ} {f u : ℝ → ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hf : ContinuousOn f D.closed) (U : SpaceJet2On D u)
    (ha : u D.a = ga) (hb : u D.b = gb)
    (he : ∀ x ∈ D.interior, -ν * U.fxx x + c * u x = f x) :
    EqOn u (screenedGreenSolve D ν c ga gb f) D.closed := by
  let J := (screenedGreenSolveJet D hν hc ga gb hf).toSpaceJet2On
  obtain ⟨hode, hga, hgb⟩ := screenedGreenSolve_equation D hν hc ga gb hf
  have hres x (hx : x ∈ D.interior) :
      -ν * U.fxx x + 0 * U.fx x + c * u x =
        -ν * J.fxx x + 0 * J.fx x + c * screenedGreenSolve D ν c ga gb f x := by
    simp only [zero_mul, add_zero, he x hx]
    exact (hode x (Ioo_subset_Icc_self hx)).symm
  have h₁ := elliptic_1d_dirichlet_residual_comparison hν (b := fun _ => 0) (c := fun _ => c) U J
    ⟨(ha.trans hga.symm).le, (hb.trans hgb.symm).le⟩ (fun _ _ => hc) (fun x hx => (hres x hx).le)
  have h₂ := elliptic_1d_dirichlet_residual_comparison hν (b := fun _ => 0) (c := fun _ => c) J U
    ⟨(ha.trans hga.symm).ge, (hb.trans hgb.symm).ge⟩ (fun _ _ => hc) (fun x hx => (hres x hx).ge)
  exact fun _ hx => le_antisymm (h₁ _ hx) (h₂ _ hx)

/-- Classical no-drift Dirichlet solutions, with second-order jets on the closed interval. -/
def IsDirichletSemilinearSolution (D : Domain1D) (ν ga gb : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ J : StrongSpaceC2On D u, u D.a = ga ∧ u D.b = gb ∧
    ∀ x ∈ D.interior, -ν * J.fxx x + F x (u x) = 0

private theorem closed_ge_of_monotone_limit {D : Domain1D} {u : ℕ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hb : ∀ n x, x ∈ D.closed → a x ≤ u n x ∧ u n x ≤ b x)
    (hmon : ∀ x ∈ D.closed, Monotone (fun n => u n x) ∨ Antitone (fun n => u n x)) :
    ∃ U : ℝ → ℝ, (∀ x ∈ D.closed, a x ≤ U x ∧ U x ≤ b x) ∧
      ∀ x ∈ D.closed, Tendsto (fun n => u n x) atTop (𝓝 (U x)) := by
  classical
  let U := fun x => if Monotone (fun n => u n x) then ⨆ n, u n x else ⨅ n, u n x
  have ht (x : ℝ) (hx : x ∈ D.closed) : Tendsto (fun n => u n x) atTop (𝓝 (U x)) := by
    by_cases h : Monotone (fun n => u n x)
    · simp only [U, ite_eq_left h]
      exact tendsto_atTop_ciSup h ⟨b x, by rintro _ ⟨n, rfl⟩; exact (hb n x hx).2⟩
    · simp only [U, ite_eq_right h]
      exact tendsto_atTop_ciInf ((hmon x hx).resolve_left h)
        ⟨a x, by rintro _ ⟨n, rfl⟩; exact (hb n x hx).1⟩
  exact ⟨U, fun x hx => ⟨ge_of_tendsto (ht x hx) (Eventually.of_forall fun n => (hb n x hx).1),
    le_of_tendsto (ht x hx) (Eventually.of_forall fun n => (hb n x hx).2)⟩, ht⟩

/-- A pointwise limit of a uniformly bounded family of Green solves is continuous on the interval. -/
theorem screenedGreenSolve_continuousOn_of_sequence {D : Domain1D} {ν c ga gb M : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {f : ℕ → ℝ → ℝ} {U : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) D.closed) (hM : ∀ n x, x ∈ D.closed → |f n x| ≤ M)
    (hu : ∀ x ∈ D.closed, Tendsto (fun n => screenedGreenSolve D ν c ga gb (f n) x) atTop (𝓝 (U x))) :
    ContinuousOn U D.closed := by
  obtain ⟨C, hC, hLip⟩ := screenedGreenSolve_uniform_lipschitz D hν hc ga gb M
  have hL : LipschitzOnWith ⟨C, hC⟩ U D.closed := LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    le_of_tendsto ((hu x hx).dist (hu y hy)) (Eventually.of_forall fun n => hLip (f n) (hf n) (hM n) x hx y hy)
  exact hL.continuousOn

private def barrierBand (D : Domain1D) (α β : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)}

private theorem green_preserves_band {D : Domain1D} {ν c ga gb : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β fa fb f : ℝ → ℝ} (A : SpaceJet2On D α) (B : SpaceJet2On D β)
    (henda : α D.a ≤ ga ∧ α D.b ≤ gb) (hendb : ga ≤ β D.a ∧ gb ≤ β D.b)
    (ha : ∀ x ∈ D.interior, -ν * A.fxx x + c * α x ≤ fa x)
    (hb : ∀ x ∈ D.interior, fb x ≤ -ν * B.fxx x + c * β x)
    (hf : ContinuousOn f D.closed)
    (hab : ∀ x ∈ D.interior, fa x ≤ f x ∧ f x ≤ fb x) :
    ∀ x ∈ D.closed, α x ≤ screenedGreenSolve D ν c ga gb f x ∧ screenedGreenSolve D ν c ga gb f x ≤ β x := by
  let J := (screenedGreenSolveJet D hν hc ga gb hf).toSpaceJet2On
  obtain ⟨he, hleft, hright⟩ := screenedGreenSolve_equation D hν hc ga gb hf
  have he' : ∀ x ∈ D.interior, -ν * J.fxx x + c * screenedGreenSolve D ν c ga gb f x = f x :=
    fun x hx => he x (Ioo_subset_Icc_self hx)
  have hlo := elliptic_1d_dirichlet_residual_comparison hν (b := fun _ => 0) (c := fun _ => c) A J
    ⟨henda.1.trans_eq hleft.symm, henda.2.trans_eq hright.symm⟩ (fun _ _ => hc) (fun x hx => by
      simpa only [zero_mul, add_zero, he' x hx] using (ha x hx).trans (hab x hx).1)
  have hup := elliptic_1d_dirichlet_residual_comparison hν (b := fun _ => 0) (c := fun _ => c) J B
    ⟨hleft.trans_le hendb.1, hright.trans_le hendb.2⟩ (fun _ _ => hc) (fun x hx => by
      simpa only [zero_mul, add_zero, he' x hx] using (hab x hx).2.trans (hb x hx))
  exact fun x hx => ⟨hlo x hx, hup x hx⟩

set_option maxHeartbeats 1200000 in
/-- Monotone Green iteration in a forward-invariant band of continuous functions. -/
theorem elliptic_1d_monotone_green_extremal_of_preserves_band
    {D : Domain1D} {ν c ga gb : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hα : ContinuousOn α D.closed) (hβ : ContinuousOn β D.closed)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ D.closed, MonotoneOn (fun s => c * s - F x s) (Icc (α x) (β x)))
    (hpreserve : ∀ u : ℝ → ℝ, ContinuousOn (fun x => c * u x - F x (u x)) D.closed →
      (∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ β x) →
      ∀ x ∈ D.closed, α x ≤ screenedGreenSolve D ν c ga gb (fun y => c * u y - F y (u y)) x ∧
        screenedGreenSolve D ν c ga gb (fun y => c * u y - F y (u y)) x ≤ β x) :
    ∃ u v, IsDirichletSemilinearSolution D ν ga gb F u ∧ IsDirichletSemilinearSolution D ν ga gb F v ∧
      (∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ v x ∧ v x ≤ β x) ∧
      ∀ w, IsDirichletSemilinearSolution D ν ga gb F w →
        (∀ x ∈ D.closed, α x ≤ w x ∧ w x ≤ β x) →
        ∀ x ∈ D.closed, u x ≤ w x ∧ w x ≤ v x := by
  let G := fun p : ℝ × ℝ => c * p.2 - F p.1 p.2
  let f := fun (u : ℝ → ℝ) (x : ℝ) => G (x, u x)
  let T := fun (u : ℝ → ℝ) => screenedGreenSolve D ν c ga gb (f u)
  let Band := fun u : ℝ → ℝ => ∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ β x
  have hGc : ContinuousOn G (barrierBand D α β) := (continuous_snd.continuousOn.const_mul c).sub hF
  have hmap (u : ℝ → ℝ) (hu : Band u) : MapsTo (fun x => (x, u x)) D.closed (barrierBand D α β) :=
    fun x hx => ⟨hx, hu x hx⟩
  have hfc (u : ℝ → ℝ) (hu : Band u) (huc : ContinuousOn u D.closed) : ContinuousOn (f u) D.closed :=
    hGc.comp (continuous_id.continuousOn.prodMk huc) (hmap u hu)
  let S := {u : ℝ → ℝ | ContinuousOn u D.closed ∧ Band u}
  have hTs : MapsTo T S S := by
    rintro u ⟨huc, hu⟩
    refine ⟨(screenedGreenSolveJet D hν hc ga gb (hfc u hu huc)).continuousOn, ?_⟩
    exact hpreserve u (hfc u hu huc) hu
  have hTmono {u v : ℝ → ℝ} (hu : u ∈ S) (hv : v ∈ S) (hle : ∀ x ∈ D.closed, u x ≤ v x) :
      ∀ x ∈ D.closed, T u x ≤ T v x := screenedGreenSolve_mono hν hc
    (hfc u hu.2 hu.1) (hfc v hv.2 hv.1) le_rfl le_rfl (fun x hx => hmono x hx (hu.2 x hx) (hv.2 x hx) (hle x hx))
  let a := fun n => T^[n] α
  let b := fun n => T^[n] β
  have ha0 : α ∈ S := ⟨hα, fun x hx => ⟨le_rfl, hαβ x hx⟩⟩
  have hb0 : β ∈ S := ⟨hβ, fun x hx => ⟨hαβ x hx, le_rfl⟩⟩
  have ha (n : ℕ) : a n ∈ S := hTs.iterate n ha0
  have hb (n : ℕ) : b n ∈ S := hTs.iterate n hb0
  have hasucc (n : ℕ) : a (n + 1) = T (a n) := Function.iterate_succ_apply' T n α
  have hbsucc (n : ℕ) : b (n + 1) = T (b n) := Function.iterate_succ_apply' T n β
  have hinc (n : ℕ) : ∀ x ∈ D.closed, a n x ≤ a (n + 1) x := by
    induction n with
    | zero => exact (fun x hx => (ha 1).2 x hx |>.1)
    | succ n ih =>
      intro x hx
      calc
        a (n + 1) x = T (a n) x := congrFun (hasucc n) x
        _ ≤ T (a (n + 1)) x := hTmono (ha n) (ha (n + 1)) ih x hx
        _ = a (n + 1 + 1) x := (congrFun (hasucc (n + 1)) x).symm
  have hdec (n : ℕ) : ∀ x ∈ D.closed, b (n + 1) x ≤ b n x := by
    induction n with
    | zero => exact (fun x hx => (hb 1).2 x hx |>.2)
    | succ n ih =>
      intro x hx
      calc
        b (n + 1 + 1) x = T (b (n + 1)) x := congrFun (hbsucc (n + 1)) x
        _ ≤ T (b n) x := hTmono (hb (n + 1)) (hb n) ih x hx
        _ = b (n + 1) x := (congrFun (hbsucc n) x).symm
  obtain ⟨u, hu, hlu⟩ := closed_ge_of_monotone_limit (fun n => (ha n).2)
    (fun x hx => Or.inl (monotone_nat_of_le_succ fun n => hinc n x hx))
  obtain ⟨v, hv, hlv⟩ := closed_ge_of_monotone_limit (fun n => (hb n).2)
    (fun x hx => Or.inr (antitone_nat_of_succ_le fun n => hdec n x hx))
  obtain ⟨MA, hMA⟩ := (isCompact_Icc : IsCompact D.closed).exists_bound_of_continuousOn (hfc α ha0.2 ha0.1)
  obtain ⟨MB, hMB⟩ := (isCompact_Icc : IsCompact D.closed).exists_bound_of_continuousOn (hfc β hb0.2 hb0.1)
  have hM {w} (hw : Band w) (x : ℝ) (hx : x ∈ D.closed) : |f w x| ≤ max MA MB := by
    have hl := hmono x hx ⟨le_rfl, hαβ x hx⟩ (hw x hx) (hw x hx).1
    have hr := hmono x hx (hw x hx) ⟨hαβ x hx, le_rfl⟩ (hw x hx).2
    exact abs_le.mpr ⟨(neg_le_neg ((hMA x hx).trans (le_max_left _ _))).trans ((neg_abs_le (f α x)).trans hl),
      hr.trans ((le_abs_self (f β x)).trans ((hMB x hx).trans (le_max_right _ _)))⟩
  have hfix (z : ℕ → ℝ → ℝ) (hz : ∀ n, z n ∈ S) (hzs : ∀ n, z (n + 1) = T (z n))
      (w : ℝ → ℝ) (hw : Band w) (ht : ∀ x ∈ D.closed, Tendsto (fun n => z n x) atTop (𝓝 (w x))) :
      ContinuousOn w D.closed ∧ ∀ x ∈ D.closed, w x = T w x := by
    have hfc' (n : ℕ) := hfc (z n) (hz n).2 (hz n).1
    have hM' n := hM (hz n).2
    have hshift (x : ℝ) (hx : x ∈ D.closed) : Tendsto (fun n => T (z n) x) atTop (𝓝 (w x)) := by
      simp only [← hzs]
      exact (ht x hx).comp (tendsto_add_atTop_nat 1)
    refine ⟨screenedGreenSolve_continuousOn_of_sequence hν hc hfc' hM' hshift, ?_⟩
    intro x hx
    apply tendsto_nhds_unique (hshift x hx)
    have hm (n : ℕ) : AEStronglyMeasurable (f (z n)) (volume.restrict D.closed) :=
      ((hfc' n).integrableOn_compact isCompact_Icc).aestronglyMeasurable
    refine screenedGreenSolve_tendsto_of_pointwise hm hM' (fun y hy => ?_) x
    exact Tendsto.comp (hGc (y, w y) (hmap w hw hy)) (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun n => (y, z n y)) (tendsto_const_nhds.prodMk_nhds (ht y hy))
      (Eventually.of_forall fun n => hmap (z n) (hz n).2 hy))
  obtain ⟨huc, hfu⟩ := hfix a ha hasucc u hu hlu
  obtain ⟨hvc, hfv⟩ := hfix b hb hbsucc v hv hlv
  have hsol (w : ℝ → ℝ) (hw : Band w) (hwc : ContinuousOn w D.closed) (he : ∀ x ∈ D.closed, w x = T w x) :
      IsDirichletSemilinearSolution D ν ga gb F w := by
    let J := screenedGreenSolveJet D hν hc ga gb (hfc w hw hwc)
    have hclosed : EqOn w (T w) D.closed := fun x hx => he x hx
    let K : StrongSpaceC2On D w := {
      fx := J.fx
      fxx := J.fxx
      deriv := fun x hx => (J.deriv x hx).congr_of_mem (fun y hy => hclosed hy) hx
      deriv2 := J.deriv2
      continuous_fxx := J.continuous_fxx }
    obtain ⟨hode, hla, hlb⟩ := screenedGreenSolve_equation D hν hc ga gb (hfc w hw hwc)
    refine ⟨K, (he D.a ⟨le_rfl, D.hab.le⟩).trans hla, (he D.b ⟨D.hab.le, le_rfl⟩).trans hlb,
      fun x hx => ?_⟩
    have hc' := hode x (Ioo_subset_Icc_self hx)
    change -ν * K.fxx x + c * T w x = c * w x - F x (w x) at hc'
    rw [← he x (Ioo_subset_Icc_self hx)] at hc'
    linarith
  have huw := hsol u hu huc hfu
  have hvw := hsol v hv hvc hfv
  have htrap (w : ℝ → ℝ) (hws : IsDirichletSemilinearSolution D ν ga gb F w) (hw : Band w) :
      ∀ x ∈ D.closed, u x ≤ w x ∧ w x ≤ v x := by
    obtain ⟨W, hwa, hwb, hwe⟩ := hws
    have hwS : w ∈ S := ⟨W.continuousOn, hw⟩
    have hf' := hfc w hw W.continuousOn
    let J := (screenedGreenSolveJet D hν hc ga gb hf').toSpaceJet2On
    obtain ⟨he, hE₁, hE₂⟩ := screenedGreenSolve_equation D hν hc ga gb hf'
    have hew (x : ℝ) (hx : x ∈ D.interior) :
        -ν * W.fxx x + c * w x = -ν * J.fxx x + c * T w x := by
      have hwx := hwe x hx
      have hTx := he x (Ioo_subset_Icc_self hx)
      change -ν * J.fxx x + c * T w x = c * w x - F x (w x) at hTx
      linarith
    have hl := elliptic_1d_dirichlet_residual_comparison hν (b := fun _ => 0) (c := fun _ => c)
      W.toSpaceJet2On J ⟨(hwa.trans hE₁.symm).le, (hwb.trans hE₂.symm).le⟩ (fun _ _ => hc)
      (fun x hx => by simpa only [zero_mul, add_zero, StrongSpaceC2On.toSpaceJet2On] using (hew x hx).le)
    have hr := elliptic_1d_dirichlet_residual_comparison hν (b := fun _ => 0) (c := fun _ => c)
      J W.toSpaceJet2On ⟨(hE₁.trans hwa.symm).le, (hE₂.trans hwb.symm).le⟩ (fun _ _ => hc)
      (fun x hx => by simpa only [zero_mul, add_zero, StrongSpaceC2On.toSpaceJet2On] using (hew x hx).ge)
    have hseq (n : ℕ) : ∀ x ∈ D.closed, a n x ≤ w x ∧ w x ≤ b n x := by
      induction n with
      | zero => exact hw
      | succ n ih =>
        rw [hasucc, hbsucc]
        exact fun x hx => ⟨(hTmono (ha n) hwS (fun y hy => (ih y hy).1) x hx).trans (hr x hx),
          (hl x hx).trans (hTmono hwS (hb n) (fun y hy => (ih y hy).2) x hx)⟩
    exact fun x hx => ⟨le_of_tendsto (hlu x hx) (Eventually.of_forall fun n => (hseq n x hx).1),
      ge_of_tendsto (hlv x hx) (Eventually.of_forall fun n => (hseq n x hx).2)⟩
  exact ⟨u, v, huw, hvw, fun x hx => ⟨(hu x hx).1, (htrap v hvw hv x hx).1, (hv x hx).2⟩, htrap⟩

/-- Monotone iteration from both obstacles produces the least and greatest classical solutions in the band. -/
theorem elliptic_1d_monotone_barrier_extremal {D : Domain1D} {ν c ga gb : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (A : SpaceJet2On D α) (B : SpaceJet2On D β)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hA : ∀ x ∈ D.interior, -ν * A.fxx x + F x (α x) ≤ 0)
    (hB : ∀ x ∈ D.interior, 0 ≤ -ν * B.fxx x + F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ D.closed, MonotoneOn (fun s => c * s - F x s) (Icc (α x) (β x))) :
    ∃ u v, IsDirichletSemilinearSolution D ν ga gb F u ∧ IsDirichletSemilinearSolution D ν ga gb F v ∧
      (∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ v x ∧ v x ≤ β x) ∧
      ∀ w, IsDirichletSemilinearSolution D ν ga gb F w →
        (∀ x ∈ D.closed, α x ≤ w x ∧ w x ≤ β x) →
        ∀ x ∈ D.closed, u x ≤ w x ∧ w x ≤ v x := by
  apply elliptic_1d_monotone_green_extremal_of_preserves_band hν hc A.continuousOn B.continuousOn
    hαβ hF hmono
  intro u hfu hu
  apply green_preserves_band hν hc A B ⟨hleft.1, hright.1⟩ ⟨hleft.2, hright.2⟩
    (fa := fun x => c * α x - F x (α x)) (fb := fun x => c * β x - F x (β x))
    (fun x hx => by linarith [hA x hx]) (fun x hx => by linarith [hB x hx]) hfu
  intro x hx
  have hxc := Ioo_subset_Icc_self hx
  exact ⟨hmono x hxc ⟨le_rfl, hαβ x hxc⟩ (hu x hxc) (hu x hxc).1,
    hmono x hxc (hu x hxc) ⟨hαβ x hxc, le_rfl⟩ (hu x hxc).2⟩

/-- No-drift Dirichlet comparison only needs a weak reaction inequality where the order is reversed. -/
theorem elliptic_1d_dirichlet_semilinear_comparison {D : Domain1D} {ν : ℝ} (hν : 0 < ν)
    {F : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} (U : SpaceJet2On D u) (V : SpaceJet2On D v)
    (hends : u D.a ≤ v D.a ∧ u D.b ≤ v D.b)
    (hreact : ∀ x ∈ D.interior, v x < u x → F x (v x) ≤ F x (u x))
    (hres : ∀ x ∈ D.interior, -ν * U.fxx x + F x (u x) ≤ -ν * V.fxx x + F x (v x)) :
    ∀ x ∈ D.closed, u x ≤ v x := by
  intro z hz
  by_contra! hpos
  let q := fun x => (x - D.a) * (D.b - x)
  let q' := fun x => (D.b - x) - (x - D.a)
  have hq (x : ℝ) : HasDerivAt q (q' x) x := by
    have H := ((hasDerivAt_id x).sub_const D.a).mul ((hasDerivAt_id x).const_sub D.b)
    exact H.congr_deriv (by dsimp only [q', id_eq]; ring)
  have hq' (x : ℝ) : HasDerivAt q' (-2) x := by
    have H := ((hasDerivAt_id x).const_sub D.b).sub ((hasDerivAt_id x).sub_const D.a)
    exact H.congr_deriv (by norm_num)
  have hq₀ (x : ℝ) (hx : x ∈ D.closed) : 0 ≤ q x := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  let e := (u z - v z) / (q z + 1)
  have he : 0 < e := div_pos (sub_pos.mpr hpos) (by linarith [hq₀ z hz])
  have heq : e * (q z + 1) = u z - v z := div_mul_cancel₀ _ (by linarith [hq₀ z hz])
  let w := fun x => u x - v x - e * q x
  let J : SpaceJet2On D w := {
    fx := fun x => U.fx x - V.fx x - e * q' x
    fxx := fun x => U.fxx x - V.fxx x - e * (-2)
    interior_deriv := fun x hx =>
      ⟨((U.interior_deriv x hx).1.sub (V.interior_deriv x hx).1).sub ((hq x).const_mul e),
        ((U.interior_deriv x hx).2.sub (V.interior_deriv x hx).2).sub ((hq' x).const_mul e)⟩
    left_deriv := (U.left_deriv.sub V.left_deriv).sub ((hq _).const_mul e).hasDerivWithinAt
    right_deriv := (U.right_deriv.sub V.right_deriv).sub ((hq _).const_mul e).hasDerivWithinAt }
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ J.continuousOn
  have hwz : 0 < w z := by dsimp only [w]; linarith [he, heq]
  have hwx := hwz.trans_le (hm hz)
  have ha : w D.a ≤ 0 := by simpa [w, q] using sub_nonpos.mpr hends.1
  have hb : w D.b ≤ 0 := by simpa [w, q] using sub_nonpos.mpr hends.2
  have hi : x ∈ D.interior := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · intro he'
      subst x
      exact (not_lt_of_ge ha) hwx
    · intro he'
      subst x
      exact (not_lt_of_ge hb) hwx
  have hvu : v x < u x := by
    change 0 < u x - v x - e * q x at hwx
    linarith [mul_nonneg he.le (hq₀ x hx)]
  have hd : U.fxx x - V.fxx x - e * (-2) ≤ 0 := (spaceJet2On_at_interior_max J hi hm).2
  have hneg : U.fxx x - V.fxx x < 0 := by linarith
  nlinarith [hres x hi, hreact x hi hvu, mul_neg_of_pos_of_neg hν hneg]

/-- Weak monotonicity of the reaction in the band gives uniqueness on the closed interval. -/
theorem elliptic_1d_monotone_barrier_exists_unique {D : Domain1D} {ν c ga gb : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (A : SpaceJet2On D α) (B : SpaceJet2On D β)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hA : ∀ x ∈ D.interior, -ν * A.fxx x + F x (α x) ≤ 0)
    (hB : ∀ x ∈ D.interior, 0 ≤ -ν * B.fxx x + F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ D.closed, MonotoneOn (fun s => c * s - F x s) (Icc (α x) (β x)))
    (hreact : ∀ x ∈ D.interior, MonotoneOn (F x) (Icc (α x) (β x))) :
    ∃ u, IsDirichletSemilinearSolution D ν ga gb F u ∧ (∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ β x) ∧
      ∀ v, IsDirichletSemilinearSolution D ν ga gb F v →
        (∀ x ∈ D.closed, α x ≤ v x ∧ v x ≤ β x) → EqOn u v D.closed := by
  obtain ⟨u, w, hu, _, hub, ht⟩ :=
    elliptic_1d_monotone_barrier_extremal hν hc A B hαβ hleft hright hA hB hF hmono
  have hband (x : ℝ) (hx : x ∈ D.closed) : u x ∈ Icc (α x) (β x) :=
    ⟨(hub x hx).1, (hub x hx).2.1.trans (hub x hx).2.2⟩
  refine ⟨u, hu, hband, fun v hv hvb x hx => le_antisymm (ht v hv hvb x hx).1 ?_⟩
  obtain ⟨U, hua, hub, hu⟩ := hu
  obtain ⟨V, hva, hvb', hv⟩ := hv
  exact elliptic_1d_dirichlet_semilinear_comparison hν V.toSpaceJet2On U.toSpaceJet2On
    ⟨(hva.trans hua.symm).le, (hvb'.trans hub.symm).le⟩
    (fun y hy hlt => hreact y hy (hband y (Ioo_subset_Icc_self hy)) (hvb y (Ioo_subset_Icc_self hy)) hlt.le)
    (fun y hy => ((hv y hy).trans (hu y hy).symm).le) x hx

inductive PowerLayerKind
  | firstOrder
  | secondOrder

/-- Data for a scalar boundary problem with a root of prescribed multiplicity. -/
structure MultipleRootBVP1D where
  dom : Domain1D
  diffusion : ℝ
  diffusion_pos : 0 < diffusion
  drift : ℝ → ℝ
  reaction : ℝ → ℝ → ℝ
  root : ℝ → ℝ
  multiplicity : ℕ
  multiple : 2 ≤ multiplicity
  left : ℝ
  right : ℝ

/-- Data for a first-order crossing problem, with a left Cauchy value. -/
structure ExchangeCauchy1D where
  dom : Domain1D
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  crossing : ℝ
  crossing_mem : crossing ∈ dom.interior
  speed : ℝ → ℝ
  reaction : ℝ → ℝ → ℝ
  initial : ℝ

/-- Data for a second-order regularization of a crossing problem. -/
structure ExchangeRegularizedBVP1D where
  dom : Domain1D
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  mu : ℝ
  mu_pos : 0 < mu
  crossing : ℝ
  crossing_mem : crossing ∈ dom.interior
  drift : ℝ → ℝ
  reaction : ℝ → ℝ → ℝ
  left : ℝ
  right : ℝ

end
end M8bCoupledRoots

