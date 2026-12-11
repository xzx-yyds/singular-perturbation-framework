/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib

/-! # One-dimensional problem semantics and local regularity -/

namespace M7a1D

open Set Function
open scoped Topology

noncomputable section

structure Domain1D where
  a : ℝ
  b : ℝ
  hab : a < b

def Domain1D.length (D : Domain1D) : ℝ := D.b - D.a

theorem Domain1D.length_pos (D : Domain1D) : 0 < D.length := sub_pos.mpr D.hab

def Domain1D.closed (D : Domain1D) : Set ℝ := Icc D.a D.b

def Domain1D.interior (D : Domain1D) : Set ℝ := Ioo D.a D.b

inductive TimeMode
  | stationary
  | ivp (t0 t1 : ℝ) (ht : t0 < t1)
  | periodic (T : ℝ) (hT : 0 < T)

inductive BoundaryKind
  | dirichlet
  | neumannFlux
  | robinOutward

/-- Boundary data use the outward normal; `beta` multiplies the outward derivative. -/
structure BoundaryOp1D where
  alpha : ℝ
  beta : ℝ
  g : ℝ → ℝ

def BoundaryOp1D.dirichlet (g : ℝ → ℝ) : BoundaryOp1D := ⟨1, 0, g⟩

def BoundaryOp1D.neumann (g : ℝ → ℝ) : BoundaryOp1D := ⟨0, 1, g⟩

def BoundaryOp1D.robin (α β : ℝ) (g : ℝ → ℝ) : BoundaryOp1D := ⟨α, β, g⟩

def BoundaryOp1D.IsOutwardNonneg (B : BoundaryOp1D) : Prop :=
  0 ≤ B.alpha ∧ 0 ≤ B.beta ∧ 0 < B.alpha + B.beta

def BoundaryOp1D.IsStrictRobinOrDirichlet (B : BoundaryOp1D) : Prop :=
  0 < B.alpha ∧ 0 ≤ B.beta

def BoundaryOp1D.evalLeft (B : BoundaryOp1D) (uVal uxRight t : ℝ) : ℝ :=
  B.alpha * uVal - B.beta * uxRight - B.g t

def BoundaryOp1D.evalRight (B : BoundaryOp1D) (uVal uxLeft t : ℝ) : ℝ :=
  B.alpha * uVal + B.beta * uxLeft - B.g t

structure Parabolic1DProblem where
  dom : Domain1D
  timeMode : TimeMode
  eps : ℝ
  heps : 0 < eps
  nu : ℝ
  hnu : 0 < nu
  drift : ℝ → ℝ
  reaction : ℝ → ℝ → ℝ → ℝ
  source : ℝ → ℝ → ℝ
  bcLeft : BoundaryOp1D
  bcRight : BoundaryOp1D

def Parabolic1DProblem.stdResidual (P : Parabolic1DProblem) (x t uVal utVal uxVal uxxVal : ℝ) : ℝ :=
  utVal - P.nu * uxxVal + P.drift x * uxVal + P.reaction x t uVal - P.source x t

/-- Diffusive flux oriented in the positive coordinate direction. -/
def Parabolic1DProblem.stdFlux (P : Parabolic1DProblem) (ux : ℝ) : ℝ := -P.nu * ux

structure ResidualEq (P : Parabolic1DProblem) (I : Set ℝ)
    (extResidual : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  eqOn : ∀ x ∈ P.dom.interior, ∀ t ∈ I, ∀ z zt zx zxx,
    extResidual x t z zt zx zxx = P.stdResidual x t z zt zx zxx

structure BoundaryEq (P : Parabolic1DProblem) (I : Set ℝ)
    (extLeft extRight : ℝ → ℝ → ℝ → ℝ) : Prop where
  left : ∀ t ∈ I, ∀ z zx, extLeft z zx t = P.bcLeft.evalLeft z zx t
  right : ∀ t ∈ I, ∀ z zx, extRight z zx t = P.bcRight.evalRight z zx t

structure FluxEq (P : Parabolic1DProblem) (I : Set ℝ) (extFlux : ℝ → ℝ → ℝ → ℝ) : Prop where
  eqOn : ∀ x ∈ P.dom.closed, ∀ t ∈ I, ∀ zx, extFlux x t zx = P.stdFlux zx

theorem solution_satisfies_external_residual {P I ext} (bridge : ResidualEq P I ext)
    {x t z zt zx zxx : ℝ} (hx : x ∈ P.dom.interior) (ht : t ∈ I)
    (hre : P.stdResidual x t z zt zx zxx = 0) : ext x t z zt zx zxx = 0 :=
  (bridge.eqOn x hx t ht z zt zx zxx).trans hre

theorem solution_satisfies_external_bc {P I extLeft extRight}
    (bridge : BoundaryEq P I extLeft extRight) {t l lx r rx : ℝ} (ht : t ∈ I)
    (hl : P.bcLeft.evalLeft l lx t = 0) (hr : P.bcRight.evalRight r rx t = 0) :
    extLeft l lx t = 0 ∧ extRight r rx t = 0 :=
  ⟨(bridge.left t ht l lx).trans hl, (bridge.right t ht r rx).trans hr⟩

theorem flux_transfer {P I extFlux} (bridge : FluxEq P I extFlux)
    {x t zx q : ℝ} (hx : x ∈ P.dom.closed) (ht : t ∈ I) (hq : P.stdFlux zx = q) :
    extFlux x t zx = q :=
  (bridge.eqOn x hx t ht zx).trans hq

def Domain1D.unit : Domain1D := ⟨0, 1, zero_lt_one⟩

def Domain1D.fromUnit (D : Domain1D) (y : ℝ) : ℝ := D.a + D.length * y

theorem Domain1D.fromUnit_zero (D : Domain1D) : D.fromUnit 0 = D.a := by simp [fromUnit]

theorem Domain1D.fromUnit_one (D : Domain1D) : D.fromUnit 1 = D.b := by simp [fromUnit, length]

theorem Domain1D.fromUnit_strictMono (D : Domain1D) : StrictMono D.fromUnit := by
  intro x y h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h D.length_pos) _

theorem Domain1D.fromUnit_mapsTo (D : Domain1D) : MapsTo D.fromUnit unit.closed D.closed := by
  intro y hy
  have hy' : 0 ≤ y ∧ y ≤ 1 := hy
  change D.a ≤ D.fromUnit y ∧ D.fromUnit y ≤ D.b
  simpa only [D.fromUnit_zero, D.fromUnit_one] using
    And.intro (D.fromUnit_strictMono.monotone hy'.1) (D.fromUnit_strictMono.monotone hy'.2)

theorem Domain1D.fromUnit_mapsTo_interior (D : Domain1D) :
    MapsTo D.fromUnit unit.interior D.interior := by
  intro y hy
  have hy' : 0 < y ∧ y < 1 := hy
  change D.a < D.fromUnit y ∧ D.fromUnit y < D.b
  simpa only [D.fromUnit_zero, D.fromUnit_one] using
    And.intro (D.fromUnit_strictMono hy'.1) (D.fromUnit_strictMono hy'.2)

theorem Domain1D.fromUnit_image (D : Domain1D) : D.fromUnit '' unit.closed = D.closed := by
  refine Subset.antisymm (D.fromUnit_mapsTo.image_subset) ?_
  intro x hx
  have hx' : D.a ≤ x ∧ x ≤ D.b := hx
  refine ⟨(x - D.a) / D.length, ⟨div_nonneg (sub_nonneg.mpr hx'.1) D.length_pos.le, ?_⟩, ?_⟩
  · change (x - D.a) / D.length ≤ 1
    exact (div_le_iff₀ D.length_pos).mpr (by simpa [length] using sub_le_sub_right hx'.2 D.a)
  · unfold fromUnit
    field_simp [D.length_pos.ne']
    ring

def pullbackFn (D : Domain1D) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun y t => u (D.fromUnit y) t

def BoundaryOp1D.toUnitDomain (B : BoundaryOp1D) (D : Domain1D) : BoundaryOp1D :=
  { B with beta := B.beta / D.length }

def Parabolic1DProblem.toUnitDomain (P : Parabolic1DProblem) : Parabolic1DProblem where
  dom := Domain1D.unit
  timeMode := P.timeMode
  eps := P.eps
  heps := P.heps
  nu := P.nu / P.dom.length ^ 2
  hnu := div_pos P.hnu (pow_pos P.dom.length_pos _)
  drift y := P.drift (P.dom.fromUnit y) / P.dom.length
  reaction := P.reaction ∘ P.dom.fromUnit
  source := P.source ∘ P.dom.fromUnit
  bcLeft := P.bcLeft.toUnitDomain P.dom
  bcRight := P.bcRight.toUnitDomain P.dom

private theorem div_mul_cancel_scale (p c q : ℝ) (hc : c ≠ 0) : p / c * (c * q) = p * q := by
  field_simp

/-- The pullback carries unscaled time jets and multiplies the spatial jets by `length^j`. -/
theorem pullback_residual_eq (P : Parabolic1DProblem) (y t z zt zx zxx : ℝ) :
    P.toUnitDomain.stdResidual y t z zt (P.dom.length * zx) (P.dom.length ^ 2 * zxx) =
      P.stdResidual (P.dom.fromUnit y) t z zt zx zxx := by
  dsimp [Parabolic1DProblem.toUnitDomain, Parabolic1DProblem.stdResidual]
  rw [div_mul_cancel_scale _ _ _ (pow_ne_zero _ P.dom.length_pos.ne'),
    div_mul_cancel_scale _ _ _ P.dom.length_pos.ne']

theorem pullback_bc_eq (P : Parabolic1DProblem) (t l lx r rx : ℝ) :
    P.toUnitDomain.bcLeft.evalLeft l (P.dom.length * lx) t = P.bcLeft.evalLeft l lx t ∧
    P.toUnitDomain.bcRight.evalRight r (P.dom.length * rx) t = P.bcRight.evalRight r rx t := by
  dsimp [Parabolic1DProblem.toUnitDomain, BoundaryOp1D.toUnitDomain,
    BoundaryOp1D.evalLeft, BoundaryOp1D.evalRight]
  rw [div_mul_cancel_scale _ _ _ P.dom.length_pos.ne', div_mul_cancel_scale _ _ _ P.dom.length_pos.ne']
  exact ⟨rfl, rfl⟩

def supError (D : Domain1D) (u v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun x => |u x t - v x t|) '' D.closed)

theorem pullback_sup_error_eq (D : Domain1D) (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    supError Domain1D.unit (pullbackFn D u) (pullbackFn D v) t = supError D u v t := by
  unfold supError pullbackFn
  change sSup (((fun x => |u x t - v x t|) ∘ D.fromUnit) '' Domain1D.unit.closed) = _
  rw [image_comp, D.fromUnit_image]

theorem pullback_time_deriv {D : Domain1D} {u : ℝ → ℝ → ℝ} {y t ut : ℝ}
    (ht : HasDerivAt (u (D.fromUnit y)) ut t) : HasDerivAt (pullbackFn D u y) ut t := ht

theorem pullback_init_eq {D : Domain1D} {u : ℝ → ℝ → ℝ} {u0 : ℝ → ℝ} {t0 : ℝ}
    (hini : EqOn (fun x => u x t0) u0 D.closed) :
    EqOn (fun y => pullbackFn D u y t0) (u0 ∘ D.fromUnit) Domain1D.unit.closed :=
  fun _ hy => hini (D.fromUnit_mapsTo hy)

/-- The endpoint constraints are on the first derivative only. Slice continuity follows. -/
structure SpaceJet2On (D : Domain1D) (f : ℝ → ℝ) where
  fx : ℝ → ℝ
  fxx : ℝ → ℝ
  interior_deriv : ∀ x ∈ D.interior, HasDerivAt f (fx x) x ∧ HasDerivAt fx (fxx x) x
  left_deriv : HasDerivWithinAt f (fx D.a) D.closed D.a
  right_deriv : HasDerivWithinAt f (fx D.b) D.closed D.b

private theorem closed_cases {D : Domain1D} {x : ℝ} (hx : x ∈ D.closed) :
    x = D.a ∨ x = D.b ∨ x ∈ D.interior := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact Or.inl h.symm
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨h, h'⟩)

theorem SpaceJet2On.hasDerivWithinAt {D f} (J : SpaceJet2On D f) {x : ℝ} (hx : x ∈ D.closed) :
    HasDerivWithinAt f (J.fx x) D.closed x := by
  rcases closed_cases hx with rfl | rfl | hi
  · exact J.left_deriv
  · exact J.right_deriv
  exact (J.interior_deriv x hi).1.hasDerivWithinAt

theorem SpaceJet2On.continuousOn {D f} (J : SpaceJet2On D f) : ContinuousOn f D.closed :=
  fun _ hx => (J.hasDerivWithinAt hx).continuousWithinAt

/-- Closed-strip regularity. Continuity of `f` and `fx` follows from the within derivatives. -/
structure StrongSpaceC2On (D : Domain1D) (f : ℝ → ℝ) where
  fx : ℝ → ℝ
  fxx : ℝ → ℝ
  deriv : ∀ x ∈ D.closed, HasDerivWithinAt f (fx x) D.closed x
  deriv2 : ∀ x ∈ D.closed, HasDerivWithinAt fx (fxx x) D.closed x
  continuous_fxx : ContinuousOn fxx D.closed

theorem StrongSpaceC2On.continuousOn {D f} (J : StrongSpaceC2On D f) : ContinuousOn f D.closed :=
  fun x hx => (J.deriv x hx).continuousWithinAt

theorem StrongSpaceC2On.continuousOn_fx {D f} (J : StrongSpaceC2On D f) : ContinuousOn J.fx D.closed :=
  fun x hx => (J.deriv2 x hx).continuousWithinAt

private theorem interior_nhds {D : Domain1D} {x : ℝ} (hx : x ∈ D.interior) : D.closed ∈ 𝓝 x :=
  Icc_mem_nhds hx.1 hx.2

def StrongSpaceC2On.toSpaceJet2On {D f} (J : StrongSpaceC2On D f) : SpaceJet2On D f where
  fx := J.fx
  fxx := J.fxx
  interior_deriv x hx :=
    ⟨(J.deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (interior_nhds hx),
      (J.deriv2 x (Ioo_subset_Icc_self hx)).hasDerivAt (interior_nhds hx)⟩
  left_deriv := J.deriv D.a ⟨le_rfl, D.hab.le⟩
  right_deriv := J.deriv D.b ⟨D.hab.le, le_rfl⟩

theorem SpaceJet2On.deriv_eq_of_eqOn {D f g} (J : SpaceJet2On D f) (K : SpaceJet2On D g)
    (h : EqOn f g D.closed) : EqOn J.fx K.fx D.closed := by
  intro x hx
  have hD := uniqueDiffOn_Icc D.hab x hx
  exact ((J.hasDerivWithinAt hx).derivWithin hD).symm.trans
    (((K.hasDerivWithinAt hx).congr_of_mem (fun _ hy => h hy) hx).derivWithin hD)

theorem SpaceJet2On.deriv2_eq_of_eqOn {D f g} (J : SpaceJet2On D f) (K : SpaceJet2On D g)
    (h : EqOn f g D.closed) : EqOn J.fxx K.fxx D.interior := by
  intro x hx
  have hD := uniqueDiffOn_Icc D.hab x (Ioo_subset_Icc_self hx)
  exact (((J.interior_deriv x hx).2.hasDerivWithinAt).derivWithin hD).symm.trans
    (((K.interior_deriv x hx).2.hasDerivWithinAt.congr_of_mem
      (fun _ hy => J.deriv_eq_of_eqOn K h hy) (Ioo_subset_Icc_self hx)).derivWithin hD)

theorem StrongSpaceC2On.deriv_eq_of_eqOn {D f g} (J : StrongSpaceC2On D f) (K : StrongSpaceC2On D g)
    (h : EqOn f g D.closed) : EqOn J.fx K.fx D.closed :=
  J.toSpaceJet2On.deriv_eq_of_eqOn K.toSpaceJet2On h

theorem StrongSpaceC2On.deriv2_eq_of_eqOn {D f g} (J : StrongSpaceC2On D f) (K : StrongSpaceC2On D g)
    (h : EqOn f g D.closed) : EqOn J.fxx K.fxx D.closed := by
  intro x hx
  have hD := uniqueDiffOn_Icc D.hab x hx
  exact ((J.deriv2 x hx).derivWithin hD).symm.trans
    (((K.deriv2 x hx).congr_of_mem (fun _ hy => J.deriv_eq_of_eqOn K h hy) hx).derivWithin hD)

/-- Only the missing endpoint second derivatives and continuity of the second jet are added. -/
def SpaceJet2On.toStrong {D f} (J : SpaceJet2On D f)
    (ha : HasDerivWithinAt J.fx (J.fxx D.a) D.closed D.a)
    (hb : HasDerivWithinAt J.fx (J.fxx D.b) D.closed D.b)
    (hc : ContinuousOn J.fxx D.closed) : StrongSpaceC2On D f where
  fx := J.fx
  fxx := J.fxx
  deriv _ hx := J.hasDerivWithinAt hx
  deriv2 x hx := by
    rcases closed_cases hx with rfl | rfl | hi
    · exact ha
    · exact hb
    exact (J.interior_deriv x hi).2.hasDerivWithinAt
  continuous_fxx := hc

theorem SpaceJet2On.roundTrip_strong {D f} (J : SpaceJet2On D f)
    (ha : HasDerivWithinAt J.fx (J.fxx D.a) D.closed D.a)
    (hb : HasDerivWithinAt J.fx (J.fxx D.b) D.closed D.b)
    (hc : ContinuousOn J.fxx D.closed) :
    ∃ K : StrongSpaceC2On D f, K.toSpaceJet2On = J := by
  refine ⟨J.toStrong ha hb hc, ?_⟩
  cases J
  rfl

private theorem example_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) x := by
  convert Real.hasDerivAt_rpow_const (x := x) (p := 3 / 2) (Or.inr (by norm_num)) using 1
  norm_num

theorem exists_spaceJet2On_not_strongSpaceC2On :
    ∃ f, Nonempty (SpaceJet2On Domain1D.unit f) ∧ ¬ Nonempty (StrongSpaceC2On Domain1D.unit f) := by
  let f : ℝ → ℝ := fun x => x ^ (3 / 2 : ℝ)
  let J : SpaceJet2On Domain1D.unit f :=
    { fx := fun x => (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)
      fxx := fun x => (3 / 2 : ℝ) * ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1))
      interior_deriv := fun x hx => ⟨example_deriv x,
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx.1))).const_mul _⟩
      left_deriv := (example_deriv 0).hasDerivWithinAt
      right_deriv := (example_deriv 1).hasDerivWithinAt }
  refine ⟨f, ⟨J⟩, ?_⟩
  rintro ⟨K⟩
  have hK : EqOn K.fx J.fx Domain1D.unit.closed :=
    K.toSpaceJet2On.deriv_eq_of_eqOn J (fun _ _ => rfl)
  have h0 : (0 : ℝ) ∈ Domain1D.unit.closed := ⟨le_rfl, zero_le_one⟩
  have hz : K.fx 0 = 0 := by
    rw [hK h0]
    change (3 / 2 : ℝ) * (0 : ℝ) ^ (1 / 2 : ℝ) = 0
    rw [Real.zero_rpow (by norm_num), mul_zero]
  have hprod := (K.deriv2 0 h0).mul (K.deriv2 0 h0)
  have hlinear : HasDerivWithinAt (fun x : ℝ => (9 / 4 : ℝ) * x) (9 / 4 : ℝ)
      Domain1D.unit.closed 0 := by
    simpa only [id, mul_one] using (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.const_mul (9 / 4 : ℝ)
  have hs : EqOn (fun x => (9 / 4 : ℝ) * x) (fun x => K.fx x * K.fx x) Domain1D.unit.closed := by
    intro x hx
    change (9 / 4 : ℝ) * x = K.fx x * K.fx x
    rw [hK hx]
    change (9 / 4 : ℝ) * x = ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))
    have hp : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add' hx.1 (by norm_num : (1 / 2 + 1 / 2 : ℝ) ≠ 0)]
      norm_num
    calc (9 / 4 : ℝ) * x = (9 / 4 : ℝ) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by rw [hp]
      _ = _ := by ring
  have hD := uniqueDiffOn_Icc_zero_one 0 h0
  have he := ((hprod.congr_of_mem (fun _ hx => hs hx) h0).derivWithin hD).symm.trans
    (hlinear.derivWithin hD)
  norm_num [hz] at he

private theorem fromUnit_hasDerivAt (D : Domain1D) (y : ℝ) :
    HasDerivAt D.fromUnit D.length y := by
  have hh := ((hasDerivAt_id y).const_mul D.length).const_add D.a
  rw [mul_one] at hh
  exact hh

/-- Actual chain rules for the pulled-back first and second spatial jet, including one-sided traces. -/
def SpaceJet2On.unitPullback {D f} (J : SpaceJet2On D f) :
    SpaceJet2On Domain1D.unit (f ∘ D.fromUnit) where
  fx y := D.length * J.fx (D.fromUnit y)
  fxx y := D.length ^ 2 * J.fxx (D.fromUnit y)
  interior_deriv y hy := by
    have hs := J.interior_deriv _ (D.fromUnit_mapsTo_interior hy)
    refine ⟨?_, ?_⟩
    · simpa only [mul_comm] using hs.1.comp y (fromUnit_hasDerivAt D y)
    · have hscale : D.length * (J.fxx (D.fromUnit y) * D.length) =
          D.length ^ 2 * J.fxx (D.fromUnit y) := by ring
      simpa only [hscale, comp_apply] using (hs.2.comp y (fromUnit_hasDerivAt D y)).const_mul D.length
  left_deriv := by
    have hl := (J.hasDerivWithinAt (D.fromUnit_mapsTo (x := 0) ⟨le_rfl, zero_le_one⟩)).comp 0
      (fromUnit_hasDerivAt D 0).hasDerivWithinAt D.fromUnit_mapsTo
    rw [mul_comm] at hl
    exact hl
  right_deriv := by
    have hr := (J.hasDerivWithinAt (D.fromUnit_mapsTo (x := 1) ⟨zero_le_one, le_rfl⟩)).comp 1
      (fromUnit_hasDerivAt D 1).hasDerivWithinAt D.fromUnit_mapsTo
    rw [mul_comm] at hr
    exact hr

structure TimeJet1On (I : Set ℝ) (u : ℝ → ℝ) where
  ut : ℝ → ℝ
  deriv : ∀ t ∈ I, HasDerivWithinAt u (ut t) I t

theorem TimeJet1On.hasDerivAt_of_isOpen {I u} (J : TimeJet1On I u) (hI : IsOpen I) {t : ℝ}
    (ht : t ∈ I) : HasDerivAt u (J.ut t) t :=
  (J.deriv t ht).hasDerivAt (hI.mem_nhds ht)

structure WeakParabolicPeriodicOn (D : Domain1D) (T : ℝ) (u : ℝ → ℝ → ℝ) where
  periodic : ∀ x ∈ D.closed, Periodic (u x) T
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (D.closed ×ˢ univ)
  space : ∀ t : ℝ, SpaceJet2On D (fun x => u x t)
  ut : ℝ → ℝ → ℝ
  time : ∀ x ∈ D.interior, ∀ t, HasDerivAt (u x) (ut x t) t

def WeakParabolicPeriodicOn.ux {D T u} (J : WeakParabolicPeriodicOn D T u) (x t : ℝ) : ℝ :=
  (J.space t).fx x

def WeakParabolicPeriodicOn.uxx {D T u} (J : WeakParabolicPeriodicOn D T u) (x t : ℝ) : ℝ :=
  (J.space t).fxx x

structure ParabolicC21PeriodicOn (D : Domain1D) (T : ℝ) (u : ℝ → ℝ → ℝ) where
  periodic : ∀ x ∈ D.closed, Periodic (u x) T
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (D.closed ×ˢ univ)
  ux : ℝ → ℝ → ℝ
  uxx : ℝ → ℝ → ℝ
  ut : ℝ → ℝ → ℝ
  continuous_ux : ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) (D.closed ×ˢ univ)
  continuous_uxx : ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) (D.closed ×ˢ univ)
  continuous_ut : ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (D.closed ×ˢ univ)
  space1 : ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => u y t) (ux x t) D.closed x
  space2 : ∀ x ∈ D.closed, ∀ t, HasDerivWithinAt (fun y => ux y t) (uxx x t) D.closed x
  time : ∀ x ∈ D.closed, ∀ t, HasDerivAt (u x) (ut x t) t

def ParabolicC21PeriodicOn.space {D T u} (J : ParabolicC21PeriodicOn D T u) (t : ℝ) :
    StrongSpaceC2On D (fun x => u x t) where
  fx x := J.ux x t
  fxx x := J.uxx x t
  deriv x hx := J.space1 x hx t
  deriv2 x hx := J.space2 x hx t
  continuous_fxx := J.continuous_uxx.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx, mem_univ t⟩)

def ParabolicC21PeriodicOn.toWeak {D T u} (J : ParabolicC21PeriodicOn D T u) :
    WeakParabolicPeriodicOn D T u where
  periodic := J.periodic
  continuous := J.continuous
  space t := (J.space t).toSpaceJet2On
  ut := J.ut
  time x hx := J.time x (Ioo_subset_Icc_self hx)

theorem ParabolicC21PeriodicOn.periodic_ux {D T u} (J : ParabolicC21PeriodicOn D T u)
    {x : ℝ} (hx : x ∈ D.closed) : Periodic (J.ux x) T := by
  intro t
  exact (J.space (t + T)).deriv_eq_of_eqOn (J.space t) (fun y hy => J.periodic y hy t) hx

theorem ParabolicC21PeriodicOn.periodic_uxx {D T u} (J : ParabolicC21PeriodicOn D T u)
    {x : ℝ} (hx : x ∈ D.closed) : Periodic (J.uxx x) T := by
  intro t
  exact (J.space (t + T)).deriv2_eq_of_eqOn (J.space t) (fun y hy => J.periodic y hy t) hx

theorem ParabolicC21PeriodicOn.periodic_ut {D T u} (J : ParabolicC21PeriodicOn D T u)
    {x : ℝ} (hx : x ∈ D.closed) : Periodic (J.ut x) T := by
  intro t
  have h := (J.time x hx (t + T)).comp t ((hasDerivAt_id t).add_const T)
  have he : u x ∘ (fun p => id p + T) = u x := funext (J.periodic x hx)
  rw [he, mul_one] at h
  exact h.unique (J.time x hx t)

structure WeakParabolicWindowOn (D : Domain1D) (t0 t1 : ℝ) (u : ℝ → ℝ → ℝ) where
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (D.closed ×ˢ Icc t0 t1)
  space : ∀ t ∈ Ioc t0 t1, SpaceJet2On D (fun x => u x t)
  ut : ℝ → ℝ → ℝ
  time : ∀ x ∈ D.interior, ∀ t ∈ Ioc t0 t1, HasDerivWithinAt (u x) (ut x t) (Icc t0 t1) t

def WeakParabolicPeriodicOn.restrictWindow {D T u} (J : WeakParabolicPeriodicOn D T u) (t0 t1 : ℝ) :
    WeakParabolicWindowOn D t0 t1 u where
  continuous := J.continuous.mono (prod_mono_right (subset_univ _))
  space t _ := J.space t
  ut := J.ut
  time x hx t _ := (J.time x hx t).hasDerivWithinAt

/-- Residual and boundary inequalities share exactly the jets carried by the witness. -/
def WeakParabolicPeriodicOn.ResidualLE {P : Parabolic1DProblem} {T u}
    (J : WeakParabolicPeriodicOn P.dom T u) (c : ℝ) : Prop :=
  ∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (u x t) (J.ut x t) (J.ux x t) (J.uxx x t) ≤ c

def IsWeakPeriodicSolution (P : Parabolic1DProblem) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ J : WeakParabolicPeriodicOn P.dom T u,
    (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (u x t) (J.ut x t) (J.ux x t) (J.uxx x t) = 0) ∧
    (∀ t, P.bcLeft.evalLeft (u P.dom.a t) (J.ux P.dom.a t) t = 0) ∧
    (∀ t, P.bcRight.evalRight (u P.dom.b t) (J.ux P.dom.b t) t = 0)

def IsClassicalPeriodicSolution (P : Parabolic1DProblem) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ J : ParabolicC21PeriodicOn P.dom T u,
    (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (u x t) (J.ut x t) (J.ux x t) (J.uxx x t) = 0) ∧
    (∀ t, P.bcLeft.evalLeft (u P.dom.a t) (J.ux P.dom.a t) t = 0) ∧
    (∀ t, P.bcRight.evalRight (u P.dom.b t) (J.ux P.dom.b t) t = 0)

theorem IsClassicalPeriodicSolution.toWeak {P T u} (h : IsClassicalPeriodicSolution P T u) :
    IsWeakPeriodicSolution P T u := by
  obtain ⟨J, hrest⟩ := h
  exact ⟨J.toWeak, hrest⟩

def IsWeakWindowSolution (P : Parabolic1DProblem) (t0 t1 : ℝ) (u : ℝ → ℝ → ℝ)
    (u0 : ℝ → ℝ) : Prop :=
  ∃ J : WeakParabolicWindowOn P.dom t0 t1 u,
    EqOn (fun x => u x t0) u0 P.dom.closed ∧
    (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1),
      P.stdResidual x t (u x t) (J.ut x t) ((J.space t ht).fx x) ((J.space t ht).fxx x) = 0) ∧
    (∀ t (ht : t ∈ Ioc t0 t1), P.bcLeft.evalLeft (u P.dom.a t) ((J.space t ht).fx P.dom.a) t = 0) ∧
    (∀ t (ht : t ∈ Ioc t0 t1), P.bcRight.evalRight (u P.dom.b t) ((J.space t ht).fx P.dom.b) t = 0)

inductive Goal
  | existence
  | enclosureError
  | uniqueness
  | contractionStability
  | spectralIdentification

inductive MissingReason
  | witnessNotProvided (desc : String)
  | robinPeriodicExistenceEngine
  | nonlinearNoncoerciveExistenceEngine
  | spectralEngineNotAvailable
  | timeModeUnsupported

inductive DispatchOutcome (Target : Prop) : Type
  | certified (proof : Target)
  | missing (reason : MissingReason)
  | inapplicable (premise : Prop) (disproof : ¬ premise)
  | noSolution (impossible : ¬ Target)

def DispatchOutcome.isCertified {Target} : DispatchOutcome Target → Bool
  | .certified _ => true
  | _ => false

def DispatchOutcome.isMissing {Target} : DispatchOutcome Target → Bool
  | .missing _ => true
  | _ => false

def DispatchOutcome.isInapplicable {Target} : DispatchOutcome Target → Bool
  | .inapplicable _ _ => true
  | _ => false

def DispatchOutcome.isNoSolution {Target} : DispatchOutcome Target → Bool
  | .noSolution _ => true
  | _ => false

theorem DispatchOutcome.certified_proof {Target} (o : DispatchOutcome Target) (h : o.isCertified) :
    Target := by cases o <;> simp_all [isCertified]

theorem DispatchOutcome.noSolution_disproof {Target} (o : DispatchOutcome Target)
    (h : o.isNoSolution) : ¬Target := by cases o <;> simp_all [isNoSolution]

theorem DispatchOutcome.pairwise_exclusive {Target} (o : DispatchOutcome Target) :
    (o.isCertified → ¬o.isMissing) ∧ (o.isCertified → ¬o.isInapplicable) ∧
    (o.isCertified → ¬o.isNoSolution) ∧ (o.isMissing → ¬o.isInapplicable) ∧
    (o.isMissing → ¬o.isNoSolution) ∧ (o.isInapplicable → ¬o.isNoSolution) := by
  cases o <;> simp [isCertified, isMissing, isInapplicable, isNoSolution]

def applyBranch {Target Checklist : Prop} (engine : Checklist → Target) (witness : Checklist) :
    DispatchOutcome Target := .certified (engine witness)

/-- The reverse implication transports a negative certificate; no failure is fabricated. -/
def DispatchOutcome.mapCertified {Target Next : Prop} (transport : Target ↔ Next) :
    DispatchOutcome Target → DispatchOutcome Next
  | .certified proof => .certified (transport.mp proof)
  | .missing reason => .missing reason
  | .inapplicable premise disproof => .inapplicable premise disproof
  | .noSolution impossible => .noSolution (impossible ∘ transport.mpr)


end
end M7a1D
