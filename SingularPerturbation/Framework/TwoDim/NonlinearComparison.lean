/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.TwoDim.Core
import SingularPerturbation.Framework.TwoDim.Comparison

/-!
# Nonlinear comparison principles on periodic strips

This module provides semilinear and quasilinear comparison, uniqueness, and
barrier estimates for the nonlinear reaction--advection--diffusion operator
`-ν₁ u_xx - ν₂ u_yy + A₁(x,y,u) u_x + A₂(x,y,u) u_y + B(x,y,u) - F(x,y)`
on a periodic strip `Strip2D`.  Every comparison uses only the maximum
principle at interior extremal points; no gradient bound is imposed on the
unknown solution in the quasilinear barrier theorem.
-/

set_option autoImplicit false

namespace M6a2D.Nonlinear2D

open M6a2D M7a1D Set Function Filter
open scoped Topology

noncomputable section

/-- Semilinear residual with drift coefficients independent of `u`. -/
def semilinearResidual {S : Strip2D} (ν₁ ν₂ : ℝ)
    (a₁ a₂ : ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (J : StripEllipticJet2D S u) (x y : ℝ) : ℝ :=
  -ν₁ * J.uxx x y - ν₂ * J.uyy x y + a₁ x y * J.ux x y + a₂ x y * J.uy x y +
    B x y (u x y) - F x y

/-- The semilinear operator as a public linear-coefficient elliptic problem:
its reaction slot is the full nonlinear reaction `B(x,y,·)`. -/
def semilinearProblem (S : Strip2D) (ν₁ ν₂ : ℝ) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (a₁ a₂ : ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    Elliptic2DProblem S.interior where
  a11 _ _ := ν₁
  a22 _ _ := ν₂
  b1 := a₁
  b2 := a₂
  reaction := B
  source := F
  ha11_pos _ _ _ := hν₁
  ha22_pos _ _ _ := hν₂

theorem semilinearResidual_eq_residualOn {S : Strip2D} {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) {a₁ a₂ : ℝ → ℝ → ℝ}
    {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (J : StripEllipticJet2D S u) (x y : ℝ) :
    semilinearResidual ν₁ ν₂ a₁ a₂ B F u J x y =
      (semilinearProblem S ν₁ ν₂ hν₁ hν₂ a₁ a₂ B F).residualOn
        J.toInteriorJet2D x y := rfl

/-- Vertical translation of a classical strip jet. -/
def translateJet {S : Strip2D} {v : ℝ → ℝ → ℝ} (J : StripEllipticJet2D S v) (r : ℝ) :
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

/-- A classical solution of the nonlinear strip problem with Dirichlet traces. -/
structure NonlinearStripSolution (S : Strip2D) (ν₁ ν₂ : ℝ)
    (A₁ A₂ : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (G H : ℝ → ℝ) (u : ℝ → ℝ → ℝ) where
  jet : StripEllipticJet2D S u
  residual : ∀ x ∈ S.domX.interior, ∀ y,
    -ν₁ * jet.uxx x y - ν₂ * jet.uyy x y + A₁ x y (u x y) * jet.ux x y +
      A₂ x y (u x y) * jet.uy x y + B x y (u x y) - F x y = 0
  left : ∀ y, u S.domX.a y = G y
  right : ∀ y, u S.domX.b y = H y

/-- Semilinear comparison: the drift coefficients are independent of `u`, and the
reaction `B` is strictly increasing in its value slot. -/
theorem semilinear_strip_comparison {S : Strip2D} {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) {a₁ a₂ : ℝ → ℝ → ℝ}
    {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {U : StripEllipticJet2D S u} {V : StripEllipticJet2D S v}
    (hres : ∀ x ∈ S.domX.interior, ∀ y,
      semilinearResidual ν₁ ν₂ a₁ a₂ B F u U x y ≤
        semilinearResidual ν₁ ν₂ a₁ a₂ B F v V x y)
    (hleft : ∀ y, u S.domX.a y ≤ v S.domX.a y)
    (hright : ∀ y, u S.domX.b y ≤ v S.domX.b y)
    (hmono : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, z < w →
      B x y z < B x y w) :
    ∀ x ∈ S.domX.closed, ∀ y, u x y ≤ v x y := by
  let P := semilinearProblem S ν₁ ν₂ hν₁ hν₂ a₁ a₂ B F
  let Bl := BoundaryOp2D.dirichlet (fun y _ => G y)
  let Br := BoundaryOp2D.dirichlet (fun y _ => H y)
  have ho : StripEllipticOrder P Bl Br U V := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y
      exact hres x hx y
    · intro y
      simp only [Bl, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, one_mul, zero_mul, sub_zero]
      linarith [hleft y]
    · intro y
      simp only [Br, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, one_mul, zero_mul, add_zero]
      linarith [hright y]
  intro x hx y
  exact strip_elliptic_comparison P ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩ ho
    (fun x hx y hlt => hmono x hx y (v x y) (u x y) hlt) x hx y

/-- Semilinear closed-strip uniqueness among arbitrary classical solutions. -/
theorem semilinear_strip_uniqueness {S : Strip2D} {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) {a₁ a₂ : ℝ → ℝ → ℝ}
    {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : NonlinearStripSolution S ν₁ ν₂ (fun x y _ => a₁ x y) (fun x y _ => a₂ x y)
      B F G H u)
    (hv : NonlinearStripSolution S ν₁ ν₂ (fun x y _ => a₁ x y) (fun x y _ => a₂ x y)
      B F G H v)
    (hmono : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, z < w →
      B x y z < B x y w) :
    ∀ x ∈ S.domX.closed, ∀ y, u x y = v x y := by
  have hle : ∀ x ∈ S.domX.closed, ∀ y, u x y ≤ v x y := by
    refine semilinear_strip_comparison hν₁ hν₂
      (a₁ := a₁) (a₂ := a₂) (B := B) (F := F) (G := G) (H := H)
      (U := hu.jet) (V := hv.jet) ?_ ?_ ?_ hmono
    · intro x hx y
      simp only [semilinearResidual]
      rw [hu.residual x hx y, hv.residual x hx y]
    · intro y
      rw [hu.left y, hv.left y]
    · intro y
      rw [hu.right y, hv.right y]
  have hge : ∀ x ∈ S.domX.closed, ∀ y, v x y ≤ u x y := by
    refine semilinear_strip_comparison hν₁ hν₂
      (a₁ := a₁) (a₂ := a₂) (B := B) (F := F) (G := G) (H := H)
      (U := hv.jet) (V := hu.jet) ?_ ?_ ?_ hmono
    · intro x hx y
      simp only [semilinearResidual]
      rw [hu.residual x hx y, hv.residual x hx y]
    · intro y
      rw [hv.left y, hu.left y]
    · intro y
      rw [hv.right y, hu.right y]
  intro x hx y
  exact le_antisymm (hle x hx y) (hge x hx y)

/-- Uniform error for an approximate profile `v` when the reaction has the
uniform strong monotonicity lower bound `c₀ > 0`. -/
theorem semilinear_strip_dirichlet_error_bound {S : Strip2D} {ν₁ ν₂ c₀ δ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ)
    {a₁ a₂ : ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : NonlinearStripSolution S ν₁ ν₂ (fun x y _ => a₁ x y) (fun x y _ => a₂ x y)
      B F G H u)
    (V : StripEllipticJet2D S v)
    (hB : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, w ≤ z →
      c₀ * (z - w) ≤ B x y z - B x y w)
    (hres : ∀ x ∈ S.domX.interior, ∀ y,
      |semilinearResidual ν₁ ν₂ a₁ a₂ B F v V x y| ≤ c₀ * δ)
    (h0 : ∀ y, |v S.domX.a y - G y| ≤ δ)
    (h1 : ∀ y, |v S.domX.b y - H y| ≤ δ) :
    ∀ x ∈ S.domX.closed, ∀ y, |u x y - v x y| ≤ δ := by
  have hmono : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, z < w → B x y z < B x y w := by
    intro x hx y z w hzw
    have hlb := hB x hx y w z hzw.le
    have hpos : 0 < c₀ * (w - z) := mul_pos hc₀ (sub_pos.mpr hzw)
    linarith
  have hupper : ∀ x ∈ S.domX.closed, ∀ y, u x y ≤ v x y + δ := by
    let Vp := translateJet V δ
    refine semilinear_strip_comparison hν₁ hν₂
      (a₁ := a₁) (a₂ := a₂) (B := B) (F := F) (G := G) (H := H)
      (U := hu.jet) (V := Vp) ?_ ?_ ?_ hmono
    · intro x hx y
      have hv := (abs_le.mp (hres x hx y)).1
      have hdiff : v x y ≤ v x y + δ := le_add_of_nonneg_right hδ
      have hm := hB x hx y (v x y + δ) (v x y) hdiff
      have hBinc : c₀ * δ ≤ B x y (v x y + δ) - B x y (v x y) := by
        simpa only [add_sub_cancel_left] using hm
      have hres' : semilinearResidual ν₁ ν₂ a₁ a₂ B F (fun z w => v z w + δ) Vp x y =
          semilinearResidual ν₁ ν₂ a₁ a₂ B F v V x y +
            (B x y (v x y + δ) - B x y (v x y)) := by
        unfold semilinearResidual
        dsimp only [Vp, translateJet]
        ring
      have hlu : semilinearResidual ν₁ ν₂ a₁ a₂ B F u hu.jet x y = 0 := hu.residual x hx y
      rw [hlu, hres']
      linarith
    · intro y
      have hv := (abs_le.mp (h0 y)).1
      rw [hu.left y]
      change G y ≤ v S.domX.a y + δ
      linarith
    · intro y
      have hv := (abs_le.mp (h1 y)).1
      rw [hu.right y]
      change H y ≤ v S.domX.b y + δ
      linarith
  have hlower : ∀ x ∈ S.domX.closed, ∀ y, v x y - δ ≤ u x y := by
    let Vm := translateJet V (-δ)
    refine semilinear_strip_comparison hν₁ hν₂
      (a₁ := a₁) (a₂ := a₂) (B := B) (F := F) (G := G) (H := H)
      (U := Vm) (V := hu.jet) ?_ ?_ ?_ hmono
    · intro x hx y
      have hv := (abs_le.mp (hres x hx y)).2
      have hdiff : v x y - δ ≤ v x y := sub_le_self _ hδ
      have hm := hB x hx y (v x y) (v x y - δ) hdiff
      have hBdec : c₀ * δ ≤ B x y (v x y) - B x y (v x y - δ) := by
        simpa only [sub_sub_cancel] using hm
      have hres' : semilinearResidual ν₁ ν₂ a₁ a₂ B F (fun z w => v z w - δ) Vm x y =
          semilinearResidual ν₁ ν₂ a₁ a₂ B F v V x y +
            (B x y (v x y - δ) - B x y (v x y)) := by
        unfold semilinearResidual
        dsimp only [Vm, translateJet]
        ring
      have hlu : semilinearResidual ν₁ ν₂ a₁ a₂ B F u hu.jet x y = 0 := hu.residual x hx y
      rw [hres', hlu]
      linarith
    · intro y
      have hv := (abs_le.mp (h0 y)).2
      rw [hu.left y]
      change v S.domX.a y - δ ≤ G y
      linarith
    · intro y
      have hv := (abs_le.mp (h1 y)).2
      rw [hu.right y]
      change v S.domX.b y - δ ≤ H y
      linarith
  intro x hx y
  have h1' := hupper x hx y
  have h2' := hlower x hx y
  have hval : v x y + -δ = v x y - δ := by ring
  rw [← hval] at h2'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Extrema on a periodic strip and quasilinear barrier comparison -/

private theorem periodic_mod {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Periodic f L) (x : ℝ) : f (toIcoMod hL 0 x) = f x := by
  conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul hL 0 x]
  exact (hf.zsmul (toIcoDiv hL 0 x) _).symm

private theorem exists_pos_max {S : Strip2D} {w : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S.closed)
    (hper : ∀ x ∈ S.domX.closed, Periodic (w x) S.periodY)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ S.domX.closed) (hpos : 0 < w x₀ y₀) :
    ∃ a ∈ S.domX.closed, ∃ b : ℝ, 0 < w a b ∧
      ∀ x ∈ S.domX.closed, ∀ y, w x y ≤ w a b := by
  let K : Set (ℝ × ℝ) := S.domX.closed ×ˢ Icc 0 S.periodY
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ S.closed := prod_mono_right (subset_univ _)
  have hm (r : ℝ) : toIcoMod S.hLy 0 r ∈ Icc 0 S.periodY :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' S.hLy r)
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := hK.exists_isMaxOn
    ⟨(x₀, toIcoMod S.hLy 0 y₀), hx₀, hm y₀⟩ (hw.mono hsub)
  have hwpos : 0 < w a b := by
    have hle : w x₀ (toIcoMod S.hLy 0 y₀) ≤ w a b := hmax (show (x₀, toIcoMod S.hLy 0 y₀) ∈ K from ⟨hx₀, hm y₀⟩)
    have hper' : w x₀ (toIcoMod S.hLy 0 y₀) = w x₀ y₀ :=
      periodic_mod S.hLy (hper x₀ hx₀) y₀
    linarith [hle, hpos, hper']
  refine ⟨a, hab.1, b, hwpos, fun x hx y => ?_⟩
  have hle : w x (toIcoMod S.hLy 0 y) ≤ w a b := hmax (show (x, toIcoMod S.hLy 0 y) ∈ K from ⟨hx, hm y⟩)
  have hper' : w x (toIcoMod S.hLy 0 y) = w x y := periodic_mod S.hLy (hper x hx) y
  linarith

private theorem localMaxSigns {f d : ℝ → ℝ} {dd : ℝ} {x₀ : ℝ} (hm : IsLocalMax f x₀)
    (hx : HasDerivAt f (d x₀) x₀)
    (hnear : ∀ᶠ z in 𝓝 x₀, HasDerivAt f (d z) z)
    (hdd : HasDerivAt d dd x₀) : d x₀ = 0 ∧ dd ≤ 0 := by
  have hz : d x₀ = 0 := hm.hasDerivAt_eq_zero hx
  refine ⟨hz, le_of_not_gt fun hpos => ?_⟩
  have he : deriv f =ᶠ[𝓝 x₀] d := hnear.mono fun _ h => h.deriv
  have hder : deriv (deriv f) x₀ = dd := (hdd.congr_of_eventuallyEq he).deriv
  have hz' : deriv f x₀ = 0 := by rw [hx.deriv, hz]
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f := deriv f) (x₀ := x₀) (by linarith : 0 < deriv (deriv f) x₀) hz' 
  have hpos' : ∀ᶠ z in 𝓝[>] x₀, deriv f z > 0 :=
    deriv_pos_right_of_sign_deriv (nhdsWithin_le_nhds hsign)
  have hev : ∀ᶠ z in 𝓝[>] x₀, HasDerivAt f (d z) z ∧ f z ≤ f x₀ ∧ deriv f z > 0 := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      (hm.filter_mono nhdsWithin_le_nhds), hpos'] with z hz' hmax hdz
    exact ⟨hz', hmax, hdz⟩
  obtain ⟨b, hxb, H⟩ := (nhdsGT_basis x₀).eventually_iff.mp hev
  let y := (x₀ + b) / 2
  have hxy : x₀ < y := by dsimp [y]; linarith
  have hyb : y < b := by dsimp [y]; linarith
  have hc : ContinuousOn f (Icc x₀ y) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hlt
    · exact hx.continuousAt.continuousWithinAt
    · have hbd : z < b := lt_of_le_of_lt hz.2 hyb
      exact (H ⟨hlt, hbd⟩).1.continuousAt.continuousWithinAt
  obtain ⟨z, hz', hsl⟩ := exists_deriv_eq_slope f hxy hc
    (fun z hz' => (H ⟨hz'.1, lt_trans hz'.2 hyb⟩).1.differentiableAt.differentiableWithinAt)
  have hderpos : deriv f z > 0 := (H ⟨hz'.1, lt_trans hz'.2 hyb⟩).2.2
  have hnum : f y - f x₀ ≤ 0 := sub_nonpos.mpr (H ⟨hxy, hyb⟩).2.1
  have hden : 0 < y - x₀ := sub_pos.mpr hxy
  have hsl' : (f y - f x₀) / (y - x₀) > 0 := hsl ▸ hderpos
  exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hnum hden.le) hsl'

private theorem quasilinear_compare_core {S : Strip2D} {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (U : StripEllipticJet2D S u) (V' : StripEllipticJet2D S v)
    (hres : ∀ x ∈ S.domX.interior, ∀ y,
      (-ν₁ * U.uxx x y - ν₂ * U.uyy x y + A₁ x y (u x y) * U.ux x y +
        A₂ x y (u x y) * U.uy x y + B x y (u x y) - F x y) ≤
      (-ν₁ * V'.uxx x y - ν₂ * V'.uyy x y + A₁ x y (v x y) * V'.ux x y +
        A₂ x y (v x y) * V'.uy x y + B x y (v x y) - F x y))
    (hleft : ∀ y, u S.domX.a y ≤ v S.domX.a y)
    (hright : ∀ y, u S.domX.b y ≤ v S.domX.b y)
    (hmargin : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, w < z →
      U.ux x y = V'.ux x y → U.uy x y = V'.uy x y →
      B x y z - B x y w >
        |A₁ x y z - A₁ x y w| * |U.ux x y| + |A₂ x y z - A₂ x y w| * |U.uy x y|) :
    ∀ x ∈ S.domX.closed, ∀ y, u x y ≤ v x y := by
  intro x₀ hx₀ y₀
  by_contra! hbad
  let w : ℝ → ℝ → ℝ := fun x y => u x y - v x y
  have hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S.closed :=
    U.continuousOn.sub V'.continuousOn
  have hper : ∀ x ∈ S.domX.closed, Periodic (w x) S.periodY :=
    fun x hx => (U.periodicY x hx).sub (V'.periodicY x hx)
  have hpos : 0 < w x₀ y₀ := by dsimp [w]; linarith
  obtain ⟨a, ha, b, hwpos, hmax⟩ := exists_pos_max hcont hper hx₀ hpos
  have hbndl : ∀ y, w S.domX.a y ≤ 0 := fun y => by
    dsimp [w]; exact sub_nonpos.mpr (hleft y)
  have hbndr : ∀ y, w S.domX.b y ≤ 0 := fun y => by
    dsimp [w]; exact sub_nonpos.mpr (hright y)
  have hai : a ∈ S.domX.interior := by
    refine ⟨lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_⟩
    · intro heq
      subst a
      linarith [hbndl b, hwpos]
    · intro heq
      subst a
      linarith [hbndr b, hwpos]
  have hmaxx : IsLocalMax (fun z => w z b) a := by
    change ∀ᶠ z in 𝓝 a, w z b ≤ w a b
    filter_upwards [Ioo_mem_nhds hai.1 hai.2] with z hz
    exact hmax z (Ioo_subset_Icc_self hz) b
  have hmaxy : IsLocalMax (w a) b := by
    change ∀ᶠ z in 𝓝 b, w a z ≤ w a b
    filter_upwards with z
    exact hmax a ha z
  have hdx := localMaxSigns (f := fun z => w z b) (d := fun z => U.ux z b - V'.ux z b)
    (dd := U.uxx a b - V'.uxx a b) hmaxx
    ((U.dx a b ⟨hai, mem_univ _⟩).sub (V'.dx a b ⟨hai, mem_univ _⟩))
    (by
      have hi := Ioo_mem_nhds hai.1 hai.2
      filter_upwards [hi] with z hz
      exact (U.dx z b ⟨hz, mem_univ _⟩).sub (V'.dx z b ⟨hz, mem_univ _⟩))
    ((U.dxx a b ⟨hai, mem_univ _⟩).sub (V'.dxx a b ⟨hai, mem_univ _⟩))
  have hdy := localMaxSigns (f := w a) (d := fun z => U.uy a z - V'.uy a z)
    (dd := U.uyy a b - V'.uyy a b) hmaxy
    ((U.dy a b ⟨hai, mem_univ _⟩).sub (V'.dy a b ⟨hai, mem_univ _⟩))
    (Eventually.of_forall fun z =>
      (U.dy a z ⟨hai, mem_univ _⟩).sub (V'.dy a z ⟨hai, mem_univ _⟩))
    ((U.dyy a b ⟨hai, mem_univ _⟩).sub (V'.dyy a b ⟨hai, mem_univ _⟩))
  have hux_eq : U.ux a b = V'.ux a b := sub_eq_zero.mp hdx.1
  have huy_eq : U.uy a b = V'.uy a b := sub_eq_zero.mp hdy.1
  have huxx_le : U.uxx a b ≤ V'.uxx a b := sub_nonpos.mp hdx.2
  have huyy_le : U.uyy a b ≤ V'.uyy a b := sub_nonpos.mp hdy.2
  have hz_gt : v a b < u a b := by dsimp [w] at hwpos; linarith
  have hm := hmargin a hai b (u a b) (v a b) hz_gt hux_eq huy_eq
  have hlin : -( |A₁ a b (u a b) - A₁ a b (v a b)| * |U.ux a b| +
      |A₂ a b (u a b) - A₂ a b (v a b)| * |U.uy a b|) ≤
      (A₁ a b (u a b) - A₁ a b (v a b)) * U.ux a b +
        (A₂ a b (u a b) - A₂ a b (v a b)) * U.uy a b := by
    have h1 : -(|A₁ a b (u a b) - A₁ a b (v a b)| * |U.ux a b|) ≤
        (A₁ a b (u a b) - A₁ a b (v a b)) * U.ux a b := by
      have := neg_abs_le ((A₁ a b (u a b) - A₁ a b (v a b)) * U.ux a b)
      rwa [abs_mul] at this
    have h2 : -(|A₂ a b (u a b) - A₂ a b (v a b)| * |U.uy a b|) ≤
        (A₂ a b (u a b) - A₂ a b (v a b)) * U.uy a b := by
      have := neg_abs_le ((A₂ a b (u a b) - A₂ a b (v a b)) * U.uy a b)
      rwa [abs_mul] at this
    linarith
  have hdiff_res : -ν₁ * (U.uxx a b - V'.uxx a b) ≥ 0 := by
    nlinarith [hν₁, huxx_le]
  have hdiff_res2 : -ν₂ * (U.uyy a b - V'.uyy a b) ≥ 0 := by
    nlinarith [hν₂, huyy_le]
  have hdrift : A₁ a b (u a b) * U.ux a b - A₁ a b (v a b) * V'.ux a b =
      (A₁ a b (u a b) - A₁ a b (v a b)) * U.ux a b := by
    rw [hux_eq]; ring
  have hdrift2 : A₂ a b (u a b) * U.uy a b - A₂ a b (v a b) * V'.uy a b =
      (A₂ a b (u a b) - A₂ a b (v a b)) * U.uy a b := by
    rw [huy_eq]; ring
  have hstrict : 0 <
      (-ν₁ * U.uxx a b - ν₂ * U.uyy a b + A₁ a b (u a b) * U.ux a b +
        A₂ a b (u a b) * U.uy a b + B a b (u a b) - F a b) -
      (-ν₁ * V'.uxx a b - ν₂ * V'.uyy a b + A₁ a b (v a b) * V'.ux a b +
        A₂ a b (v a b) * V'.uy a b + B a b (v a b) - F a b) := by
    linarith [hlin, hdiff_res, hdiff_res2, hm, hdrift, hdrift2]
  have hle := hres a hai b
  linarith

/-- Quasilinear upper-barrier comparison.  The margin condition uses only the
known barrier jet `Bbar`; no gradient bound is imposed on the unknown solution. -/
theorem quasilinear_strip_barrier_comparison {S : Strip2D} {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u b : ℝ → ℝ → ℝ}
    (hu : NonlinearStripSolution S ν₁ ν₂ A₁ A₂ B F G H u)
    (Bbar : StripEllipticJet2D S b)
    (hres : ∀ x ∈ S.domX.interior, ∀ y,
      0 ≤ -ν₁ * Bbar.uxx x y - ν₂ * Bbar.uyy x y +
        A₁ x y (b x y) * Bbar.ux x y + A₂ x y (b x y) * Bbar.uy x y +
        B x y (b x y) - F x y)
    (hleft : ∀ y, G y ≤ b S.domX.a y)
    (hright : ∀ y, H y ≤ b S.domX.b y)
    (hmargin : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, w < z →
      B x y z - B x y w >
        |A₁ x y z - A₁ x y w| * |Bbar.ux x y| +
          |A₂ x y z - A₂ x y w| * |Bbar.uy x y|) :
    ∀ x ∈ S.domX.closed, ∀ y, u x y ≤ b x y := by
  refine quasilinear_compare_core (F := F) (A₁ := A₁) (A₂ := A₂) (B := B) hν₁ hν₂ (u := u) (v := b) hu.jet Bbar ?_ ?_ ?_ ?_
  · intro x hx y
    rw [hu.residual x hx y]
    exact hres x hx y
  · intro y
    rw [hu.left y]
    exact hleft y
  · intro y
    rw [hu.right y]
    exact hright y
  · intro x hx y z w hzw hux huy
    rw [hux, huy]
    exact hmargin x hx y z w hzw

/-- Quasilinear lower-barrier comparison.  The margin condition uses only the
known lower-barrier jet; no gradient bound is imposed on the unknown solution. -/
theorem quasilinear_strip_lower_barrier_comparison {S : Strip2D} {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u b : ℝ → ℝ → ℝ}
    (hu : NonlinearStripSolution S ν₁ ν₂ A₁ A₂ B F G H u)
    (Bbar : StripEllipticJet2D S b)
    (hres : ∀ x ∈ S.domX.interior, ∀ y,
      -ν₁ * Bbar.uxx x y - ν₂ * Bbar.uyy x y +
        A₁ x y (b x y) * Bbar.ux x y + A₂ x y (b x y) * Bbar.uy x y +
        B x y (b x y) - F x y ≤ 0)
    (hleft : ∀ y, b S.domX.a y ≤ G y)
    (hright : ∀ y, b S.domX.b y ≤ H y)
    (hmargin : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, w < z →
      B x y z - B x y w >
        |A₁ x y z - A₁ x y w| * |Bbar.ux x y| +
          |A₂ x y z - A₂ x y w| * |Bbar.uy x y|) :
    ∀ x ∈ S.domX.closed, ∀ y, b x y ≤ u x y := by
  refine quasilinear_compare_core (F := F) (A₁ := A₁) (A₂ := A₂) (B := B) (u := b) (v := u) hν₁ hν₂ Bbar hu.jet ?_ ?_ ?_ ?_
  · intro x hx y
    rw [hu.residual x hx y]
    exact hres x hx y
  · intro y
    rw [hu.left y]
    exact hleft y
  · intro y
    rw [hu.right y]
    exact hright y
  · intro x hx y z w hzw _ _
    exact hmargin x hx y z w hzw

/-- Two-sided quasilinear barrier sandwich from explicit lower and upper barriers. -/
theorem quasilinear_strip_barrier_sandwich {S : Strip2D} {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u l b : ℝ → ℝ → ℝ}
    (hu : NonlinearStripSolution S ν₁ ν₂ A₁ A₂ B F G H u)
    (L : StripEllipticJet2D S l) (Bbar : StripEllipticJet2D S b)
    (hlo : ∀ x ∈ S.domX.interior, ∀ y,
      -ν₁ * L.uxx x y - ν₂ * L.uyy x y +
        A₁ x y (l x y) * L.ux x y + A₂ x y (l x y) * L.uy x y +
        B x y (l x y) - F x y ≤ 0)
    (hhi : ∀ x ∈ S.domX.interior, ∀ y,
      0 ≤ -ν₁ * Bbar.uxx x y - ν₂ * Bbar.uyy x y +
        A₁ x y (b x y) * Bbar.ux x y + A₂ x y (b x y) * Bbar.uy x y +
        B x y (b x y) - F x y)
    (hleftlo : ∀ y, l S.domX.a y ≤ G y)
    (hrightlo : ∀ y, l S.domX.b y ≤ H y)
    (hlefthi : ∀ y, G y ≤ b S.domX.a y)
    (hrighthi : ∀ y, H y ≤ b S.domX.b y)
    (hmlo : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, w < z →
      B x y z - B x y w >
        |A₁ x y z - A₁ x y w| * |L.ux x y| +
          |A₂ x y z - A₂ x y w| * |L.uy x y|)
    (hmhi : ∀ x ∈ S.domX.interior, ∀ y, ∀ z w : ℝ, w < z →
      B x y z - B x y w >
        |A₁ x y z - A₁ x y w| * |Bbar.ux x y| +
          |A₂ x y z - A₂ x y w| * |Bbar.uy x y|) :
    ∀ x ∈ S.domX.closed, ∀ y, l x y ≤ u x y ∧ u x y ≤ b x y := by
  have h1 := quasilinear_strip_lower_barrier_comparison hν₁ hν₂ hu L hlo hleftlo hrightlo hmlo
  have h2 := quasilinear_strip_barrier_comparison hν₁ hν₂ hu Bbar hhi hlefthi hrighthi hmhi
  exact fun x hx y => ⟨h1 x hx y, h2 x hx y⟩

end

end M6a2D.Nonlinear2D
