/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core

/-! # Two-dimensional domains, classical jets, and operator semantics -/

set_option autoImplicit false

namespace M6a2D

open Set Function
open scoped Topology ContDiff

noncomputable section

structure Rect2D where
  domX : M7a1D.Domain1D
  domY : M7a1D.Domain1D

def Rect2D.closed (R : Rect2D) : Set (ℝ × ℝ) := R.domX.closed ×ˢ R.domY.closed

def Rect2D.interior (R : Rect2D) : Set (ℝ × ℝ) := R.domX.interior ×ˢ R.domY.interior

/-- The periodic coordinate is represented on its real covering line. -/
structure Strip2D where
  domX : M7a1D.Domain1D
  periodY : ℝ
  hLy : 0 < periodY

def Strip2D.closed (S : Strip2D) : Set (ℝ × ℝ) := S.domX.closed ×ˢ univ

def Strip2D.interior (S : Strip2D) : Set (ℝ × ℝ) := S.domX.interior ×ˢ univ

structure Annulus2D where
  r1 : ℝ
  r2 : ℝ
  hr1 : 0 < r1
  hr12 : r1 < r2

def Annulus2D.domR (A : Annulus2D) : M7a1D.Domain1D := ⟨A.r1, A.r2, A.hr12⟩

def Annulus2D.toStrip (A : Annulus2D) : Strip2D :=
  ⟨A.domR, 2 * Real.pi, mul_pos two_pos Real.pi_pos⟩

def polarMap (r θ : ℝ) : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)

theorem polarMap_radius_sq (r θ : ℝ) : (polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2 = r ^ 2 := by
  calc
    _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by unfold polarMap; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem polarMap_radius {r θ : ℝ} (hr : 0 ≤ r) :
    Real.sqrt ((polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2) = r := by
  rw [polarMap_radius_sq, Real.sqrt_sq hr]

theorem polarMap_periodic (r : ℝ) : Periodic (polarMap r) (2 * Real.pi) := by
  intro θ
  unfold polarMap
  rw [Real.cos_periodic θ, Real.sin_periodic θ]

theorem polarMap_injOn (a : ℝ) :
    InjOn (fun p : ℝ × ℝ => polarMap p.1 p.2) (Ioi 0 ×ˢ Ico a (a + 2 * Real.pi)) := by
  rintro ⟨r, θ⟩ hr ⟨q, φ⟩ hq h
  have hrs : 0 < r := hr.1
  have hqs : 0 < q := hq.1
  change polarMap r θ = polarMap q φ at h
  have he : r = q := by
    rw [← polarMap_radius (θ := θ) hrs.le, ← polarMap_radius (θ := φ) hqs.le, h]
  subst q
  have hc : Real.cos θ = Real.cos φ := mul_left_cancel₀ hrs.ne' (congrArg Prod.fst h)
  have hs : Real.sin θ = Real.sin φ := mul_left_cancel₀ hrs.ne' (congrArg Prod.snd h)
  have hθ : θ ∈ Ico a (a + 2 * Real.pi) := hr.2
  have hφ : φ ∈ Ico a (a + 2 * Real.pi) := hq.2
  let : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩
  exact Prod.ext rfl ((AddCircle.coe_eq_coe_iff_of_mem_Ico hθ hφ).mp (Real.Angle.cos_sin_inj hc hs))

/-- A periodic unit-speed curve with a signed Frenet frame. The metric bound ensures local
nondegeneracy; it does not assert global injectivity of the tube. -/
structure ClosedCurve2D where
  L : ℝ
  hL : 0 < L
  γ₁ : ℝ → ℝ
  γ₂ : ℝ → ℝ
  periodic₁ : Periodic γ₁ L
  periodic₂ : Periodic γ₂ L
  T₁ : ℝ → ℝ
  T₂ : ℝ → ℝ
  dγ₁ : ∀ s, HasDerivAt γ₁ (T₁ s) s
  dγ₂ : ∀ s, HasDerivAt γ₂ (T₂ s) s
  unitT : ∀ s, T₁ s ^ 2 + T₂ s ^ 2 = 1
  κ : ℝ → ℝ
  continuousκ : Continuous κ
  dT₁ : ∀ s, HasDerivAt T₁ (κ s * (-T₂ s)) s
  dT₂ : ∀ s, HasDerivAt T₂ (κ s * T₁ s) s
  r0 : ℝ
  hr0 : 0 < r0
  c0 : ℝ
  hc0 : 0 < c0
  jacobianBound : ∀ s, ∀ r ∈ Icc (-r0) r0, c0 ≤ 1 - κ s * r

private theorem contDiff_two_of_jet {f d dd : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (d s) s)
    (hd : ∀ s, HasDerivAt d (dd s) s) (hdd : Continuous dd) : ContDiff ℝ 2 f := by
  have h₁ : deriv f = d := funext fun s => (hf s).deriv
  have h₂ : deriv d = dd := funext fun s => (hd s).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, h₁, contDiff_one_iff_deriv, h₂]
  exact ⟨fun s => (hf s).differentiableAt, by simp, fun s => (hd s).differentiableAt, hdd⟩

theorem ClosedCurve2D.contDiff_gamma (Γ : ClosedCurve2D) : ContDiff ℝ 2 (fun s => (Γ.γ₁ s, Γ.γ₂ s)) := by
  have h₁ : Continuous Γ.T₁ := continuous_iff_continuousAt.mpr fun s => (Γ.dT₁ s).continuousAt
  have h₂ : Continuous Γ.T₂ := continuous_iff_continuousAt.mpr fun s => (Γ.dT₂ s).continuousAt
  exact (contDiff_two_of_jet Γ.dγ₁ Γ.dT₁ (Γ.continuousκ.mul h₂.neg)).prodMk
    (contDiff_two_of_jet Γ.dγ₂ Γ.dT₂ (Γ.continuousκ.mul h₁))

def ClosedCurve2D.N₁ (Γ : ClosedCurve2D) (s : ℝ) : ℝ := -Γ.T₂ s

def ClosedCurve2D.N₂ (Γ : ClosedCurve2D) (s : ℝ) : ℝ := Γ.T₁ s

theorem ClosedCurve2D.dN₁ (Γ : ClosedCurve2D) (s : ℝ) :
    HasDerivAt Γ.N₁ (-Γ.κ s * Γ.T₁ s) s := by
  change HasDerivAt (-Γ.T₂) (-Γ.κ s * Γ.T₁ s) s
  simpa only [neg_mul] using (Γ.dT₂ s).neg

theorem ClosedCurve2D.dN₂ (Γ : ClosedCurve2D) (s : ℝ) :
    HasDerivAt Γ.N₂ (-Γ.κ s * Γ.T₂ s) s := by
  change HasDerivAt Γ.T₁ (-Γ.κ s * Γ.T₂ s) s
  simpa only [mul_neg, neg_mul] using Γ.dT₁ s

theorem ClosedCurve2D.unitN (Γ : ClosedCurve2D) (s : ℝ) : Γ.N₁ s ^ 2 + Γ.N₂ s ^ 2 = 1 := by
  simpa [N₁, N₂, add_comm] using Γ.unitT s

theorem ClosedCurve2D.orthogonal (Γ : ClosedCurve2D) (s : ℝ) :
    Γ.T₁ s * Γ.N₁ s + Γ.T₂ s * Γ.N₂ s = 0 := by
  unfold N₁ N₂
  ring

private theorem periodic_of_hasDerivAt {f d : ℝ → ℝ} {L : ℝ}
    (hf : Periodic f L) (hd : ∀ s, HasDerivAt f (d s) s) : Periodic d L := by
  intro s
  have h : HasDerivAt (fun x => f (x + L)) (d (s + L)) s :=
    (hd (s + L)).comp s ((hasDerivAt_id s).add_const L) |>.congr_deriv (mul_one _)
  have he : (fun x => f (x + L)) = f := funext hf
  rw [he] at h
  exact h.unique (hd s)

theorem ClosedCurve2D.periodicT₁ (Γ : ClosedCurve2D) : Periodic Γ.T₁ Γ.L :=
  periodic_of_hasDerivAt Γ.periodic₁ Γ.dγ₁

theorem ClosedCurve2D.periodicT₂ (Γ : ClosedCurve2D) : Periodic Γ.T₂ Γ.L :=
  periodic_of_hasDerivAt Γ.periodic₂ Γ.dγ₂

theorem ClosedCurve2D.periodicκ (Γ : ClosedCurve2D) : Periodic Γ.κ Γ.L := by
  intro s
  have h₁ := periodic_of_hasDerivAt Γ.periodicT₁ Γ.dT₁ s
  have h₂ := periodic_of_hasDerivAt Γ.periodicT₂ Γ.dT₂ s
  rw [Γ.periodicT₂ s] at h₁
  rw [Γ.periodicT₁ s] at h₂
  by_cases ht : Γ.T₁ s = 0
  · have hn : -Γ.T₂ s ≠ 0 := by intro hz; have hu := Γ.unitT s; simp_all
    exact mul_right_cancel₀ hn h₁
  · exact mul_right_cancel₀ ht h₂

def ClosedCurve2D.domR (Γ : ClosedCurve2D) : M7a1D.Domain1D :=
  ⟨-Γ.r0, Γ.r0, by linarith [Γ.hr0]⟩

def ClosedCurve2D.minusInterior (Γ : ClosedCurve2D) : Set (ℝ × ℝ) := univ ×ˢ Ioo (-Γ.r0) 0

def ClosedCurve2D.plusInterior (Γ : ClosedCurve2D) : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 Γ.r0

def tubularMap (Γ : ClosedCurve2D) (s r : ℝ) : ℝ × ℝ :=
  (Γ.γ₁ s + r * Γ.N₁ s, Γ.γ₂ s + r * Γ.N₂ s)

def tubularJacobian (Γ : ClosedCurve2D) (s r : ℝ) : ℝ := 1 - Γ.κ s * r

theorem tubularJacobian_pos (Γ : ClosedCurve2D) (s r : ℝ) (hr : r ∈ Γ.domR.closed) :
    0 < tubularJacobian Γ s r := Γ.hc0.trans_le (Γ.jacobianBound s r hr)

theorem tubularMap_periodic (Γ : ClosedCurve2D) (r : ℝ) :
    Periodic (fun s => tubularMap Γ s r) Γ.L := by
  intro s
  simp only [tubularMap, ClosedCurve2D.N₁, ClosedCurve2D.N₂, Γ.periodic₁ s, Γ.periodic₂ s,
    Γ.periodicT₁ s, Γ.periodicT₂ s]

theorem tubularJacobian_periodic (Γ : ClosedCurve2D) (r : ℝ) :
    Periodic (fun s => tubularJacobian Γ s r) Γ.L := by
  intro s
  simp only [tubularJacobian, Γ.periodicκ s]

theorem tubularMap_ds (Γ : ClosedCurve2D) (s r : ℝ) :
    HasDerivAt (fun z => (tubularMap Γ z r).1) (tubularJacobian Γ s r * Γ.T₁ s) s ∧
    HasDerivAt (fun z => (tubularMap Γ z r).2) (tubularJacobian Γ s r * Γ.T₂ s) s := by
  constructor
  · exact ((Γ.dγ₁ s).add ((Γ.dN₁ s).const_mul r)).congr_deriv (by unfold tubularJacobian; ring)
  · exact ((Γ.dγ₂ s).add ((Γ.dN₂ s).const_mul r)).congr_deriv (by unfold tubularJacobian; ring)

theorem tubularMap_dr (Γ : ClosedCurve2D) (s r : ℝ) :
    HasDerivAt (fun z => (tubularMap Γ s z).1) (Γ.N₁ s) r ∧
    HasDerivAt (fun z => (tubularMap Γ s z).2) (Γ.N₂ s) r := by
  constructor
  · change HasDerivAt (fun z => Γ.γ₁ s + z * Γ.N₁ s) (Γ.N₁ s) r
    simpa only [one_mul, id_eq] using ((hasDerivAt_id r).mul_const (Γ.N₁ s)).const_add (Γ.γ₁ s)
  · change HasDerivAt (fun z => Γ.γ₂ s + z * Γ.N₂ s) (Γ.N₂ s) r
    simpa only [one_mul, id_eq] using ((hasDerivAt_id r).mul_const (Γ.N₂ s)).const_add (Γ.γ₂ s)

theorem tubularJacobian_det (Γ : ClosedCurve2D) (s r : ℝ) :
    tubularJacobian Γ s r * Γ.T₁ s * Γ.N₂ s - tubularJacobian Γ s r * Γ.T₂ s * Γ.N₁ s =
      tubularJacobian Γ s r := by
  calc
    _ = tubularJacobian Γ s r * (Γ.T₁ s ^ 2 + Γ.T₂ s ^ 2) := by
      unfold ClosedCurve2D.N₁ ClosedCurve2D.N₂
      ring
    _ = _ := by rw [Γ.unitT s, mul_one]

/-- Clockwise arclength parametrization, with the shared normal pointing radially outward. -/
def circleCurve (R : ℝ) (hR : 0 < R) : ClosedCurve2D where
  L := 2 * Real.pi * R
  hL := mul_pos (mul_pos two_pos Real.pi_pos) hR
  γ₁ s := R * Real.cos (s / R)
  γ₂ s := -(R * Real.sin (s / R))
  periodic₁ s := by
    dsimp only
    rw [add_div, mul_div_cancel_right₀ _ hR.ne', Real.cos_periodic (s / R)]
  periodic₂ s := by
    dsimp only
    rw [add_div, mul_div_cancel_right₀ _ hR.ne', Real.sin_periodic (s / R)]
  T₁ s := -Real.sin (s / R)
  T₂ s := -Real.cos (s / R)
  dγ₁ s := by
    refine (((hasDerivAt_id s).div_const R).cos.const_mul R).congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hR.ne']
  dγ₂ s := by
    refine (((hasDerivAt_id s).div_const R).sin.const_mul R).neg.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hR.ne']
  unitT s := by simpa only [neg_sq] using Real.sin_sq_add_cos_sq (s / R)
  κ _ := -1 / R
  continuousκ := continuous_const
  dT₁ s := by
    refine (((hasDerivAt_id s).div_const R).sin.neg).congr_deriv ?_
    dsimp only [id_eq]
    ring
  dT₂ s := by
    refine (((hasDerivAt_id s).div_const R).cos.neg).congr_deriv ?_
    dsimp only [id_eq]
    ring
  r0 := R / 2
  hr0 := half_pos hR
  c0 := 1 / 2
  hc0 := by norm_num
  jacobianBound _ r hr := by
    have he : (-1 : ℝ) / R * r = -(r / R) := by ring
    rw [he]
    have hb : -(1 / 2 : ℝ) ≤ r / R := (le_div_iff₀ hR).mpr (by linarith [hr.1])
    linarith

theorem circleCurve_tubularMap (R : ℝ) (hR : 0 < R) (s r : ℝ) :
    tubularMap (circleCurve R hR) s r = polarMap (R + r) (-(s / R)) := by
  apply Prod.ext
  · simp only [tubularMap, circleCurve, ClosedCurve2D.N₁, polarMap, neg_neg, Real.cos_neg]
    ring
  · simp only [tubularMap, circleCurve, ClosedCurve2D.N₂, polarMap, Real.sin_neg]
    ring

/-- `g` takes the tangential coordinate and then time. Stationary comparisons use time zero. -/
structure BoundaryOp2D where
  alpha : ℝ
  beta : ℝ
  g : ℝ → ℝ → ℝ

def BoundaryOp2D.slice (B : BoundaryOp2D) (y : ℝ) : M7a1D.BoundaryOp1D :=
  ⟨B.alpha, B.beta, B.g y⟩

def BoundaryOp2D.dirichlet (g : ℝ → ℝ → ℝ) : BoundaryOp2D := ⟨1, 0, g⟩

def BoundaryOp2D.neumann (g : ℝ → ℝ → ℝ) : BoundaryOp2D := ⟨0, 1, g⟩

def BoundaryOp2D.robin (α β : ℝ) (g : ℝ → ℝ → ℝ) : BoundaryOp2D := ⟨α, β, g⟩

def BoundaryOp2D.IsOutwardNonneg (B : BoundaryOp2D) : Prop :=
  0 ≤ B.alpha ∧ 0 ≤ B.beta ∧ 0 < B.alpha + B.beta

def BoundaryOp2D.IsStrictRobinOrDirichlet (B : BoundaryOp2D) : Prop := 0 < B.alpha ∧ 0 ≤ B.beta

def BoundaryOp2D.evalMinus (B : BoundaryOp2D) (uVal un y t : ℝ) : ℝ :=
  (B.slice y).evalLeft uVal un t

def BoundaryOp2D.evalPlus (B : BoundaryOp2D) (uVal un y t : ℝ) : ℝ :=
  (B.slice y).evalRight uVal un t

/-- `Ω` is the open region on which the residual is tested. -/
structure Elliptic2DProblem (Ω : Set (ℝ × ℝ)) where
  a11 : ℝ → ℝ → ℝ
  a22 : ℝ → ℝ → ℝ
  b1 : ℝ → ℝ → ℝ
  b2 : ℝ → ℝ → ℝ
  reaction : ℝ → ℝ → ℝ → ℝ
  source : ℝ → ℝ → ℝ
  ha11_pos : ∀ x y, (x, y) ∈ Ω → 0 < a11 x y
  ha22_pos : ∀ x y, (x, y) ∈ Ω → 0 < a22 x y

def Elliptic2DProblem.ellipticResidual {Ω : Set (ℝ × ℝ)} (P : Elliptic2DProblem Ω)
    (x y uVal ux uxx uy uyy : ℝ) : ℝ :=
  -P.a11 x y * uxx - P.a22 x y * uyy + P.b1 x y * ux + P.b2 x y * uy +
    P.reaction x y uVal - P.source x y

structure Parabolic2DProblem (Ω : Set (ℝ × ℝ)) where
  a11 : ℝ → ℝ → ℝ
  a22 : ℝ → ℝ → ℝ
  b1 : ℝ → ℝ → ℝ
  b2 : ℝ → ℝ → ℝ
  reaction : ℝ → ℝ → ℝ → ℝ → ℝ
  source : ℝ → ℝ → ℝ → ℝ
  ha11_pos : ∀ x y, (x, y) ∈ Ω → 0 < a11 x y
  ha22_pos : ∀ x y, (x, y) ∈ Ω → 0 < a22 x y

def Parabolic2DProblem.parabolicResidual {Ω : Set (ℝ × ℝ)} (P : Parabolic2DProblem Ω)
    (x y t uVal ut ux uxx uy uyy : ℝ) : ℝ :=
  ut - P.a11 x y * uxx - P.a22 x y * uyy + P.b1 x y * ux + P.b2 x y * uy +
    P.reaction x y t uVal - P.source x y t

/-- Equality is tested on all value and derivative slots, not just on a chosen solution. -/
structure Residual2DEq (Ω : Set (ℝ × ℝ)) (I : Set ℝ)
    (standard external : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  eqOn : ∀ x y, (x, y) ∈ Ω → ∀ t ∈ I, ∀ z zt zx zxx zy zyy,
    external x y t z zt zx zxx zy zyy = standard x y t z zt zx zxx zy zyy

structure EllipticResidual2DEq {Ω : Set (ℝ × ℝ)} (P : Elliptic2DProblem Ω)
    (external : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  eqOn : ∀ x y, (x, y) ∈ Ω → ∀ z zx zxx zy zyy,
    external x y z zx zxx zy zyy = P.ellipticResidual x y z zx zxx zy zyy

theorem solution_satisfies_external_elliptic_residual {Ω : Set (ℝ × ℝ)} {P : Elliptic2DProblem Ω}
    {external : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (bridge : EllipticResidual2DEq P external)
    {x y z zx zxx zy zyy : ℝ} (hp : (x, y) ∈ Ω) (h : P.ellipticResidual x y z zx zxx zy zyy = 0) :
    external x y z zx zxx zy zyy = 0 := (bridge.eqOn x y hp z zx zxx zy zyy).trans h

structure Boundary2DEq (Bminus Bplus : BoundaryOp2D) (Y I : Set ℝ)
    (extMinus extPlus : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  minus : ∀ y ∈ Y, ∀ t ∈ I, ∀ z zn, extMinus z zn y t = Bminus.evalMinus z zn y t
  plus : ∀ y ∈ Y, ∀ t ∈ I, ∀ z zn, extPlus z zn y t = Bplus.evalPlus z zn y t

/-- Both traces are measured in the increasing normal coordinate. -/
def fluxJump (Dminus Dplus urMinus urPlus : ℝ → ℝ) (s : ℝ) : ℝ :=
  Dplus s * urPlus s - Dminus s * urMinus s

structure Flux2DEq (Dminus Dplus : ℝ → ℝ) (external : ℝ → ℝ → ℝ → ℝ) : Prop where
  eqAt : ∀ s zm zp, external s zm zp = Dplus s * zp - Dminus s * zm

theorem solution_satisfies_external_residual {Ω : Set (ℝ × ℝ)} {I : Set ℝ}
    {standard external : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (bridge : Residual2DEq Ω I standard external) {x y t z zt zx zxx zy zyy : ℝ}
    (hp : (x, y) ∈ Ω) (ht : t ∈ I) (h : standard x y t z zt zx zxx zy zyy = 0) :
    external x y t z zt zx zxx zy zyy = 0 := (bridge.eqOn x y hp t ht z zt zx zxx zy zyy).trans h

theorem solution_satisfies_external_bc {Bminus Bplus : BoundaryOp2D} {Y I : Set ℝ}
    {extMinus extPlus : ℝ → ℝ → ℝ → ℝ → ℝ}
    (bridge : Boundary2DEq Bminus Bplus Y I extMinus extPlus) {y t l ln r rn : ℝ}
    (hy : y ∈ Y) (ht : t ∈ I) (hl : Bminus.evalMinus l ln y t = 0) (hr : Bplus.evalPlus r rn y t = 0) :
    extMinus l ln y t = 0 ∧ extPlus r rn y t = 0 :=
  ⟨(bridge.minus y hy t ht l ln).trans hl, (bridge.plus y hy t ht r rn).trans hr⟩

theorem flux_transfer {Dminus Dplus urMinus urPlus : ℝ → ℝ} {external : ℝ → ℝ → ℝ → ℝ}
    (bridge : Flux2DEq Dminus Dplus external) {s q : ℝ}
    (h : fluxJump Dminus Dplus urMinus urPlus s = q) : external s (urMinus s) (urPlus s) = q :=
  (bridge.eqAt s (urMinus s) (urPlus s)).trans h

/-- Only iterated pure spatial derivatives are prescribed; no mixed or joint higher
regularity is part of the jet. -/
structure InteriorJet2D (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) where
  ux : ℝ → ℝ → ℝ
  uxx : ℝ → ℝ → ℝ
  uy : ℝ → ℝ → ℝ
  uyy : ℝ → ℝ → ℝ
  dx : ∀ x y, (x, y) ∈ Ω → HasDerivAt (fun z => u z y) (ux x y) x
  dxx : ∀ x y, (x, y) ∈ Ω → HasDerivAt (fun z => ux z y) (uxx x y) x
  dy : ∀ x y, (x, y) ∈ Ω → HasDerivAt (u x) (uy x y) y
  dyy : ∀ x y, (x, y) ∈ Ω → HasDerivAt (uy x) (uyy x y) y

def Elliptic2DProblem.residualOn {Ω : Set (ℝ × ℝ)} (P : Elliptic2DProblem Ω) {u : ℝ → ℝ → ℝ}
    (J : InteriorJet2D Ω u) (x y : ℝ) : ℝ :=
  P.ellipticResidual x y (u x y) (J.ux x y) (J.uxx x y) (J.uy x y) (J.uyy x y)

def Parabolic2DProblem.residualOn {Ω : Set (ℝ × ℝ)} (P : Parabolic2DProblem Ω) {u : ℝ → ℝ → ℝ}
    (J : InteriorJet2D Ω u) (x y t ut : ℝ) : ℝ :=
  P.parabolicResidual x y t (u x y) ut (J.ux x y) (J.uxx x y) (J.uy x y) (J.uyy x y)

structure RectEllipticJet2D (R : Rect2D) (u : ℝ → ℝ → ℝ) extends InteriorJet2D R.interior u where
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) R.closed
  left : ∀ y ∈ R.domY.closed,
    HasDerivWithinAt (fun z => u z y) (ux R.domX.a y) R.domX.closed R.domX.a
  right : ∀ y ∈ R.domY.closed,
    HasDerivWithinAt (fun z => u z y) (ux R.domX.b y) R.domX.closed R.domX.b
  bottom : ∀ x ∈ R.domX.closed,
    HasDerivWithinAt (u x) (uy x R.domY.a) R.domY.closed R.domY.a
  top : ∀ x ∈ R.domX.closed,
    HasDerivWithinAt (u x) (uy x R.domY.b) R.domY.closed R.domY.b

structure StripSpaceJet2D (S : Strip2D) (u : ℝ → ℝ → ℝ) extends InteriorJet2D S.interior u where
  left : ∀ y, HasDerivWithinAt (fun z => u z y) (ux S.domX.a y) S.domX.closed S.domX.a
  right : ∀ y, HasDerivWithinAt (fun z => u z y) (ux S.domX.b y) S.domX.closed S.domX.b

structure StripEllipticJet2D (S : Strip2D) (u : ℝ → ℝ → ℝ) extends StripSpaceJet2D S u where
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) S.closed
  periodicY : ∀ x ∈ S.domX.closed, Periodic (u x) S.periodY

structure StripParabolicPeriodicJet2D (S : Strip2D) (T : ℝ) (u : ℝ → ℝ → ℝ → ℝ) where
  space : ∀ t, StripSpaceJet2D S (fun x y => u x y t)
  continuousOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2) (S.domX.closed ×ˢ univ)
  periodicY : ∀ x ∈ S.domX.closed, ∀ t, Periodic (fun y => u x y t) S.periodY
  periodicT : ∀ x ∈ S.domX.closed, ∀ y, Periodic (u x y) T
  ut : ℝ → ℝ → ℝ → ℝ
  dt : ∀ x ∈ S.domX.interior, ∀ y t, HasDerivAt (u x y) (ut x y t) t

structure StripParabolicWindowJet2D (S : Strip2D) (t0 t1 : ℝ) (u : ℝ → ℝ → ℝ → ℝ) where
  space : ∀ t ∈ Icc t0 t1, StripSpaceJet2D S (fun x y => u x y t)
  continuousOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2)
    (S.domX.closed ×ˢ (univ ×ˢ Icc t0 t1))
  periodicY : ∀ x ∈ S.domX.closed, ∀ t ∈ Icc t0 t1, Periodic (fun y => u x y t) S.periodY
  ut : ℝ → ℝ → ℝ → ℝ
  dt : ∀ x ∈ S.domX.interior, ∀ y, ∀ t ∈ Ioo t0 t1, HasDerivAt (u x y) (ut x y t) t

/-- In tubular coordinates `(s,r)`, the second derivative slot is the shared normal direction.
The interface traces are separate, including when both vanish. -/
structure TwoRegionTubularSpaceJet2D (Γ : ClosedCurve2D) (u : ℝ → ℝ → ℝ) where
  minus : InteriorJet2D Γ.minusInterior u
  plus : InteriorJet2D Γ.plusInterior u
  urMinus : ℝ → ℝ
  urPlus : ℝ → ℝ
  urLeft : ℝ → ℝ
  urRight : ℝ → ℝ
  dMinus : ∀ s, HasDerivWithinAt (u s) (urMinus s) (Iic 0) 0
  dPlus : ∀ s, HasDerivWithinAt (u s) (urPlus s) (Ici 0) 0
  left : ∀ s, HasDerivWithinAt (u s) (urLeft s) Γ.domR.closed (-Γ.r0)
  right : ∀ s, HasDerivWithinAt (u s) (urRight s) Γ.domR.closed Γ.r0

structure TwoRegionTubularEllipticJet2D (Γ : ClosedCurve2D) (u : ℝ → ℝ → ℝ)
    extends TwoRegionTubularSpaceJet2D Γ u where
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Γ.domR.closed)
  periodicS : ∀ r ∈ Γ.domR.closed, Periodic (fun s => u s r) Γ.L

structure TwoRegionTubularParabolicPeriodicJet2D (Γ : ClosedCurve2D) (T : ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) where
  space : ∀ t, TwoRegionTubularSpaceJet2D Γ (fun s r => u s r t)
  continuousOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2)
    (univ ×ˢ (Γ.domR.closed ×ˢ univ))
  periodicS : ∀ r ∈ Γ.domR.closed, ∀ t, Periodic (fun s => u s r t) Γ.L
  periodicT : ∀ s, ∀ r ∈ Γ.domR.closed, Periodic (u s r) T
  ut : ℝ → ℝ → ℝ → ℝ
  dt : ∀ s r, ((s, r) ∈ Γ.minusInterior ∨ (s, r) ∈ Γ.plusInterior) → ∀ t,
    HasDerivAt (u s r) (ut s r t) t

inductive Existence2DHonestyTag
  | conditionalImplicationProved
  | explicitSeparableWitnessInstantiated
  | generalCurveNotConstructed
  | nonZeroInhomogeneousConsumerDrained

/-- A general-curve missing tag cannot be paired with certification or nonexistence. -/
structure Honest2DDispatch (Target : Prop) where
  outcome : M7a1D.DispatchOutcome Target
  tag : Existence2DHonestyTag
  generalCurve_isMissing : tag = .generalCurveNotConstructed →
    outcome = .missing (.witnessNotProvided "2D general curved-interface existence engine not constructed")

def honestCertified {Target : Prop} (proof : Target) (tag : Existence2DHonestyTag)
    (htag : tag ≠ .generalCurveNotConstructed) : Honest2DDispatch Target :=
  ⟨.certified proof, tag, fun h => (htag h).elim⟩

def honestGeneralCurveMissing (Target : Prop) : Honest2DDispatch Target :=
  ⟨.missing (.witnessNotProvided "2D general curved-interface existence engine not constructed"),
    .generalCurveNotConstructed, fun _ => rfl⟩

end

-- Public axiom inventory

end M6a2D
