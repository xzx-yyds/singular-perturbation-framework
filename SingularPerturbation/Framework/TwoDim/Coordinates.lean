/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.TwoDim.Comparison

/-! # Exact pullbacks of the planar elliptic operator -/

set_option autoImplicit false

namespace M6a2D

open Set Filter Function
open scoped Topology ContDiff

noncomputable section

abbrev Plane := ℝ × ℝ

def planeDot (a b : Plane) : ℝ := a.1 * b.1 + a.2 * b.2

def planeGrad (u : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ u p (1, 0), fderiv ℝ u p (0, 1))

def planeHessian (u : Plane → ℝ) (p a b : Plane) : ℝ :=
  fderiv ℝ (fderiv ℝ u) p a b

def planeLaplacian (u : Plane → ℝ) (p : Plane) : ℝ :=
  planeHessian u p (1, 0) (1, 0) + planeHessian u p (0, 1) (0, 1)

private theorem clm_pair (F : Plane →L[ℝ] ℝ) (v : Plane) :
    F v = F (1, 0) * v.1 + F (0, 1) * v.2 := by
  have hv : v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) = v := by ext <;> simp
  calc
    F v = F (v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane)) := congrArg F hv.symm
    _ = _ := by rw [map_add, map_smul, map_smul]; ring

private theorem fderiv_dot (u : Plane → ℝ) (p v : Plane) :
    fderiv ℝ u p v = planeDot (planeGrad u p) v := clm_pair _ _

private theorem path_first {u : Plane → ℝ} {γ : ℝ → Plane} {v : Plane} {x : ℝ}
    (hu : DifferentiableAt ℝ u (γ x)) (hγ : HasDerivAt γ v x) :
    HasDerivAt (fun z => u (γ z)) (planeDot (planeGrad u (γ x)) v) x := by
  rw [← fderiv_dot]
  exact hu.hasFDerivAt.comp_hasDerivAt x hγ

private theorem path_second {u : Plane → ℝ} {γ dγ : ℝ → Plane} {a : Plane} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u (γ x)) (hγ : ∀ z, HasDerivAt γ (dγ z) z)
    (ha : HasDerivAt dγ a x) :
    HasDerivAt (deriv (fun z => u (γ z)))
      (planeHessian u (γ x) (dγ x) (dγ x) + planeDot (planeGrad u (γ x)) a) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) (γ x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ u (γ z) := by
    have hh := (hγ x).continuousAt.eventually (hu.eventually (by norm_num))
    exact hh.mono fun _ hz => hz.differentiableAt (by norm_num)
  rw [← fderiv_dot]
  exact ((hdf.hasFDerivAt.comp_hasDerivAt x (hγ x)).clm_apply ha).congr_of_eventuallyEq
    (he.mono fun z hz => (hz.hasFDerivAt.comp_hasDerivAt z (hγ z)).deriv)

/-- The Fréchet trace is the sum of the actual iterated Cartesian partial derivatives. -/
theorem planeLaplacian_eq_cartesian {u : Plane → ℝ} {x y : ℝ} (hu : ContDiffAt ℝ 2 u (x,y)) :
    planeLaplacian u (x,y) = deriv (deriv (fun z => u (z,y))) x + deriv (deriv (fun z => u (x,z))) y := by
  have hx (z : ℝ) : HasDerivAt (fun q => (q,y)) (1,0) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z y)
  have hy (z : ℝ) : HasDerivAt (fun q => (x,q)) (0,1) z :=
    (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
  have hxx := (path_second (γ := fun z => (z,y)) hu hx (hasDerivAt_const x (1,0))).deriv
  have hyy := (path_second (γ := fun z => (x,z)) hu hy (hasDerivAt_const y (0,1))).deriv
  simp only [planeDot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hxx hyy
  rw [hxx, hyy]
  rfl

private def turned (a : Plane) : Plane := (-a.2, a.1)

private theorem hessian_frame (u : Plane → ℝ) (p a : Plane)
    (ha : a.1 ^ 2 + a.2 ^ 2 = 1) :
    planeHessian u p a a + planeHessian u p (turned a) (turned a) = planeLaplacian u p := by
  let H := fderiv ℝ (fderiv ℝ u) p
  have hf (v : Plane) : H v = v.1 • H (1, 0) + v.2 • H (0, 1) := by
    have h : v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) = v := by ext <;> simp
    conv_lhs => rw [← h]
    rw [map_add, map_smul, map_smul]
  change H a a + H (turned a) (turned a) = H (1, 0) (1, 0) + H (0, 1) (0, 1)
  calc
    _ = (a.1 ^ 2 + a.2 ^ 2) * (H (1, 0) (1, 0) + H (0, 1) (0, 1)) := by
      rw [hf a, hf (turned a)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [clm_pair (H (1, 0)) a, clm_pair (H (0, 1)) a,
        clm_pair (H (1, 0)) (turned a), clm_pair (H (0, 1)) (turned a)]
      unfold turned
      ring
    _ = _ := by rw [ha, one_mul]

private theorem hessian_scale (u : Plane → ℝ) (p a : Plane) (c : ℝ) :
    planeHessian u p (c • a) (c • a) = c ^ 2 * planeHessian u p a a := by
  simp [planeHessian, map_smul, pow_two, mul_assoc]

private theorem dot_scale (v a : Plane) (c : ℝ) : planeDot v (c • a) = c * planeDot v a := by
  unfold planeDot
  change v.1 * (c * a.1) + v.2 * (c * a.2) = _
  ring

private theorem dot_add (v a b : Plane) : planeDot v (a + b) = planeDot v a + planeDot v b := by
  unfold planeDot
  change v.1 * (a.1 + b.1) + v.2 * (a.2 + b.2) = _
  ring

private theorem dot_frame (b v a : Plane) (ha : a.1 ^ 2 + a.2 ^ 2 = 1) :
    planeDot b v = planeDot b a * planeDot v a + planeDot b (turned a) * planeDot v (turned a) := by
  calc
    _ = (a.1 ^ 2 + a.2 ^ 2) * planeDot b v := by rw [ha, one_mul]
    _ = _ := by unfold planeDot turned; ring

private def radial (θ : ℝ) : Plane := (Real.cos θ, Real.sin θ)

private theorem radial_unit (θ : ℝ) : (radial θ).1 ^ 2 + (radial θ).2 ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq θ

private theorem polar_dr (r θ : ℝ) : HasDerivAt (fun z => polarMap z θ) (radial θ) r := by
  simpa only [polarMap, radial, one_mul, id_eq] using (((hasDerivAt_id r).mul_const (Real.cos θ)).prodMk
    ((hasDerivAt_id r).mul_const (Real.sin θ)))

private theorem polar_dθ (r θ : ℝ) : HasDerivAt (polarMap r) (r • turned (radial θ)) θ :=
  ((Real.hasDerivAt_cos θ).const_mul r).prodMk ((Real.hasDerivAt_sin θ).const_mul r)

private theorem polar_ddθ (r θ : ℝ) :
    HasDerivAt (fun z => r • turned (radial z)) ((-r) • radial θ) θ := by
  convert (((Real.hasDerivAt_sin θ).neg.const_mul r).prodMk
    ((Real.hasDerivAt_cos θ).const_mul r)) using 1
  · rfl
  · exact Prod.ext (by change -r * Real.cos θ = r * -Real.cos θ; ring)
      (by change -r * Real.sin θ = r * -Real.sin θ; ring)

def polarPullback (u : Plane → ℝ) (r θ : ℝ) : ℝ := u (polarMap r θ)

theorem polarPullback_hasDerivAt_r {u : Plane → ℝ} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (polarMap r θ)) :
    HasDerivAt (fun z => polarPullback u z θ)
      ((planeGrad u (polarMap r θ)).1 * Real.cos θ +
        (planeGrad u (polarMap r θ)).2 * Real.sin θ) r := path_first (γ := fun z => polarMap z θ) hu (polar_dr r θ)

theorem polarPullback_hasDerivAt_theta {u : Plane → ℝ} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (polarMap r θ)) :
    HasDerivAt (polarPullback u r)
      (-r * (planeGrad u (polarMap r θ)).1 * Real.sin θ +
        r * (planeGrad u (polarMap r θ)).2 * Real.cos θ) θ := by
  apply (path_first hu (polar_dθ r θ)).congr_deriv
  rw [dot_scale]
  unfold radial turned planeDot
  ring

theorem polarPullback_hasDerivAt_rr {u : Plane → ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (polarMap r θ)) :
    HasDerivAt (deriv (fun z => polarPullback u z θ))
      (planeHessian u (polarMap r θ) (Real.cos θ, Real.sin θ) (Real.cos θ, Real.sin θ)) r := by
  simpa only [polarPullback, planeDot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, radial] using
    path_second (γ := fun z => polarMap z θ) hu (fun z => polar_dr z θ)
      (hasDerivAt_const r (radial θ))

theorem polarPullback_hasDerivAt_thetatheta {u : Plane → ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (polarMap r θ)) :
    HasDerivAt (deriv (polarPullback u r))
      (r ^ 2 * planeHessian u (polarMap r θ) (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ) -
        r * deriv (fun z => polarPullback u z θ) r) θ := by
  apply (path_second hu (polar_dθ r) (polar_ddθ r θ)).congr_deriv
  rw [hessian_scale, dot_scale, (polarPullback_hasDerivAt_r (hu.differentiableAt (by norm_num))).deriv]
  unfold radial turned planeDot
  ring

theorem polarPullback_grad_sq_eq {u : Plane → ℝ} {r θ : ℝ} (hr : r ≠ 0)
    (hu : DifferentiableAt ℝ u (polarMap r θ)) :
    planeDot (planeGrad u (polarMap r θ)) (planeGrad u (polarMap r θ)) =
      deriv (fun z => polarPullback u z θ) r ^ 2 + r⁻¹ ^ 2 * deriv (polarPullback u r) θ ^ 2 := by
  rw [show deriv (fun z => polarPullback u z θ) r = _ from
    (path_first (γ := fun z => polarMap z θ) hu (polar_dr r θ)).deriv,
    show deriv (polarPullback u r) θ = _ from (path_first hu (polar_dθ r θ)).deriv, dot_scale]
  rw [dot_frame _ _ _ (radial_unit θ)]
  field_simp

theorem polarPullback_laplacian_eq {u : Plane → ℝ} {r θ : ℝ} (hr : r ≠ 0)
    (hu : ContDiffAt ℝ 2 u (polarMap r θ)) :
    planeLaplacian u (polarMap r θ) = deriv (deriv (fun z => polarPullback u z θ)) r +
      r⁻¹ * deriv (fun z => polarPullback u z θ) r + r⁻¹ ^ 2 * deriv (deriv (polarPullback u r)) θ := by
  rw [(polarPullback_hasDerivAt_rr hu).deriv, (polarPullback_hasDerivAt_thetatheta hu).deriv,
    ← hessian_frame u _ _ (radial_unit θ)]
  field_simp
  unfold radial turned
  ring

theorem annulus_curvature_term_bound (A : Annulus2D) {r : ℝ} (hr : r ∈ A.domR.closed) :
    r⁻¹ ∈ Icc A.r2⁻¹ A.r1⁻¹ ∧ r⁻¹ ^ 2 ∈ Icc (A.r2⁻¹ ^ 2) (A.r1⁻¹ ^ 2) := by
  have hp : 0 < r := A.hr1.trans_le hr.1
  have h₁ : A.r2⁻¹ ≤ r⁻¹ := (inv_le_inv₀ (A.hr1.trans A.hr12) hp).2 hr.2
  have h₂ : r⁻¹ ≤ A.r1⁻¹ := (inv_le_inv₀ hp A.hr1).2 hr.1
  exact ⟨⟨h₁, h₂⟩, ⟨pow_le_pow_left₀ (inv_nonneg.mpr (A.hr1.trans A.hr12).le) h₁ _,
    pow_le_pow_left₀ (inv_nonneg.mpr hp.le) h₂ _⟩⟩

private def tangent (Γ : ClosedCurve2D) (s : ℝ) : Plane := (Γ.T₁ s, Γ.T₂ s)
private def normal (Γ : ClosedCurve2D) (s : ℝ) : Plane := turned (tangent Γ s)

private theorem tube_dr (Γ : ClosedCurve2D) (s r : ℝ) :
    HasDerivAt (tubularMap Γ s) (normal Γ s) r :=
  (tubularMap_dr Γ s r).1.prodMk (tubularMap_dr Γ s r).2

private theorem tube_ds (Γ : ClosedCurve2D) (s r : ℝ) :
    HasDerivAt (fun z => tubularMap Γ z r) (tubularJacobian Γ s r • tangent Γ s) s :=
  (tubularMap_ds Γ s r).1.prodMk (tubularMap_ds Γ s r).2

private theorem tube_dds (Γ : ClosedCurve2D) {s k' : ℝ} (r : ℝ)
    (hk : HasDerivAt Γ.κ k' s) :
    HasDerivAt (fun z => tubularJacobian Γ z r • tangent Γ z)
      ((-r * k') • tangent Γ s + (tubularJacobian Γ s r * Γ.κ s) • normal Γ s) s := by
  have ht : HasDerivAt (tangent Γ) (Γ.κ s • normal Γ s) s :=
    (Γ.dT₁ s).prodMk (Γ.dT₂ s)
  have hj : HasDerivAt (fun z => tubularJacobian Γ z r) (-r * k') s :=
    ((hk.mul_const r).const_sub 1).congr_deriv (by ring)
  apply (hj.smul ht).congr_deriv
  rw [smul_smul, add_comm]

def tubularPullback (Γ : ClosedCurve2D) (u : Plane → ℝ) (s r : ℝ) : ℝ := u (tubularMap Γ s r)

theorem tubularPullback_hasDerivAt_r {Γ : ClosedCurve2D} {u : Plane → ℝ} {s r : ℝ}
    (hu : DifferentiableAt ℝ u (tubularMap Γ s r)) :
    HasDerivAt (tubularPullback Γ u s) (planeDot (planeGrad u (tubularMap Γ s r)) (Γ.N₁ s, Γ.N₂ s)) r :=
  path_first (γ := tubularMap Γ s) hu (tube_dr Γ s r)

theorem tubularPullback_hasDerivAt_s {Γ : ClosedCurve2D} {u : Plane → ℝ} {s r : ℝ}
    (hu : DifferentiableAt ℝ u (tubularMap Γ s r)) :
    HasDerivAt (fun z => tubularPullback Γ u z r)
      (tubularJacobian Γ s r * planeDot (planeGrad u (tubularMap Γ s r)) (Γ.T₁ s, Γ.T₂ s)) s :=
  (path_first (γ := fun z => tubularMap Γ z r) hu (tube_ds Γ s r)).congr_deriv (dot_scale _ _ _)

theorem tubularPullback_hasDerivAt_rr {Γ : ClosedCurve2D} {u : Plane → ℝ} {s r : ℝ}
    (hu : ContDiffAt ℝ 2 u (tubularMap Γ s r)) :
    HasDerivAt (deriv (tubularPullback Γ u s))
      (planeHessian u (tubularMap Γ s r) (Γ.N₁ s, Γ.N₂ s) (Γ.N₁ s, Γ.N₂ s)) r := by
  change HasDerivAt (deriv (fun z => u (tubularMap Γ s z))) _ r
  simpa only [normal, tangent, turned, ClosedCurve2D.N₁, ClosedCurve2D.N₂,
    planeDot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] using
    path_second (γ := tubularMap Γ s) hu (tube_dr Γ s) (hasDerivAt_const r (normal Γ s))

theorem tubularPullback_hasDerivAt_ss {Γ : ClosedCurve2D} {u : Plane → ℝ} {s r k' : ℝ}
    (hk : HasDerivAt Γ.κ k' s) (hu : ContDiffAt ℝ 2 u (tubularMap Γ s r)) :
    HasDerivAt (deriv (fun z => tubularPullback Γ u z r))
      (tubularJacobian Γ s r ^ 2 * planeHessian u (tubularMap Γ s r) (Γ.T₁ s, Γ.T₂ s) (Γ.T₁ s, Γ.T₂ s) -
        r * k' * planeDot (planeGrad u (tubularMap Γ s r)) (Γ.T₁ s, Γ.T₂ s) +
        tubularJacobian Γ s r * Γ.κ s * planeDot (planeGrad u (tubularMap Γ s r)) (Γ.N₁ s, Γ.N₂ s)) s := by
  apply (path_second (γ := fun z => tubularMap Γ z r) hu (fun z => tube_ds Γ z r)
    (tube_dds Γ r hk)).congr_deriv
  rw [hessian_scale, dot_add, dot_scale, dot_scale]
  simp only [normal, turned, tangent, ClosedCurve2D.N₁, ClosedCurve2D.N₂]
  ring

theorem tubularPullback_advection_eq {Γ : ClosedCurve2D} {u : Plane → ℝ} {s r : ℝ} (b : Plane)
    (hJ : tubularJacobian Γ s r ≠ 0) (hu : DifferentiableAt ℝ u (tubularMap Γ s r)) :
    planeDot b (planeGrad u (tubularMap Γ s r)) =
      planeDot b (Γ.N₁ s, Γ.N₂ s) * deriv (tubularPullback Γ u s) r +
      (planeDot b (Γ.T₁ s, Γ.T₂ s) / tubularJacobian Γ s r) * deriv (fun z => tubularPullback Γ u z r) s := by
  rw [(tubularPullback_hasDerivAt_r hu).deriv, (tubularPullback_hasDerivAt_s hu).deriv,
    dot_frame _ _ (tangent Γ s) (Γ.unitT s)]
  field_simp
  simp only [turned, tangent, ClosedCurve2D.N₁, ClosedCurve2D.N₂]
  ring

theorem tubularPullback_grad_sq_eq {Γ : ClosedCurve2D} {u : Plane → ℝ} {s r : ℝ}
    (hJ : tubularJacobian Γ s r ≠ 0) (hu : DifferentiableAt ℝ u (tubularMap Γ s r)) :
    planeDot (planeGrad u (tubularMap Γ s r)) (planeGrad u (tubularMap Γ s r)) =
      deriv (tubularPullback Γ u s) r ^ 2 +
        (tubularJacobian Γ s r)⁻¹ ^ 2 * deriv (fun z => tubularPullback Γ u z r) s ^ 2 := by
  rw [dot_frame _ _ (tangent Γ s) (Γ.unitT s), (tubularPullback_hasDerivAt_r hu).deriv,
    (tubularPullback_hasDerivAt_s hu).deriv]
  field_simp
  unfold tangent turned ClosedCurve2D.N₁ ClosedCurve2D.N₂
  ring

theorem tubularPullback_laplacian_eq {Γ : ClosedCurve2D} {u : Plane → ℝ} {s r k' : ℝ}
    (hJ : tubularJacobian Γ s r ≠ 0) (hk : HasDerivAt Γ.κ k' s)
    (hu : ContDiffAt ℝ 2 u (tubularMap Γ s r)) :
    planeLaplacian u (tubularMap Γ s r) =
      deriv (deriv (tubularPullback Γ u s)) r - (Γ.κ s / tubularJacobian Γ s r) *
        deriv (tubularPullback Γ u s) r +
      (tubularJacobian Γ s r)⁻¹ ^ 2 * deriv (deriv (fun z => tubularPullback Γ u z r)) s +
      (r * k' / tubularJacobian Γ s r ^ 3) * deriv (fun z => tubularPullback Γ u z r) s := by
  have hd := hu.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  rw [← hessian_frame u _ (tangent Γ s) (Γ.unitT s), (tubularPullback_hasDerivAt_rr hu).deriv,
    (tubularPullback_hasDerivAt_ss hk hu).deriv, (tubularPullback_hasDerivAt_r hd).deriv,
    (tubularPullback_hasDerivAt_s hd).deriv]
  field_simp
  unfold tangent turned ClosedCurve2D.N₁ ClosedCurve2D.N₂
  ring

def effectiveNormalAdvection (Γ : ClosedCurve2D) (b₁ b₂ s : ℝ) : ℝ :=
  b₁ * Γ.N₁ s + b₂ * Γ.N₂ s

/-- Independent differentiable extensions for the two physical sides; the traces need not agree. -/
theorem tubularPullback_fluxJump_eq {Γ : ClosedCurve2D} {um up : Plane → ℝ} {s : ℝ}
    (hm : DifferentiableAt ℝ um (tubularMap Γ s 0))
    (hp : DifferentiableAt ℝ up (tubularMap Γ s 0)) (Dm Dp : ℝ → ℝ) :
    fluxJump Dm Dp (fun z => deriv (tubularPullback Γ um z) 0)
        (fun z => deriv (tubularPullback Γ up z) 0) s =
      fluxJump Dm Dp (fun z => planeDot (planeGrad um (tubularMap Γ z 0)) (Γ.N₁ z, Γ.N₂ z))
        (fun z => planeDot (planeGrad up (tubularMap Γ z 0)) (Γ.N₁ z, Γ.N₂ z)) s := by
  dsimp only [fluxJump]
  rw [(tubularPullback_hasDerivAt_r hm).deriv, (tubularPullback_hasDerivAt_r hp).deriv]

/-- The frozen circle uses clockwise arclength and the outward normal. Reflecting both
coordinate parameters recovers the counterclockwise, inward convention. -/
theorem circleCurve_tubularMap_reflected (R : ℝ) (hR : 0 < R) (s r : ℝ) :
    tubularMap (circleCurve R hR) (-s) (-r) = polarMap (R - r) (s / R) := by
  rw [circleCurve_tubularMap, neg_div, neg_neg, ← sub_eq_add_neg]

private theorem circle_jacobian (R : ℝ) (hR : 0 < R) (s r : ℝ) :
    tubularJacobian (circleCurve R hR) s r = (R + r) / R := by
  change 1 - (-1 / R) * r = _
  field_simp [hR.ne']
  ring

/-- The polar expression and the outward tubular expression agree at every nonsingular
point. For the inward convention apply this with `(-s,-r)` and use the reflected map. -/
theorem circleCurve_tubular_laplacian_eq_polar (R : ℝ) (hR : 0 < R) {s r : ℝ} {u : Plane → ℝ}
    (hr : R + r ≠ 0) (hu : ContDiffAt ℝ 2 u (tubularMap (circleCurve R hR) s r)) :
    deriv (deriv (tubularPullback (circleCurve R hR) u s)) r +
      (R + r)⁻¹ * deriv (tubularPullback (circleCurve R hR) u s) r +
      (R / (R + r)) ^ 2 * deriv (deriv (fun z => tubularPullback (circleCurve R hR) u z r)) s =
    deriv (deriv (fun z => polarPullback u z (-(s / R)))) (R + r) +
      (R + r)⁻¹ * deriv (fun z => polarPullback u z (-(s / R))) (R + r) +
      (R + r)⁻¹ ^ 2 * deriv (deriv (polarPullback u (R + r))) (-(s / R)) := by
  have hk : HasDerivAt (circleCurve R hR).κ 0 s := hasDerivAt_const s (-1 / R)
  have hj : tubularJacobian (circleCurve R hR) s r ≠ 0 := by
    rw [circle_jacobian]; exact div_ne_zero hr hR.ne'
  have h := tubularPullback_laplacian_eq hj hk hu
  rw [circle_jacobian, inv_div] at h
  have he : -(circleCurve R hR).κ s / ((R + r) / R) = (R + r)⁻¹ := by
    change -(-1 / R) / ((R + r) / R) = _
    field_simp [hR.ne', hr]
  rw [circleCurve_tubularMap] at hu h
  rw [← polarPullback_laplacian_eq hr hu, h, ← he]
  ring

/-- Reversing arclength reverses the signed normal and curvature. -/
def ClosedCurve2D.reverse (Γ : ClosedCurve2D) : ClosedCurve2D where
  L := Γ.L
  hL := Γ.hL
  γ₁ s := Γ.γ₁ (-s)
  γ₂ s := Γ.γ₂ (-s)
  periodic₁ s := by dsimp only; rw [neg_add, ← sub_eq_add_neg, Γ.periodic₁.sub_eq]
  periodic₂ s := by dsimp only; rw [neg_add, ← sub_eq_add_neg, Γ.periodic₂.sub_eq]
  T₁ s := -Γ.T₁ (-s)
  T₂ s := -Γ.T₂ (-s)
  dγ₁ s := ((Γ.dγ₁ (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by rw [mul_neg_one])
  dγ₂ s := ((Γ.dγ₂ (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by rw [mul_neg_one])
  unitT s := by simpa only [neg_sq] using Γ.unitT (-s)
  κ s := -Γ.κ (-s)
  continuousκ := (Γ.continuousκ.comp continuous_neg).neg
  dT₁ s := (((Γ.dT₁ (-s)).comp s (hasDerivAt_id s).neg).neg).congr_deriv (by ring)
  dT₂ s := (((Γ.dT₂ (-s)).comp s (hasDerivAt_id s).neg).neg).congr_deriv (by ring)
  r0 := Γ.r0
  hr0 := Γ.hr0
  c0 := Γ.c0
  hc0 := Γ.hc0
  jacobianBound s r hr := by
    have H := Γ.jacobianBound (-s) (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [mul_neg] at H
    rwa [neg_mul]

theorem tubularMap_reverse (Γ : ClosedCurve2D) (s r : ℝ) :
    tubularMap Γ.reverse s r = tubularMap Γ (-s) (-r) := by
  apply Prod.ext <;> simp only [tubularMap, ClosedCurve2D.reverse, ClosedCurve2D.N₁, ClosedCurve2D.N₂] <;> ring

/-- Counterclockwise circle with the inward shared normal, hence `ρ = R - r`. -/
theorem circleCurve_reverse_tubular_laplacian_eq_polar (R : ℝ) (hR : 0 < R) {s r : ℝ}
    {u : Plane → ℝ} (hr : R - r ≠ 0)
    (hu : ContDiffAt ℝ 2 u (tubularMap (circleCurve R hR).reverse s r)) :
    deriv (deriv (tubularPullback (circleCurve R hR).reverse u s)) r -
      (R - r)⁻¹ * deriv (tubularPullback (circleCurve R hR).reverse u s) r +
      (R / (R - r)) ^ 2 * deriv (deriv (fun z => tubularPullback (circleCurve R hR).reverse u z r)) s =
    deriv (deriv (fun z => polarPullback u z (s / R))) (R - r) +
      (R - r)⁻¹ * deriv (fun z => polarPullback u z (s / R)) (R - r) +
      (R - r)⁻¹ ^ 2 * deriv (deriv (polarPullback u (R - r))) (s / R) := by
  have hk : HasDerivAt (circleCurve R hR).reverse.κ 0 s := hasDerivAt_const s (-(-1 / R))
  have hj : tubularJacobian (circleCurve R hR).reverse s r = (R - r) / R := by
    change 1 - (-(-1 / R)) * r = _
    field_simp [hR.ne']
  have he : (circleCurve R hR).reverse.κ s / ((R - r) / R) = (R - r)⁻¹ := by
    change -(-1 / R) / ((R - r) / R) = _
    field_simp [hR.ne', hr]
  have h := tubularPullback_laplacian_eq (hj ▸ div_ne_zero hr hR.ne') hk hu
  rw [hj, inv_div, he, tubularMap_reverse, circleCurve_tubularMap_reflected] at h
  rw [tubularMap_reverse, circleCurve_tubularMap_reflected] at hu
  rw [← polarPullback_laplacian_eq hr hu, h]
  ring

/-- Isotropic, non-divergence-form Cartesian operator data. -/
structure CartesianEllipticData2D where
  ν : ℝ
  hν : 0 < ν
  drift : Plane → Plane
  reaction : Plane → ℝ → ℝ
  source : Plane → ℝ

def CartesianEllipticData2D.residual (C : CartesianEllipticData2D) (u : Plane → ℝ) (p : Plane) : ℝ :=
  -C.ν * planeLaplacian u p + planeDot (C.drift p) (planeGrad u p) + C.reaction p (u p) - C.source p

def annulusPolarEllipticProblem (A : Annulus2D) (C : CartesianEllipticData2D) :
    Elliptic2DProblem A.toStrip.interior where
  a11 _ _ := C.ν
  a22 r _ := C.ν * r⁻¹ ^ 2
  b1 r θ := planeDot (C.drift (polarMap r θ)) (radial θ) - C.ν / r
  b2 r θ := planeDot (C.drift (polarMap r θ)) (turned (radial θ)) / r
  reaction r θ := C.reaction (polarMap r θ)
  source r θ := C.source (polarMap r θ)
  ha11_pos _ _ _ := C.hν
  ha22_pos _ _ hr := mul_pos C.hν (sq_pos_of_pos (inv_pos.mpr (A.hr1.trans hr.1.1)))

private theorem jet_derivs {Ω : Set Plane} (ho : IsOpen Ω) {u : ℝ → ℝ → ℝ}
    (J : InteriorJet2D Ω u) {x y : ℝ} (hp : (x,y) ∈ Ω) :
    J.ux x y = deriv (fun z => u z y) x ∧ J.uxx x y = deriv (deriv (fun z => u z y)) x ∧
    J.uy x y = deriv (u x) y ∧ J.uyy x y = deriv (deriv (u x)) y := by
  have hx : ∀ᶠ z in 𝓝 x, (z,y) ∈ Ω := ((continuous_id.prodMk continuous_const).continuousAt)
    (ho.mem_nhds hp)
  have hy : ∀ᶠ z in 𝓝 y, (x,z) ∈ Ω := ((continuous_const.prodMk continuous_id).continuousAt)
    (ho.mem_nhds hp)
  have ex : (fun z => J.ux z y) =ᶠ[𝓝 x] deriv (fun z => u z y) :=
    hx.mono fun z hz => (J.dx z y hz).deriv.symm
  have ey : J.uy x =ᶠ[𝓝 y] deriv (u x) := hy.mono fun z hz => (J.dy x z hz).deriv.symm
  exact ⟨(J.dx x y hp).deriv.symm, (J.dxx x y hp).deriv.symm.trans ex.deriv_eq,
    (J.dy x y hp).deriv.symm, (J.dyy x y hp).deriv.symm.trans ey.deriv_eq⟩

theorem annulusPolar_residual_eq (A : Annulus2D) (C : CartesianEllipticData2D) {u : Plane → ℝ}
    (U : StripEllipticJet2D A.toStrip (polarPullback u)) {r θ : ℝ} (hp : (r,θ) ∈ A.toStrip.interior)
    (hu : ContDiffAt ℝ 2 u (polarMap r θ)) :
    (annulusPolarEllipticProblem A C).residualOn U.toInteriorJet2D r θ = C.residual u (polarMap r θ) := by
  have hr : r ≠ 0 := (A.hr1.trans hp.1.1).ne'
  have hd := hu.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  obtain ⟨hx, hxx, hy, hyy⟩ := jet_derivs (isOpen_Ioo.prod isOpen_univ) U.toInteriorJet2D hp
  unfold Elliptic2DProblem.residualOn Elliptic2DProblem.ellipticResidual CartesianEllipticData2D.residual
  rw [hx, hxx, hy, hyy, polarPullback_laplacian_eq hr hu,
    dot_frame _ _ _ (radial_unit θ)]
  change -C.ν * _ - C.ν * r⁻¹ ^ 2 * _ + (planeDot _ (radial θ) - C.ν / r) * _ +
      (planeDot _ (turned (radial θ)) / r) * _ + C.reaction _ _ - C.source _ = _
  rw [show deriv (fun z => polarPullback u z θ) r = _ from
    (path_first (γ := fun z => polarMap z θ) hd (polar_dr r θ)).deriv,
    show deriv (polarPullback u r) θ = _ from (path_first hd (polar_dθ r θ)).deriv, dot_scale]
  unfold polarPullback
  field_simp
  ring

/-- Construct the operator on either open side of the tubular transmission strip. The
first coordinate is tangential and the second is in the shared normal direction. -/
def tubularEllipticProblem (Γ : ClosedCurve2D) (C : CartesianEllipticData2D) {Ω : Set Plane}
    (hΩ : Ω ⊆ Γ.minusInterior ∪ Γ.plusInterior) : Elliptic2DProblem Ω where
  a11 s r := C.ν * (tubularJacobian Γ s r)⁻¹ ^ 2
  a22 _ _ := C.ν
  b1 s r := planeDot (C.drift (tubularMap Γ s r)) (tangent Γ s) / tubularJacobian Γ s r -
    C.ν * (r * deriv Γ.κ s / tubularJacobian Γ s r ^ 3)
  b2 s r := effectiveNormalAdvection Γ (C.drift (tubularMap Γ s r)).1 (C.drift (tubularMap Γ s r)).2 s +
    C.ν * (Γ.κ s / tubularJacobian Γ s r)
  reaction s r := C.reaction (tubularMap Γ s r)
  source s r := C.source (tubularMap Γ s r)
  ha11_pos s r hr := by
    apply mul_pos C.hν (sq_pos_of_pos (inv_pos.mpr (tubularJacobian_pos Γ s r ?_)))
    rcases hΩ hr with hm | hp
    · exact ⟨hm.2.1.le, hm.2.2.le.trans Γ.hr0.le⟩
    · exact ⟨(neg_nonpos.mpr Γ.hr0.le).trans hp.2.1.le, hp.2.2.le⟩
  ha22_pos _ _ _ := C.hν

theorem tubular_residual_eq (Γ : ClosedCurve2D) (C : CartesianEllipticData2D) {Ω : Set Plane}
    (hΩ : Ω ⊆ Γ.minusInterior ∪ Γ.plusInterior) (ho : IsOpen Ω) {u : Plane → ℝ}
    (U : InteriorJet2D Ω (tubularPullback Γ u)) {s r k' : ℝ} (hp : (s,r) ∈ Ω)
    (hk : HasDerivAt Γ.κ k' s) (hu : ContDiffAt ℝ 2 u (tubularMap Γ s r)) :
    (tubularEllipticProblem Γ C hΩ).residualOn U s r = C.residual u (tubularMap Γ s r) := by
  have hr : r ∈ Γ.domR.closed := by
    rcases hΩ hp with hm | hp'
    · exact ⟨hm.2.1.le, hm.2.2.le.trans Γ.hr0.le⟩
    · exact ⟨(neg_nonpos.mpr Γ.hr0.le).trans hp'.2.1.le, hp'.2.2.le⟩
  have hj := (tubularJacobian_pos Γ s r hr).ne'
  obtain ⟨hx, hxx, hy, hyy⟩ := jet_derivs ho U hp
  unfold Elliptic2DProblem.residualOn Elliptic2DProblem.ellipticResidual CartesianEllipticData2D.residual
  rw [hx, hxx, hy, hyy, tubularPullback_laplacian_eq hj hk hu,
    tubularPullback_advection_eq _ hj (hu.differentiableAt (by norm_num))]
  dsimp only [tubularEllipticProblem, tubularPullback]
  rw [hk.deriv]
  simp only [effectiveNormalAdvection, tangent, planeDot]
  ring

private def replaceJetFunction {Ω : Set Plane} (ho : IsOpen Ω) {u v : ℝ → ℝ → ℝ}
    (U : InteriorJet2D Ω u) (he : EqOn (fun p : Plane => u p.1 p.2) (fun p : Plane => v p.1 p.2) Ω) :
    InteriorJet2D Ω v where
  ux := U.ux
  uxx := U.uxx
  uy := U.uy
  uyy := U.uyy
  dx x y h := by
    have H : ∀ᶠ z in 𝓝 x, (z,y) ∈ Ω := (continuous_id.prodMk continuous_const).continuousAt (ho.mem_nhds h)
    exact (U.dx x y h).congr_of_eventuallyEq (H.mono fun _ hz => (he hz).symm)
  dxx := U.dxx
  dy x y h := by
    have H : ∀ᶠ z in 𝓝 y, (x,z) ∈ Ω := (continuous_const.prodMk continuous_id).continuousAt (ho.mem_nhds h)
    exact (U.dy x y h).congr_of_eventuallyEq (H.mono fun _ hz => (he hz).symm)
  dyy := U.dyy

/-- The two Cartesian functions may differ off their respective open sides. The residuals
below are the actual slots of the two-region comparison engine. -/
theorem two_region_tubular_residual_eq {Γ : ClosedCurve2D} (Cm Cp : CartesianEllipticData2D)
    {u : ℝ → ℝ → ℝ} (U : TwoRegionTubularSpaceJet2D Γ u) {um up : Plane → ℝ}
    (em : EqOn (fun p : Plane => u p.1 p.2) (fun p => tubularPullback Γ um p.1 p.2) Γ.minusInterior)
    (ep : EqOn (fun p : Plane => u p.1 p.2) (fun p => tubularPullback Γ up p.1 p.2) Γ.plusInterior)
    {s k' : ℝ} (hk : HasDerivAt Γ.κ k' s) :
    (∀ r, (s,r) ∈ Γ.minusInterior → ContDiffAt ℝ 2 um (tubularMap Γ s r) →
      (tubularEllipticProblem Γ Cm subset_union_left).residualOn U.minus s r = Cm.residual um (tubularMap Γ s r)) ∧
    (∀ r, (s,r) ∈ Γ.plusInterior → ContDiffAt ℝ 2 up (tubularMap Γ s r) →
      (tubularEllipticProblem Γ Cp subset_union_right).residualOn U.plus s r = Cp.residual up (tubularMap Γ s r)) := by
  have hom : IsOpen Γ.minusInterior := isOpen_univ.prod isOpen_Ioo
  have hop : IsOpen Γ.plusInterior := isOpen_univ.prod isOpen_Ioo
  constructor
  · intro r hr hm
    have H := tubular_residual_eq Γ Cm subset_union_left hom (replaceJetFunction hom U.minus em) hr hk hm
    dsimp only [Elliptic2DProblem.residualOn, replaceJetFunction] at H
    rw [← show u s r = tubularPullback Γ um s r from em hr] at H
    exact H
  · intro r hr hp
    have H := tubular_residual_eq Γ Cp subset_union_right hop (replaceJetFunction hop U.plus ep) hr hk hp
    dsimp only [Elliptic2DProblem.residualOn, replaceJetFunction] at H
    rw [← show u s r = tubularPullback Γ up s r from ep hr] at H
    exact H

set_option maxHeartbeats 600000 in
/-- Transfer the actual one-sided jet traces without requiring extension agreement
on the other side of the interface. -/
theorem two_region_tubular_fluxJump_eq {Γ : ClosedCurve2D} {u : ℝ → ℝ → ℝ}
    (U : TwoRegionTubularSpaceJet2D Γ u) {um up : Plane → ℝ} {s : ℝ}
    (hm : DifferentiableAt ℝ um (tubularMap Γ s 0))
    (hp : DifferentiableAt ℝ up (tubularMap Γ s 0))
    (em : u s =ᶠ[𝓝[Iic 0] 0] tubularPullback Γ um s)
    (ep : u s =ᶠ[𝓝[Ici 0] 0] tubularPullback Γ up s) (Dm Dp : ℝ → ℝ) :
    fluxJump Dm Dp U.urMinus U.urPlus s =
      fluxJump Dm Dp (fun z => planeDot (planeGrad um (tubularMap Γ z 0)) (Γ.N₁ z, Γ.N₂ z))
        (fun z => planeDot (planeGrad up (tubularMap Γ z 0)) (Γ.N₁ z, Γ.N₂ z)) s := by
  have dm := (tubularPullback_hasDerivAt_r hm).hasDerivWithinAt (s := Iic 0)
  have dp := (tubularPullback_hasDerivAt_r hp).hasDerivWithinAt (s := Ici 0)
  have h₁ := UniqueDiffWithinAt.eq_deriv (Iic 0) (uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic)
    (U.dMinus s) (dm.congr_of_eventuallyEq_of_mem em self_mem_Iic)
  have h₂ := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici)
    (U.dPlus s) (dp.congr_of_eventuallyEq_of_mem ep self_mem_Ici)
  dsimp only [fluxJump]
  rw [h₁, h₂]


end
end M6a2D
