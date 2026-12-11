/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core

/-! # Scalar parabolic comparison and periodic Dirichlet analysis on an interval -/

namespace M7a1D

open Set Filter Function
open scoped Topology

noncomputable section

private theorem maxOn_left_deriv {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hm : IsMaxOn f (Icc a b) a) (hd : HasDerivWithinAt f d (Icc a b) a) : d ≤ 0 := by
  have hseg : segment ℝ a b ⊆ Icc a b := by rw [segment_eq_Icc hab.le]
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  change (b - a) * d ≤ 0 at h
  exact nonpos_of_mul_nonpos_right h (sub_pos.mpr hab)

private theorem maxOn_right_deriv {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hm : IsMaxOn f (Icc a b) b) (hd : HasDerivWithinAt f d (Icc a b) b) : 0 ≤ d := by
  have hseg : segment ℝ b a ⊆ Icc a b := by rw [segment_symm, segment_eq_Icc hab.le]
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  change (a - b) * d ≤ 0 at h
  by_contra! hneg
  exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (sub_neg.mpr hab) hneg)

private theorem SpaceJet2On.at_interior_max {D f} (J : SpaceJet2On D f)
    {x : ℝ} (hx : x ∈ D.interior) (hm : IsMaxOn f D.closed x) :
    J.fx x = 0 ∧ J.fxx x ≤ 0 := by
  have hloc : IsLocalMax f x := hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)
  have hdx : J.fx x = 0 := hloc.hasDerivAt_eq_zero (J.interior_deriv x hx).1
  refine ⟨hdx, ?_⟩
  by_contra! hpos
  have hsd := (J.interior_deriv x hx).2.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have hev : ∀ᶠ y in 𝓝[>] x, 0 < slope J.fx x y := hsd.eventually (Ioi_mem_nhds hpos)
  obtain ⟨b, hb, hsl⟩ := (nhdsGT_basis x).eventually_iff.mp hev
  obtain ⟨z, hxz, hz⟩ := exists_between (lt_min hb hx.2)
  have hzc := lt_min_iff.mp hz
  have hsub : Icc x z ⊆ D.closed := fun y hy => ⟨hx.1.le.trans hy.1, hy.2.trans hzc.2.le⟩
  have hsub' : Ioo x z ⊆ D.interior := fun y hy => ⟨hx.1.trans hy.1, hy.2.trans hzc.2⟩
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope f J.fx hxz
    (J.continuousOn.mono hsub) (fun y hy => (J.interior_deriv y (hsub' hy)).1)
  have hypos := hsl (show y ∈ Ioo x b from ⟨hy.1, hy.2.trans hzc.1⟩)
  rw [slope_def_field, hdx, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hy.1)] at hypos
  have hzle := hm (hsub (show z ∈ Icc x z from ⟨hxz.le, le_rfl⟩))
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hzle) (sub_nonneg.mpr hxz.le)))
    (he ▸ hypos)

/-- Pointwise order of the residual and both endpoint residuals. -/
structure PeriodicResidualLE {P : Parabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicPeriodicOn P.dom T u) (V : WeakParabolicPeriodicOn P.dom T v) : Prop where
  interior_le : ∀ x ∈ P.dom.interior, ∀ t,
    P.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) ≤
      P.stdResidual x t (v x t) (V.ut x t) (V.ux x t) (V.uxx x t)
  left_le : ∀ t, P.bcLeft.evalLeft (u P.dom.a t) (U.ux P.dom.a t) t ≤
    P.bcLeft.evalLeft (v P.dom.a t) (V.ux P.dom.a t) t
  right_le : ∀ t, P.bcRight.evalRight (u P.dom.b t) (U.ux P.dom.b t) t ≤
    P.bcRight.evalRight (v P.dom.b t) (V.ux P.dom.b t) t

private def subJet {D f g} (U : SpaceJet2On D f) (V : SpaceJet2On D g) :
    SpaceJet2On D (fun x => f x - g x) where
  fx x := U.fx x - V.fx x
  fxx x := U.fxx x - V.fxx x
  interior_deriv x hx :=
    ⟨(U.interior_deriv x hx).1.sub (V.interior_deriv x hx).1,
      (U.interior_deriv x hx).2.sub (V.interior_deriv x hx).2⟩
  left_deriv := U.left_deriv.sub V.left_deriv
  right_deriv := U.right_deriv.sub V.right_deriv

/-- A positive periodic maximum is impossible in the interior or at either strict Robin endpoint. -/
theorem parabolic_periodic_comparison {P : Parabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 < T) (U : WeakParabolicPeriodicOn P.dom T u) (V : WeakParabolicPeriodicOn P.dom T v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (horder : PeriodicResidualLE (P := P) U V)
    (hreact : ∀ x ∈ P.dom.interior, ∀ t, v x t < u x t →
      P.reaction x t (v x t) < P.reaction x t (u x t)) :
    ∀ x ∈ P.dom.closed, ∀ t, u x t ≤ v x t := by
  let w := fun p : ℝ × ℝ => u p.1 p.2 - v p.1 p.2
  let S := P.dom.closed ×ˢ Icc (0 : ℝ) T
  have hp : ∀ x ∈ P.dom.closed, Periodic (fun t => w (x, t)) T :=
    fun x hx t => congrArg₂ (· - ·) (U.periodic x hx t) (V.periodic x hx t)
  have hc : ContinuousOn w S := (U.continuous.sub V.continuous).mono (prod_mono_right (subset_univ _))
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS₀ : S.Nonempty := ⟨(P.dom.a, 0), ⟨⟨le_rfl, P.dom.hab.le⟩, le_rfl, hT.le⟩⟩
  obtain ⟨⟨x, t⟩, hxt, hmax⟩ := hS.exists_isMaxOn hS₀ hc
  have hmax' : ∀ y ∈ P.dom.closed, ∀ s, w (y, s) ≤ w (x, t) := by
    intro y hy s
    obtain ⟨s', hs', he⟩ := (hp y hy).exists_mem_Ico₀ hT s
    exact he.trans_le (hmax (show (y, s') ∈ S from ⟨hy, Ico_subset_Icc_self hs'⟩))
  have hx : x ∈ P.dom.closed := hxt.1
  let J := subJet (U.space t) (V.space t)
  have hmx : IsMaxOn (fun y => w (y, t)) P.dom.closed x := fun y hy => hmax' y hy t
  have hpos : ¬ 0 < w (x, t) := by
    intro hw
    rcases eq_or_lt_of_le hx.1 with hax | hax
    · subst x
      have hd := maxOn_left_deriv P.dom.hab hmx J.left_deriv
      have hB := horder.left_le t
      unfold BoundaryOp1D.evalLeft at hB
      change U.ux P.dom.a t - V.ux P.dom.a t ≤ 0 at hd
      change 0 < u P.dom.a t - v P.dom.a t at hw
      nlinarith [mul_pos hl.1 hw, mul_nonpos_of_nonneg_of_nonpos hl.2 hd]
    rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · subst x
      have hd := maxOn_right_deriv P.dom.hab hmx J.right_deriv
      have hB := horder.right_le t
      unfold BoundaryOp1D.evalRight at hB
      change 0 ≤ U.ux P.dom.b t - V.ux P.dom.b t at hd
      change 0 < u P.dom.b t - v P.dom.b t at hw
      nlinarith [mul_pos hr.1 hw, mul_nonneg hr.2 hd]
    have hi : x ∈ P.dom.interior := ⟨hax, hxb⟩
    have hd := J.at_interior_max hi hmx
    have hdx : U.ux x t - V.ux x t = 0 := hd.1
    have hdxx : U.uxx x t - V.uxx x t ≤ 0 := hd.2
    have hmt : IsMaxOn (fun s => w (x, s)) univ t := fun s _ => hmax' x hx s
    have hdt := (hmt.isLocalMax univ_mem).hasDerivAt_eq_zero ((U.time x hi t).sub (V.time x hi t))
    have hB := horder.interior_le x hi t
    unfold Parabolic1DProblem.stdResidual at hB
    have hR := hreact x hi t (sub_pos.mp hw)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos P.hnu.le hdxx, congrArg (P.drift x * ·) hdx]
  intro y hy s
  exact sub_nonpos.mp ((hmax' y hy s).trans (not_lt.mp hpos))

private theorem residual_order_of_solutions {P : Parabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    {U : WeakParabolicPeriodicOn P.dom T u} {V : WeakParabolicPeriodicOn P.dom T v}
    (hu : (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) = 0) ∧
      (∀ t, P.bcLeft.evalLeft (u P.dom.a t) (U.ux P.dom.a t) t = 0) ∧
      (∀ t, P.bcRight.evalRight (u P.dom.b t) (U.ux P.dom.b t) t = 0))
    (hv : (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (v x t) (V.ut x t) (V.ux x t) (V.uxx x t) = 0) ∧
      (∀ t, P.bcLeft.evalLeft (v P.dom.a t) (V.ux P.dom.a t) t = 0) ∧
      (∀ t, P.bcRight.evalRight (v P.dom.b t) (V.ux P.dom.b t) t = 0)) : PeriodicResidualLE (P := P) U V :=
  ⟨fun x hx t => (hu.1 x hx t).le.trans (hv.1 x hx t).ge,
    fun t => (hu.2.1 t).le.trans (hv.2.1 t).ge, fun t => (hu.2.2 t).le.trans (hv.2.2 t).ge⟩

/-- Two directional comparisons need reaction monotonicity only at actual crossings. -/
theorem parabolic_periodic_enclosure {P : Parabolic1DProblem} {T : ℝ} {lo u hi : ℝ → ℝ → ℝ}
    (hT : 0 < T) (L : WeakParabolicPeriodicOn P.dom T lo) (U : WeakParabolicPeriodicOn P.dom T u)
    (H : WeakParabolicPeriodicOn P.dom T hi)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hlo : PeriodicResidualLE (P := P) L U) (hhi : PeriodicResidualLE (P := P) U H)
    (hreactLo : ∀ x ∈ P.dom.interior, ∀ t, u x t < lo x t → P.reaction x t (u x t) < P.reaction x t (lo x t))
    (hreactHi : ∀ x ∈ P.dom.interior, ∀ t, hi x t < u x t → P.reaction x t (hi x t) < P.reaction x t (u x t)) :
    ∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ u x t ∧ u x t ≤ hi x t := by
  intro x hx t
  exact ⟨parabolic_periodic_comparison hT L U hl hr hlo hreactLo x hx t,
    parabolic_periodic_comparison hT U H hl hr hhi hreactHi x hx t⟩

theorem parabolic_periodic_uniqueness {P : Parabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hu : IsWeakPeriodicSolution P T u) (hv : IsWeakPeriodicSolution P T v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hUV : ∀ x ∈ P.dom.interior, ∀ t, v x t < u x t → P.reaction x t (v x t) < P.reaction x t (u x t))
    (hVU : ∀ x ∈ P.dom.interior, ∀ t, u x t < v x t → P.reaction x t (u x t) < P.reaction x t (v x t)) :
    ∀ x ∈ P.dom.closed, ∀ t, u x t = v x t := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨V, hV⟩ := hv
  intro x hx t
  exact le_antisymm
    (parabolic_periodic_comparison hT U V hl hr (residual_order_of_solutions hU hV) hUV x hx t)
    (parabolic_periodic_comparison hT V U hl hr (residual_order_of_solutions hV hU) hVU x hx t)

/-- The precise one-sided bound on the drift needed by the quadratic barrier. -/
def QuadraticBarrierDriftBound (P : Parabolic1DProblem) : Prop :=
  ∃ C : ℝ, ∀ x ∈ P.dom.interior, -P.drift x * (2 * x - P.dom.a - P.dom.b) ≤ C

theorem quadraticBarrierDriftBound_of_continuous {P : Parabolic1DProblem}
    (hc : ContinuousOn P.drift P.dom.closed) : QuadraticBarrierDriftBound P := by
  have hlin : Continuous (fun x : ℝ => 2 * x - P.dom.a - P.dom.b) := by fun_prop
  have h : ContinuousOn (fun x : ℝ => -P.drift x * (2 * x - P.dom.a - P.dom.b)) P.dom.closed :=
    hc.neg.mul hlin.continuousOn
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr P.dom.hab.le) h
  exact ⟨_, fun y hy => hm (Ioo_subset_Icc_self hy)⟩

structure WindowResidualLE {P : Parabolic1DProblem} {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn P.dom t0 t1 u) (V : WeakParabolicWindowOn P.dom t0 t1 v) : Prop where
  interior_le : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1),
    P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) ≤
      P.stdResidual x t (v x t) (V.ut x t) ((V.space t ht).fx x) ((V.space t ht).fxx x)
  left_le : ∀ t (ht : t ∈ Ioc t0 t1),
    P.bcLeft.evalLeft (u P.dom.a t) ((U.space t ht).fx P.dom.a) t ≤
      P.bcLeft.evalLeft (v P.dom.a t) ((V.space t ht).fx P.dom.a) t
  right_le : ∀ t (ht : t ∈ Ioc t0 t1),
    P.bcRight.evalRight (u P.dom.b t) ((U.space t ht).fx P.dom.b) t ≤
      P.bcRight.evalRight (v P.dom.b t) ((V.space t ht).fx P.dom.b) t

private theorem left_robin_exclusion {B : BoundaryOp1D} (hB : B.IsOutwardNonneg)
    {w wx : ℝ} (hw : 0 < w) (hwx : wx ≤ 0) : 0 ≤ B.alpha * w - B.beta * wx :=
  sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hB.2.1 hwx).trans (mul_nonneg hB.1 hw.le))

private theorem right_robin_exclusion {B : BoundaryOp1D} (hB : B.IsOutwardNonneg)
    {w wx : ℝ} (hw : 0 < w) (hwx : 0 ≤ wx) : 0 ≤ B.alpha * w + B.beta * wx :=
  add_nonneg (mul_nonneg hB.1 hw.le) (mul_nonneg hB.2.1 hwx)

private def parabola (D : Domain1D) (x : ℝ) : ℝ := (x - (D.a + D.b) / 2) ^ 2 + 1
private def parabola' (D : Domain1D) (x : ℝ) : ℝ := 2 * x - D.a - D.b

private theorem parabola_pos (D : Domain1D) (x : ℝ) : 0 < parabola D x := by
  unfold parabola
  positivity

private theorem parabola_deriv (D : Domain1D) (x : ℝ) :
    HasDerivAt (parabola D) (parabola' D x) x := by
  have h := (((hasDerivAt_id x).sub_const ((D.a + D.b) / 2)).pow 2).add_const 1
  have he : ((2 : ℕ) : ℝ) * (id x - (D.a + D.b) / 2) ^ (2 - 1 : ℕ) * 1 = parabola' D x := by
    simp only [id, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat, parabola']
    ring
  rwa [he] at h

private theorem parabola_deriv2 (D : Domain1D) (x : ℝ) : HasDerivAt (parabola' D) 2 x := by
  have h := ((((hasDerivAt_id x).const_mul 2).sub_const D.a).sub_const D.b)
  rwa [mul_one] at h

private theorem expRate_deriv (k t0 t : ℝ) :
    HasDerivAt (fun s => Real.exp (k * (s - t0))) (k * Real.exp (k * (t - t0))) t := by
  have h := (((hasDerivAt_id t).sub_const t0).const_mul k).exp
  rw [mul_one, mul_comm] at h
  exact h

private def barrierJet {D f} (F : SpaceJet2On D f) (e q M : ℝ) :
    SpaceJet2On D (fun x => e * f x - M - q * parabola D x) where
  fx x := e * F.fx x - q * parabola' D x
  fxx x := e * F.fxx x - q * 2
  interior_deriv x hx :=
    ⟨(((F.interior_deriv x hx).1.const_mul e).sub_const M).sub ((parabola_deriv D x).const_mul q),
      ((F.interior_deriv x hx).2.const_mul e).sub ((parabola_deriv2 D x).const_mul q)⟩
  left_deriv := ((F.left_deriv.const_mul e).sub_const M).sub
    (((parabola_deriv D D.a).const_mul q).hasDerivWithinAt)
  right_deriv := ((F.right_deriv.const_mul e).sub_const M).sub
    (((parabola_deriv D D.b).const_mul q).hasDerivWithinAt)

private theorem left_parabola_boundary {D : Domain1D} {B : BoundaryOp1D}
    (hB : B.IsOutwardNonneg) : 0 < B.alpha * parabola D D.a - B.beta * parabola' D D.a := by
  have hd : parabola' D D.a < 0 := by unfold parabola'; linarith [D.hab]
  have hp := parabola_pos D D.a
  rcases hB.1.eq_or_lt with he | hp'
  · have hb : 0 < B.beta := by linarith [hB.2.2]
    rw [← he, zero_mul, zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hb hd)
  · exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hB.2.1 hd.le).trans_lt (mul_pos hp' hp))

private theorem right_parabola_boundary {D : Domain1D} {B : BoundaryOp1D}
    (hB : B.IsOutwardNonneg) : 0 < B.alpha * parabola D D.b + B.beta * parabola' D D.b := by
  have hd : 0 < parabola' D D.b := by unfold parabola'; linarith [D.hab]
  have hp := parabola_pos D D.b
  rcases hB.1.eq_or_lt with he | hp'
  · have hb : 0 < B.beta := by linarith [hB.2.2]
    rw [← he, zero_mul, zero_add]
    exact mul_pos hb hd
  · exact add_pos_of_pos_of_nonneg (mul_pos hp' hp) (mul_nonneg hB.2.1 hd.le)

private theorem window_upper_bound {P : Parabolic1DProblem} {t0 t1 γ M : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn P.dom t0 t1 u) (V : WeakParabolicWindowOn P.dom t0 t1 v)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (hD : QuadraticBarrierDriftBound P) (ho : WindowResidualLE (P := P) U V)
    (hm : 0 ≤ M) (h0 : ∀ x ∈ P.dom.closed, u x t0 - v x t0 ≤ M)
    (hγ : ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc t0 t1, v x t < u x t →
      γ * (u x t - v x t) ≤ P.reaction x t (u x t) - P.reaction x t (v x t)) :
    ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1,
      Real.exp (γ * (t - t0)) * (u x t - v x t) ≤ M := by
  obtain ⟨C, hC⟩ := hD
  let K := max (2 * P.nu + C) 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hKC : 2 * P.nu + C < K := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  let e := fun t => Real.exp (γ * (t - t0))
  let S := P.dom.closed ×ˢ Icc t0 t1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hb : ∀ δ : ℝ, 0 < δ → ∀ p ∈ S,
      e p.2 * (u p.1 p.2 - v p.1 p.2) - M ≤ δ * Real.exp (K * (p.2 - t0)) * parabola P.dom p.1 := by
    intro δ hδ p hp
    let q := fun t => δ * Real.exp (K * (t - t0))
    have he (t : ℝ) : 0 < e t := Real.exp_pos _
    have hq (t : ℝ) : 0 < q t := mul_pos hδ (Real.exp_pos _)
    let w := fun p : ℝ × ℝ => e p.2 * (u p.1 p.2 - v p.1 p.2) - M - q p.2 * parabola P.dom p.1
    have hc : ContinuousOn w S := by
      refine (((?_ : Continuous (fun p : ℝ × ℝ => e p.2)).continuousOn.mul
        (U.continuous.sub V.continuous)).sub continuousOn_const).sub (?_ : Continuous _).continuousOn
      · dsimp [e]; fun_prop
      · dsimp [q, parabola]; fun_prop
    obtain ⟨⟨x, t⟩, hxt, hmax⟩ := hS.exists_isMaxOn ⟨p, hp⟩ hc
    have hle : w (x, t) ≤ 0 := by
      by_contra! hpos
      have hx : x ∈ P.dom.closed := hxt.1
      have ht : t ∈ Icc t0 t1 := hxt.2
      have ht' : t ∈ Ioc t0 t1 := by
        refine ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩
        intro eqt
        subst t
        have hin := h0 x hx
        have hpert := mul_pos (hq t0) (parabola_pos P.dom x)
        dsimp [w] at hpos
        have he0 : e t0 = 1 := by simp [e]
        linarith [show e t0 * (u x t0 - v x t0) ≤ M by rwa [he0, one_mul]]
      let F := subJet (U.space t ht') (V.space t ht')
      let J := barrierJet F (e t) (q t) M
      have hmx : IsMaxOn (fun y => w (y, t)) P.dom.closed x :=
        fun y hy => hmax (show (y, t) ∈ S from ⟨hy, ht⟩)
      rcases eq_or_lt_of_le hx.1 with hax | hax
      · subst x
        have hB := ho.left_le t ht'
        unfold BoundaryOp1D.evalLeft at hB
        have hbd : P.bcLeft.alpha * (u P.dom.a t - v P.dom.a t) -
            P.bcLeft.beta * F.fx P.dom.a ≤ 0 := by dsimp [F, subJet]; linarith
        have hex := left_robin_exclusion hl hpos (maxOn_left_deriv P.dom.hab hmx J.left_deriv)
        dsimp [w, J, barrierJet] at hex
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (he t).le hbd, mul_nonneg hl.1 hm,
          mul_pos (hq t) (left_parabola_boundary (D := P.dom) hl)]
      rcases eq_or_lt_of_le hx.2 with hxb | hxb
      · subst x
        have hB := ho.right_le t ht'
        unfold BoundaryOp1D.evalRight at hB
        have hbd : P.bcRight.alpha * (u P.dom.b t - v P.dom.b t) +
            P.bcRight.beta * F.fx P.dom.b ≤ 0 := by dsimp [F, subJet]; linarith
        have hex := right_robin_exclusion hr hpos (maxOn_right_deriv P.dom.hab hmx J.right_deriv)
        dsimp [w, J, barrierJet] at hex
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (he t).le hbd, mul_nonneg hr.1 hm,
          mul_pos (hq t) (right_parabola_boundary (D := P.dom) hr)]
      have hi : x ∈ P.dom.interior := ⟨hax, hxb⟩
      have hd := J.at_interior_max hi hmx
      have hmt : IsMaxOn (fun s => w (x, s)) (Icc t0 t) t := fun s hs =>
        hmax (show (x, s) ∈ S from ⟨hx, hs.1, hs.2.trans ht.2⟩)
      have hdt : HasDerivWithinAt (fun s => w (x, s))
          ((γ * e t * (u x t - v x t) + e t * (U.ut x t - V.ut x t)) -
            (K * q t) * parabola P.dom x) (Icc t0 t1) t := by
        have hq' := (expRate_deriv K t0 t).const_mul δ
        have heq : δ * (K * Real.exp (K * (t - t0))) = K * q t := by dsimp [q]; ring
        rw [heq] at hq'
        exact ((((expRate_deriv γ t0 t).hasDerivWithinAt.mul
          ((U.time x hi t ht').sub (V.time x hi t ht'))).sub_const M).sub
          (hq'.hasDerivWithinAt.mul_const (parabola P.dom x)))
      have htpos := maxOn_right_deriv ht'.1 hmt (hdt.mono (Icc_subset_Icc_right ht.2))
      have huw : v x t < u x t := by
        by_contra! hneg
        have hedge := mul_nonpos_of_nonneg_of_nonpos (he t).le (sub_nonpos.mpr hneg)
        have hpert := mul_pos (hq t) (parabola_pos P.dom x)
        dsimp [w] at hpos
        linarith
      have hR := hγ x hi t ht' huw
      have hlinear : γ * (u x t - v x t) + (U.ut x t - V.ut x t) - P.nu * F.fxx x +
          P.drift x * F.fx x ≤ 0 := by
        have hres := ho.interior_le x hi t ht'
        unfold Parabolic1DProblem.stdResidual at hres
        dsimp [F, subJet]
        linarith
      have hbpos : 0 < K * parabola P.dom x - P.nu * 2 + P.drift x * parabola' P.dom x := by
        have hc' := hC x hi
        change -P.drift x * parabola' P.dom x ≤ C at hc'
        have hsq : 0 ≤ K * (x - (P.dom.a + P.dom.b) / 2) ^ 2 := mul_nonneg hK.le (sq_nonneg _)
        unfold parabola
        linarith
      have hdx : e t * F.fx x - q t * parabola' P.dom x = 0 := hd.1
      have hdxx : e t * F.fxx x - q t * 2 ≤ 0 := hd.2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (he t).le hlinear,
        mul_pos (hq t) hbpos, mul_nonpos_of_nonneg_of_nonpos P.hnu.le hdxx,
        congrArg (P.drift x * ·) hdx]
    have hh := (hmax hp).trans hle
    dsimp [w, q] at hh
    linarith
  intro x hx t ht
  by_contra! hbad
  let d := e t * (u x t - v x t) - M
  let A := Real.exp (K * (t - t0)) * parabola P.dom x
  have hpos : 0 < d := sub_pos.mpr hbad
  have hA : 0 < A := mul_pos (Real.exp_pos _) (parabola_pos _ _)
  have hbar := hb (d / (2 * A)) (div_pos hpos (mul_pos (by norm_num) hA)) (x, t) ⟨hx, ht⟩
  change d ≤ d / (2 * A) * Real.exp (K * (t - t0)) * parabola P.dom x at hbar
  rw [mul_assoc] at hbar
  change d ≤ d / (2 * A) * A at hbar
  have hhalve : d / (2 * A) * A = d / 2 := by field_simp
  linarith

/-- Finite-window comparison for outward nonnegative boundary terms, including pure Neumann. -/
theorem parabolic_window_comparison {P : Parabolic1DProblem} {t0 t1 γ : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn P.dom t0 t1 u) (V : WeakParabolicWindowOn P.dom t0 t1 v)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (hD : QuadraticBarrierDriftBound P) (ho : WindowResidualLE (P := P) U V)
    (h0 : ∀ x ∈ P.dom.closed, u x t0 ≤ v x t0)
    (hγ : ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc t0 t1, v x t < u x t →
      γ * (u x t - v x t) ≤ P.reaction x t (u x t) - P.reaction x t (v x t)) :
    ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1, u x t ≤ v x t := by
  intro x hx t ht
  have h := window_upper_bound U V hl hr hD ho le_rfl (fun x hx => sub_nonpos.mpr (h0 x hx)) hγ x hx t ht
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _))

private theorem window_order_of_solutions {P : Parabolic1DProblem} {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ}
    {U : WeakParabolicWindowOn P.dom t0 t1 u} {V : WeakParabolicWindowOn P.dom t0 t1 v}
    (hu : (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1),
      P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0) ∧
      (∀ t (ht : t ∈ Ioc t0 t1), P.bcLeft.evalLeft (u P.dom.a t) ((U.space t ht).fx P.dom.a) t = 0) ∧
      (∀ t (ht : t ∈ Ioc t0 t1), P.bcRight.evalRight (u P.dom.b t) ((U.space t ht).fx P.dom.b) t = 0))
    (hv : (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1),
      P.stdResidual x t (v x t) (V.ut x t) ((V.space t ht).fx x) ((V.space t ht).fxx x) = 0) ∧
      (∀ t (ht : t ∈ Ioc t0 t1), P.bcLeft.evalLeft (v P.dom.a t) ((V.space t ht).fx P.dom.a) t = 0) ∧
      (∀ t (ht : t ∈ Ioc t0 t1), P.bcRight.evalRight (v P.dom.b t) ((V.space t ht).fx P.dom.b) t = 0)) :
    WindowResidualLE (P := P) U V :=
  ⟨fun x hx t ht => (hu.1 x hx t ht).le.trans (hv.1 x hx t ht).ge,
    fun t ht => (hu.2.1 t ht).le.trans (hv.2.1 t ht).ge, fun t ht => (hu.2.2 t ht).le.trans (hv.2.2 t ht).ge⟩

/-- Pointwise lower secant bound, tested only at the two values being compared. -/
def ReactionSecantOn (P : Parabolic1DProblem) (I : Set ℝ) (γ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ P.dom.interior, ∀ t ∈ I,
    (v x t < u x t → γ * (u x t - v x t) ≤ P.reaction x t (u x t) - P.reaction x t (v x t)) ∧
    (u x t < v x t → γ * (v x t - u x t) ≤ P.reaction x t (v x t) - P.reaction x t (u x t))

/-- No separate nonnegativity premise on `M`: the initial norm bound implies it. -/
theorem parabolic_window_exp_contraction {P : Parabolic1DProblem} {t0 t1 γ M : ℝ}
    {u v : ℝ → ℝ → ℝ} {u0 v0 : ℝ → ℝ}
    (U : IsWeakWindowSolution P t0 t1 u u0) (V : IsWeakWindowSolution P t0 t1 v v0)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg) (hD : QuadraticBarrierDriftBound P)
    (h0 : ∀ x ∈ P.dom.closed, |u0 x - v0 x| ≤ M)
    (hγ : ReactionSecantOn P (Ioc t0 t1) γ u v) :
    ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1,
      |u x t - v x t| ≤ M * Real.exp (-γ * (t - t0)) := by
  obtain ⟨Ju, hu0, hu⟩ := U
  obtain ⟨Jv, hv0, hv⟩ := V
  have ha : P.dom.a ∈ P.dom.closed := ⟨le_rfl, P.dom.hab.le⟩
  have hm := (abs_nonneg _).trans (h0 P.dom.a ha)
  have hini : ∀ x ∈ P.dom.closed, |u x t0 - v x t0| ≤ M := fun x hx => by
    simpa only [hu0 hx, hv0 hx] using h0 x hx
  intro x hx t ht
  have h1 := window_upper_bound Ju Jv hl hr hD (window_order_of_solutions hu hv) hm
    (fun x hx => (le_abs_self _).trans (hini x hx)) (fun x hx t ht' => (hγ x hx t ht').1) x hx t ht
  have h2 := window_upper_bound Jv Ju hl hr hD (window_order_of_solutions hv hu) hm
    (fun x hx => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hini x hx))
    (fun x hx t ht' => (hγ x hx t ht').2) x hx t ht
  have h3 : Real.exp (γ * (t - t0)) * |u x t - v x t| ≤ M := by
    rw [abs_eq_max_neg, mul_max_of_nonneg _ _ (Real.exp_pos _).le, max_le_iff]
    exact ⟨h1, by rwa [neg_sub]⟩
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])

/-- A common positive reaction rate gives the finite-window estimate and periodic uniqueness.
The drift bound is needed only for the finite-window estimate, not for uniqueness. -/
theorem parabolic_periodic_contraction_and_uniqueness {P : Parabolic1DProblem} {T γ : ℝ}
    {u v : ℝ → ℝ → ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hu : IsWeakPeriodicSolution P T u) (hv : IsWeakPeriodicSolution P T v)
    (hsec : ReactionSecantOn P univ γ u v) :
    (∀ {t0 t1 M : ℝ} {w z : ℝ → ℝ → ℝ} {w0 z0 : ℝ → ℝ},
      QuadraticBarrierDriftBound P → IsWeakWindowSolution P t0 t1 w w0 →
      IsWeakWindowSolution P t0 t1 z z0 → (∀ x ∈ P.dom.closed, |w0 x - z0 x| ≤ M) →
      ReactionSecantOn P (Ioc t0 t1) γ w z →
      ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1, |w x t - z x t| ≤ M * Real.exp (-γ * (t - t0))) ∧
    (∀ x ∈ P.dom.closed, ∀ t, u x t = v x t) := by
  refine ⟨?_, ?_⟩
  · intro t0 t1 M w z w0 z0 hd hw hz h0 hrate
    exact parabolic_window_exp_contraction hw hz ⟨hl.1.le, hl.2, add_pos_of_pos_of_nonneg hl.1 hl.2⟩
      ⟨hr.1.le, hr.2, add_pos_of_pos_of_nonneg hr.1 hr.2⟩ hd h0 hrate
  · apply parabolic_periodic_uniqueness hT hu hv hl hr
    · intro x hx t h
      exact sub_pos.mp ((mul_pos hγ (sub_pos.mpr h)).trans_le ((hsec x hx t trivial).1 h))
    · intro x hx t h
      exact sub_pos.mp ((mul_pos hγ (sub_pos.mpr h)).trans_le ((hsec x hx t trivial).2 h))

/-! ## Liouville transformation for the Dirichlet branch -/

/-- The antiderivative is normalized at the left endpoint. -/
def liouvillePotential (P : Parabolic1DProblem) (x : ℝ) : ℝ :=
  (2 * P.nu)⁻¹ * (∫ s in P.dom.a..x, P.drift s)

def liouvilleWeight (P : Parabolic1DProblem) (x : ℝ) : ℝ := Real.exp (liouvillePotential P x)

theorem liouvilleWeight_pos (P : Parabolic1DProblem) (x : ℝ) : 0 < liouvilleWeight P x :=
  Real.exp_pos _

theorem liouvilleWeight_left (P : Parabolic1DProblem) : liouvilleWeight P P.dom.a = 1 := by
  simp [liouvilleWeight, liouvillePotential]

def liouvilleSlope (P : Parabolic1DProblem) (x : ℝ) : ℝ := P.drift x / (2 * P.nu)

def liouvilleCorrection (P : Parabolic1DProblem) (x : ℝ) : ℝ :=
  P.drift x ^ 2 / (4 * P.nu) - deriv P.drift x / 2

theorem liouvillePotential_hasDerivAt {P : Parabolic1DProblem} (hb : Continuous P.drift) (x : ℝ) :
    HasDerivAt (liouvillePotential P) (liouvilleSlope P x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := P.dom.a)
    (hb.intervalIntegrable P.dom.a x) (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  rw [liouvilleSlope, div_eq_inv_mul]
  exact h.const_mul (2 * P.nu)⁻¹

theorem liouvilleWeight_hasDerivAt {P : Parabolic1DProblem} (hb : Continuous P.drift) (x : ℝ) :
    HasDerivAt (liouvilleWeight P) (liouvilleWeight P x * liouvilleSlope P x) x :=
  (liouvillePotential_hasDerivAt hb x).exp

theorem liouvilleWeight_second_hasDerivAt {P : Parabolic1DProblem} (hb : Differentiable ℝ P.drift) (x : ℝ) :
    HasDerivAt (fun y => liouvilleWeight P y * liouvilleSlope P y)
      (liouvilleWeight P x * (liouvilleSlope P x ^ 2 + deriv P.drift x / (2 * P.nu))) x := by
  have h := (liouvilleWeight_hasDerivAt hb.continuous x).mul ((hb x).hasDerivAt.div_const (2 * P.nu))
  have he : liouvilleWeight P x * liouvilleSlope P x * (P.drift x / (2 * P.nu)) +
      liouvilleWeight P x * (deriv P.drift x / (2 * P.nu)) =
      liouvilleWeight P x * (liouvilleSlope P x ^ 2 + deriv P.drift x / (2 * P.nu)) := by
    change liouvilleWeight P x * liouvilleSlope P x * liouvilleSlope P x + _ = _
    ring
  rwa [he] at h

def liouvilleReaction (P : Parabolic1DProblem) (x t v : ℝ) : ℝ :=
  liouvilleCorrection P x * v + P.reaction x t (liouvilleWeight P x * v) / liouvilleWeight P x

def liouvilleSource (P : Parabolic1DProblem) (x t : ℝ) : ℝ := P.source x t / liouvilleWeight P x

def Parabolic1DProblem.toLiouvilleDirichlet (P : Parabolic1DProblem) : Parabolic1DProblem :=
  { P with
    drift := fun _ => 0
    reaction := liouvilleReaction P
    source := liouvilleSource P
    bcLeft := BoundaryOp1D.dirichlet P.bcLeft.g
    bcRight := BoundaryOp1D.dirichlet (fun t => P.bcRight.g t / liouvilleWeight P P.dom.b) }

/-- Exact conjugacy with the first and second jets of multiplication by the weight. -/
theorem liouville_residual_eq (P : Parabolic1DProblem) (x t z zt zx zxx : ℝ) :
    let W := liouvilleWeight P x
    let c := liouvilleSlope P x
    P.stdResidual x t (W * z) (W * zt) (W * (zx + c * z))
        (W * (zxx + 2 * c * zx + (c ^ 2 + deriv P.drift x / (2 * P.nu)) * z)) =
      W * P.toLiouvilleDirichlet.stdResidual x t z zt zx zxx := by
  dsimp [Parabolic1DProblem.stdResidual, Parabolic1DProblem.toLiouvilleDirichlet,
    liouvilleReaction, liouvilleSource, liouvilleCorrection, liouvilleSlope]
  field_simp [P.hnu.ne', (liouvilleWeight_pos P x).ne']
  ring

theorem liouville_reaction_hasDerivAt {P : Parabolic1DProblem} {x t v d : ℝ}
    (h : HasDerivAt (P.reaction x t) d (liouvilleWeight P x * v)) :
    HasDerivAt (liouvilleReaction P x t) (liouvilleCorrection P x + d) v := by
  have hlin := (hasDerivAt_id v).const_mul (liouvilleCorrection P x)
  have hw := (hasDerivAt_id v).const_mul (liouvilleWeight P x)
  have h' := hlin.add ((h.comp v hw).div_const (liouvilleWeight P x))
  rw [mul_one, mul_one, mul_div_cancel_right₀ _ (liouvilleWeight_pos P x).ne'] at h'
  exact h'

/-- Dirichlet values are transported exactly by the positive weight. -/
theorem liouville_dirichlet_values (P : Parabolic1DProblem) (t l r : ℝ) :
    liouvilleWeight P P.dom.a * l - P.bcLeft.g t = l - P.toLiouvilleDirichlet.bcLeft.g t ∧
    liouvilleWeight P P.dom.b * r - P.bcRight.g t =
      liouvilleWeight P P.dom.b * (r - P.toLiouvilleDirichlet.bcRight.g t) := by
  constructor
  · simp [Parabolic1DProblem.toLiouvilleDirichlet, BoundaryOp1D.dirichlet, liouvilleWeight_left]
  · dsimp [Parabolic1DProblem.toLiouvilleDirichlet, BoundaryOp1D.dirichlet]
    field_simp [(liouvilleWeight_pos P P.dom.b).ne']

theorem liouville_order_iff (P : Parabolic1DProblem) (x l r : ℝ) :
    liouvilleWeight P x * l ≤ liouvilleWeight P x * r ↔ l ≤ r :=
  mul_le_mul_iff_right₀ (liouvilleWeight_pos P x)

/-! ## Polynomial Dirichlet lift and endpoint compatibility -/

private def liftCoordinate (D : Domain1D) (x : ℝ) : ℝ := (x - D.a) / D.length

private theorem liftCoordinate_left (D : Domain1D) : liftCoordinate D D.a = 0 := by
  simp [liftCoordinate]

private theorem liftCoordinate_right (D : Domain1D) : liftCoordinate D D.b = 1 :=
  div_self D.length_pos.ne'

private theorem liftCoordinate_deriv (D : Domain1D) (x : ℝ) :
    HasDerivAt (liftCoordinate D) D.length⁻¹ x := by
  have h := ((hasDerivAt_id x).sub_const D.a).div_const D.length
  rw [one_div] at h
  exact h

/-- Cubic shape functions with independent second-derivative traces. -/
def liftShapeLeft (P : Parabolic1DProblem) (x : ℝ) : ℝ :=
  let s := liftCoordinate P.dom x
  (P.dom.length ^ 2 / (6 * P.nu)) * (2 * s - 3 * s ^ 2 + s ^ 3)

def liftShapeRight (P : Parabolic1DProblem) (x : ℝ) : ℝ :=
  let s := liftCoordinate P.dom x
  (P.dom.length ^ 2 / (6 * P.nu)) * (s - s ^ 3)

private def liftShapeLeft' (P : Parabolic1DProblem) (x : ℝ) : ℝ :=
  let s := liftCoordinate P.dom x
  (P.dom.length ^ 2 / (6 * P.nu)) * (2 - 6 * s + 3 * s ^ 2) * P.dom.length⁻¹

private def liftShapeRight' (P : Parabolic1DProblem) (x : ℝ) : ℝ :=
  let s := liftCoordinate P.dom x
  (P.dom.length ^ 2 / (6 * P.nu)) * (1 - 3 * s ^ 2) * P.dom.length⁻¹

private theorem liftShapeLeft_deriv (P : Parabolic1DProblem) (x : ℝ) :
    HasDerivAt (liftShapeLeft P) (liftShapeLeft' P x) x := by
  have hs := liftCoordinate_deriv P.dom x
  have h := (((hs.const_mul 2).sub ((hs.pow 2).const_mul 3)).add (hs.pow 3)).const_mul
    (P.dom.length ^ 2 / (6 * P.nu))
  convert h using 1
  · rfl
  · norm_num [liftShapeLeft']
    ring

private theorem liftShapeRight_deriv (P : Parabolic1DProblem) (x : ℝ) :
    HasDerivAt (liftShapeRight P) (liftShapeRight' P x) x := by
  have hs := liftCoordinate_deriv P.dom x
  have h := (hs.sub (hs.pow 3)).const_mul (P.dom.length ^ 2 / (6 * P.nu))
  convert h using 1
  · rfl
  · norm_num [liftShapeRight']
    ring

private theorem liftShapeLeft'' (P : Parabolic1DProblem) (x : ℝ) :
    HasDerivAt (liftShapeLeft' P) ((liftCoordinate P.dom x - 1) / P.nu) x := by
  have hs := liftCoordinate_deriv P.dom x
  have h := (((hs.const_mul 6).const_sub 2).add ((hs.pow 2).const_mul 3)).const_mul
    (P.dom.length ^ 2 / (6 * P.nu)) |>.mul_const P.dom.length⁻¹
  convert h using 1
  · rfl
  · norm_num
    field_simp [P.dom.length_pos.ne', P.hnu.ne']
    ring

private theorem liftShapeRight'' (P : Parabolic1DProblem) (x : ℝ) :
    HasDerivAt (liftShapeRight' P) (-liftCoordinate P.dom x / P.nu) x := by
  have hs := liftCoordinate_deriv P.dom x
  have h := (((hs.pow 2).const_mul 3).const_sub 1).const_mul
    (P.dom.length ^ 2 / (6 * P.nu)) |>.mul_const P.dom.length⁻¹
  convert h using 1
  · rfl
  · norm_num
    field_simp [P.dom.length_pos.ne', P.hnu.ne']
    ring

/-- The nonzero endpoint second derivatives are exactly `-1 / nu`. -/
theorem liftShape_endpoint_jets (P : Parabolic1DProblem) :
    liftShapeLeft P P.dom.a = 0 ∧ liftShapeLeft P P.dom.b = 0 ∧
    liftShapeRight P P.dom.a = 0 ∧ liftShapeRight P P.dom.b = 0 ∧
    -P.nu * deriv (deriv (liftShapeLeft P)) P.dom.a = 1 ∧
    deriv (deriv (liftShapeLeft P)) P.dom.b = 0 ∧
    deriv (deriv (liftShapeRight P)) P.dom.a = 0 ∧
    -P.nu * deriv (deriv (liftShapeRight P)) P.dom.b = 1 := by
  have hl : deriv (liftShapeLeft P) = liftShapeLeft' P := funext fun x => (liftShapeLeft_deriv P x).deriv
  have hr : deriv (liftShapeRight P) = liftShapeRight' P := funext fun x => (liftShapeRight_deriv P x).deriv
  rw [hl, hr, (liftShapeLeft'' P P.dom.a).deriv, (liftShapeLeft'' P P.dom.b).deriv,
    (liftShapeRight'' P P.dom.a).deriv, (liftShapeRight'' P P.dom.b).deriv]
  norm_num [liftShapeLeft, liftShapeRight, liftCoordinate_left, liftCoordinate_right, P.hnu.ne']
  field_simp [P.hnu.ne']

private def leftLiftDefect (P : Parabolic1DProblem) (t : ℝ) : ℝ :=
  P.source P.dom.a t - P.reaction P.dom.a t (P.bcLeft.g t) - deriv P.bcLeft.g t

private def rightLiftDefect (P : Parabolic1DProblem) (t : ℝ) : ℝ :=
  P.source P.dom.b t - P.reaction P.dom.b t (P.bcRight.g t) - deriv P.bcRight.g t

/-- The fixed lift is for the drift-free, possibly truncated Dirichlet equation. -/
def dirichletLift (P : Parabolic1DProblem) (x t : ℝ) : ℝ :=
  let s := liftCoordinate P.dom x
  (1 - s) * P.bcLeft.g t + s * P.bcRight.g t +
    leftLiftDefect P t * liftShapeLeft P x + rightLiftDefect P t * liftShapeRight P x

theorem dirichletLift_values (P : Parabolic1DProblem) (t : ℝ) :
    dirichletLift P P.dom.a t = P.bcLeft.g t ∧ dirichletLift P P.dom.b t = P.bcRight.g t := by
  obtain ⟨hl, hl', hr, hr', _⟩ := liftShape_endpoint_jets P
  simp [dirichletLift, liftCoordinate_left, liftCoordinate_right, hl, hl', hr, hr']

private theorem dirichletLift_second (P : Parabolic1DProblem) (x t : ℝ) :
    deriv (deriv (fun y => dirichletLift P y t)) x =
      leftLiftDefect P t * ((liftCoordinate P.dom x - 1) / P.nu) +
      rightLiftDefect P t * (-liftCoordinate P.dom x / P.nu) := by
  have h1 (y : ℝ) := (((liftCoordinate_deriv P.dom y).const_sub 1).mul_const (P.bcLeft.g t)).add
    ((liftCoordinate_deriv P.dom y).mul_const (P.bcRight.g t)) |>.add
      ((liftShapeLeft_deriv P y).const_mul (leftLiftDefect P t)) |>.add
        ((liftShapeRight_deriv P y).const_mul (rightLiftDefect P t))
  let c := -P.dom.length⁻¹ * P.bcLeft.g t + P.dom.length⁻¹ * P.bcRight.g t
  have hEq : deriv (fun y => dirichletLift P y t) =
      fun y => c + leftLiftDefect P t * liftShapeLeft' P y + rightLiftDefect P t * liftShapeRight' P y :=
    funext fun y => (h1 y).deriv
  rw [hEq]
  have h2 := (((liftShapeLeft'' P x).const_mul (leftLiftDefect P t)).const_add c).add
    ((liftShapeRight'' P x).const_mul (rightLiftDefect P t))
  have h2' : HasDerivAt (fun y => c + leftLiftDefect P t * liftShapeLeft' P y + rightLiftDefect P t * liftShapeRight' P y)
      (leftLiftDefect P t * ((liftCoordinate P.dom x - 1) / P.nu) +
        rightLiftDefect P t * (-liftCoordinate P.dom x / P.nu)) x := by
    convert h2 using 1
  exact h2'.deriv

/-- Nonlinear forcing after shifting by the lift and adding a linear damping term. -/
def dirichletShiftedForcing (P : Parabolic1DProblem) (Λ x t z : ℝ) : ℝ :=
  Λ * z + P.source x t - P.reaction x t (dirichletLift P x t + z) -
    (deriv (dirichletLift P x) t - P.nu * deriv (deriv (fun y => dirichletLift P y t)) x)

theorem dirichletShiftedForcing_endpoint_zero (P : Parabolic1DProblem) (Λ t : ℝ) :
    dirichletShiftedForcing P Λ P.dom.a t 0 = 0 ∧ dirichletShiftedForcing P Λ P.dom.b t 0 = 0 := by
  have hL : dirichletLift P P.dom.a = P.bcLeft.g := funext fun t => (dirichletLift_values P t).1
  have hR : dirichletLift P P.dom.b = P.bcRight.g := funext fun t => (dirichletLift_values P t).2
  simp only [dirichletShiftedForcing, hL, hR, mul_zero, zero_add, add_zero,
    dirichletLift_second, liftCoordinate_left, liftCoordinate_right, zero_sub, neg_zero,
    zero_div, leftLiftDefect, rightLiftDefect]
  constructor <;> field_simp [P.hnu.ne'] <;> ring

/-! ## Saturation preserving the coercive first derivative -/

private def splice (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ c then f x else g x

private theorem splice_hasDerivAt {c x : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (he : f c = g c) (hd : f' c = g' c) : HasDerivAt (splice c f g) (splice c f' g' x) x := by
  rcases lt_trichotomy x c with h | heq | h
  · rw [splice, ite_eq_left h.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact ite_eq_left (show y ≤ c from (mem_Iio.mp hy).le)
  · subst x
    have hl : HasDerivWithinAt (splice c f g) (f' c) (Iic c) c :=
      (hf c).hasDerivWithinAt.congr_of_mem (fun y hy => ite_eq_left (show y ≤ c from hy)) (by simp)
    have hr : HasDerivWithinAt (splice c f g) (g' c) (Ici c) c :=
      (hg c).hasDerivWithinAt.congr_of_mem (fun y hy => by
        rcases (show c ≤ y from hy).eq_or_lt with rfl | h
        · simpa only [splice, ite_eq_left le_rfl] using he
        · exact ite_eq_right h.not_ge) (by simp)
    rw [← hd] at hr
    rw [splice, ite_eq_left le_rfl]
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [splice, ite_eq_right h.not_ge]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact ite_eq_right (mem_Ioi.mp hy).not_ge

private def satPoly : ℕ → ℝ → ℝ
  | 0 => fun s => s - 7*s^5 + 14*s^6 - 10*s^7 + (5/2)*s^8
  | 1 => fun s => 1 - 35*s^4 + 84*s^5 - 70*s^6 + 20*s^7
  | 2 => fun s => -140*s^3 + 420*s^4 - 420*s^5 + 140*s^6
  | 3 => fun s => -420*s^2 + 1680*s^3 - 2100*s^4 + 840*s^5
  | 4 => fun s => -840*s + 5040*s^2 - 8400*s^3 + 4200*s^4
  | _ => fun s => -840 + 10080*s - 25200*s^2 + 16800*s^3

private theorem satPoly_deriv {n : ℕ} (hn : n ≤ 4) (x : ℝ) :
    HasDerivAt (satPoly n) (satPoly (n + 1) x) x := by
  have hd : DifferentiableAt ℝ (satPoly n) x := by
    interval_cases n <;> (simp only [satPoly]; fun_prop)
  convert hd.hasDerivAt using 1
  interval_cases n <;>
    simp (disch := fun_prop) only [satPoly, deriv_fun_add, deriv_fun_sub, deriv_const_mul,
      deriv_pow_field, deriv_id'', deriv_const] <;> norm_num <;> ring

private def satRampJet (n : ℕ) : ℝ → ℝ :=
  splice 0 (match n with | 0 => id | 1 => fun _ => 1 | _ => fun _ => 0)
    (splice 1 (satPoly n) (fun _ => if n = 0 then 1 / 2 else 0))

private theorem satRampJet_deriv {n : ℕ} (hn : n < 4) (x : ℝ) :
    HasDerivAt (satRampJet n) (satRampJet (n + 1) x) x := by
  have hleft := satPoly_deriv (show n ≤ 4 by omega)
  have hg (x : ℝ) : HasDerivAt (splice 1 (satPoly n) (fun _ => if n = 0 then 1 / 2 else 0))
      (splice 1 (satPoly (n + 1)) (fun _ => if n + 1 = 0 then 1 / 2 else 0) x) x := by
    apply splice_hasDerivAt hleft
    · intro y
      simpa only [Nat.succ_ne_zero, ite_false] using hasDerivAt_const y (if n = 0 then 1 / 2 else (0 : ℝ))
    · interval_cases n <;> norm_num [satPoly]
    · interval_cases n <;> norm_num [satPoly]
  refine splice_hasDerivAt ?_ hg ?_ ?_
  · intro y
    interval_cases n <;> first | exact hasDerivAt_id y | exact hasDerivAt_const y _
  · interval_cases n <;> norm_num [splice, satPoly]
  · interval_cases n <;> norm_num [splice, satPoly]

private theorem satRampJet_contDiff {n j : ℕ} (h : n + j ≤ 4) : ContDiff ℝ j (satRampJet n) := by
  induction j generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    by_cases hn : n < 4
    · exact continuous_iff_continuousAt.mpr fun x => (satRampJet_deriv hn x).continuousAt
    have hn' : n = 4 := by omega
    subst n
    apply continuous_iff_continuousAt.mpr
    intro x
    unfold satRampJet
    have hp : Continuous (satPoly 4) :=
      continuous_iff_continuousAt.mpr fun y => (satPoly_deriv (by decide : 4 ≤ 4) y).continuousAt
    have hg : Continuous (splice 1 (satPoly 4) (fun _ => 0)) := by
      apply Continuous.piecewise (s := Iic (1 : ℝ)) _ hp continuous_const
      intro y hy
      rw [frontier_Iic, mem_singleton_iff] at hy
      subst y
      norm_num [satPoly]
    have hh : Continuous (splice 0 (fun _ => 0) (splice 1 (satPoly 4) (fun _ => 0))) := by
      apply Continuous.piecewise (s := Iic (0 : ℝ)) _ continuous_const hg
      intro y hy
      rw [frontier_Iic, mem_singleton_iff] at hy
      subst y
      norm_num [splice, satPoly]
    exact hh.continuousAt
  | succ j ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hh := fun x => satRampJet_deriv (n := n) (by omega) x
    refine ⟨fun x => (hh x).differentiableAt, by simp, ?_⟩
    rw [show deriv (satRampJet n) = satRampJet (n + 1) from funext fun x => (hh x).deriv]
    exact ih (by omega)

private theorem satRamp_deriv_bounds (x : ℝ) : 0 ≤ satRampJet 1 x ∧ satRampJet 1 x ≤ 1 := by
  by_cases hx : x ≤ 0
  · simp [satRampJet, splice, hx]
  by_cases hx' : x ≤ 1
  · have hm : AntitoneOn (satPoly 1) (Icc (0 : ℝ) 1) := by
      have hdiff : Differentiable ℝ (satPoly 1) := fun x => (satPoly_deriv (by decide : 1 ≤ 4) x).differentiableAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hdiff.continuous.continuousOn hdiff.differentiableOn ?_
      · intro y hy
        rw [interior_Icc] at hy
        rw [(satPoly_deriv (n := 1) (by decide) y).deriv]
        have h : satPoly 2 y = -140 * (y ^ 3 * (1 - y) ^ 3) := by simp only [satPoly]; ring
        rw [h]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (pow_nonneg hy.1.le _) (pow_nonneg (sub_nonneg.mpr hy.2.le) _))
    have h0 : satPoly 1 0 = 1 := by norm_num [satPoly]
    have h1 : satPoly 1 1 = 0 := by norm_num [satPoly]
    simp only [satRampJet, splice, ite_eq_right hx, ite_eq_left hx']
    exact ⟨h1 ▸ hm ⟨le_of_not_ge hx, hx'⟩ ⟨zero_le_one, le_rfl⟩ hx',
      h0 ▸ hm ⟨le_rfl, zero_le_one⟩ ⟨le_of_not_ge hx, hx'⟩ (le_of_not_ge hx)⟩
  · simp [satRampJet, splice, hx, hx']

private theorem satRamp_mono : Monotone (satRampJet 0) := by
  apply monotone_of_deriv_nonneg
  · exact fun x => (satRampJet_deriv (n := 0) (by decide) x).differentiableAt
  · intro x
    rw [(satRampJet_deriv (n := 0) (by decide) x).deriv]
    exact (satRamp_deriv_bounds x).1

private def upperSaturation (M x : ℝ) : ℝ := M + satRampJet 0 (x - M)

private theorem upperSaturation_eq {M x : ℝ} (h : x ≤ M) : upperSaturation M x = x := by
  simp [upperSaturation, satRampJet, splice, sub_nonpos.mpr h]

private theorem upperSaturation_bound (M x : ℝ) : upperSaturation M x ≤ M + 1 / 2 := by
  unfold upperSaturation
  by_cases h : x - M ≤ 1
  · have hm := satRamp_mono h
    have h1 : satRampJet 0 1 = 1 / 2 := by norm_num [satRampJet, splice, satPoly]
    rw [h1] at hm
    exact add_le_add_right hm M
  · simp [satRampJet, splice, h, show ¬ x - M ≤ 0 from fun e => h (e.trans zero_le_one)]

/-- Smooth symmetric saturation built from the degree-eight Hermite polynomial. -/
def hermiteSaturation (M x : ℝ) : ℝ := -upperSaturation M (-upperSaturation M x)

theorem hermiteSaturation_eq {M x : ℝ} (hx : x ∈ Icc (-M) M) : hermiteSaturation M x = x := by
  unfold hermiteSaturation
  rw [upperSaturation_eq hx.2, upperSaturation_eq (neg_le.mp hx.1), neg_neg]

theorem hermiteSaturation_bound {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |hermiteSaturation M x| ≤ M + 1 / 2 := by
  apply abs_le.mpr
  constructor
  · exact neg_le_neg (upperSaturation_bound M _)
  · by_cases hx : -upperSaturation M x ≤ M
    · unfold hermiteSaturation
      rw [upperSaturation_eq hx, neg_neg]
      exact upperSaturation_bound M x
    · have hm : M ≤ upperSaturation M (-upperSaturation M x) := by
        change M ≤ M + satRampJet 0 (-upperSaturation M x - M)
        have hs := satRamp_mono (show 0 ≤ -upperSaturation M x - M by linarith)
        have h0 : satRampJet 0 0 = 0 := by simp [satRampJet, splice]
        rw [h0] at hs
        linarith
      unfold hermiteSaturation
      linarith

private theorem upperSaturation_hasDerivAt (M x : ℝ) :
    HasDerivAt (upperSaturation M) (satRampJet 1 (x - M)) x := by
  have hd := ((satRampJet_deriv (n := 0) (by decide) (x - M)).comp x ((hasDerivAt_id x).sub_const M)).const_add M
  rw [mul_one] at hd
  exact hd

theorem hermiteSaturation_hasDerivAt (M x : ℝ) :
    ∃ d ∈ Icc (0 : ℝ) 1, HasDerivAt (hermiteSaturation M) d x := by
  let d1 := satRampJet 1 (x - M)
  let d2 := satRampJet 1 (-upperSaturation M x - M)
  have h1 : 0 ≤ d1 ∧ d1 ≤ 1 := satRamp_deriv_bounds _
  have h2 : 0 ≤ d2 ∧ d2 ≤ 1 := satRamp_deriv_bounds _
  refine ⟨d2 * d1, ⟨mul_nonneg h2.1 h1.1, ?_⟩, ?_⟩
  · nlinarith [mul_nonneg h2.1 (sub_nonneg.mpr h1.2)]
  · have hd := ((upperSaturation_hasDerivAt M (-upperSaturation M x)).comp x
      (upperSaturation_hasDerivAt M x).neg).neg
    rw [mul_neg, neg_neg] at hd
    exact hd

theorem hermiteSaturation_contDiff (M : ℝ) : ContDiff ℝ 4 (hermiteSaturation M) := by
  have hR : ContDiff ℝ 4 (satRampJet 0) := by exact_mod_cast satRampJet_contDiff (n := 0) (j := 4) (by decide)
  have h : ContDiff ℝ 4 (upperSaturation M) := by
    show ContDiff ℝ 4 (fun x => M + satRampJet 0 (x - M))
    exact contDiff_const.add (hR.comp (contDiff_id.sub contDiff_const))
  exact (h.comp h.neg).neg

/-- The linear correction preserves the positive slope beyond the sampling box. -/
def truncatedReaction (r : ℝ → ℝ → ℝ → ℝ) (r0 M x t v : ℝ) : ℝ :=
  r x t (hermiteSaturation M v) + r0 * (v - hermiteSaturation M v)

theorem truncatedReaction_eq (r : ℝ → ℝ → ℝ → ℝ) (r0 : ℝ) {M x t v : ℝ}
    (hv : v ∈ Icc (-M) M) : truncatedReaction r r0 M x t v = r x t v := by
  simp [truncatedReaction, hermiteSaturation_eq hv]

theorem truncatedReaction_hasDerivAt {r : ℝ → ℝ → ℝ → ℝ} {r0 R M x t : ℝ} (hM : 0 ≤ M)
    (hs : ∀ z ∈ Icc (-(M + 1 / 2)) (M + 1 / 2),
      ∃ d ∈ Icc r0 R, HasDerivAt (r x t) d z) (v : ℝ) :
    ∃ d ∈ Icc r0 R, HasDerivAt (truncatedReaction r r0 M x t) d v := by
  obtain ⟨a, ha, hda⟩ := hermiteSaturation_hasDerivAt M v
  obtain ⟨b, hb, hdb⟩ := hs _ (abs_le.mp (hermiteSaturation_bound hM v))
  refine ⟨b * a + r0 * (1 - a), ⟨?_, ?_⟩, (hdb.comp v hda).add (((hasDerivAt_id v).sub hda).const_mul r0)⟩
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2),
      mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (hb.1.trans hb.2))]

/-! ## Scalar time-periodic resolvent used by the sine modes -/

/-- Resolvent of `d/dt + μ`, written using a moving integration interval. -/
def periodicScalarResolvent (μ T : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-μ * t) * (∫ s in t-T..t, Real.exp (μ * s) * h s) / (1 - Real.exp (-μ * T))

/-- Equivalent fixed-interval kernel appearing in each Fourier sine mode. -/
theorem periodicScalarResolvent_eq (μ T : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    periodicScalarResolvent μ T h t =
      (∫ s in 0..T, Real.exp (-μ * s) * h (t - s)) / (1 - Real.exp (-μ * T)) := by
  let F : ℝ → ℝ := fun s => Real.exp (μ * s) * h s
  have he : (∫ s in (0 : ℝ)..T, F (t - s)) = ∫ s in t-T..t, F s := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  unfold periodicScalarResolvent
  change Real.exp (-μ * t) * (∫ s in t-T..t, F s) / _ = _
  rw [← he, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp [F]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem periodicScalarResolvent_periodic {h : ℝ → ℝ} {T : ℝ} (hp : Periodic h T) (μ : ℝ) :
    Periodic (periodicScalarResolvent μ T h) T := by
  intro t
  rw [periodicScalarResolvent_eq, periodicScalarResolvent_eq]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change Real.exp (-μ * s) * h (t + T - s) = Real.exp (-μ * s) * h (t - s)
  rw [show t + T - s = t - s + T by ring, hp]

theorem periodicScalarResolvent_hasDerivAt {μ T : ℝ} {h : ℝ → ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hc : Continuous h) (hp : Periodic h T) (t : ℝ) :
    HasDerivAt (periodicScalarResolvent μ T h) (h t - μ * periodicScalarResolvent μ T h t) t := by
  let F := fun s => Real.exp (μ * s) * h s
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hf (x : ℝ) : HasDerivAt (fun y => ∫ s in 0..y, F s) (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  have hh := (hf t).sub ((hf (t - T)).comp t ((hasDerivAt_id t).sub_const T))
  rw [mul_one] at hh
  have hsub : HasDerivAt (fun y => ∫ s in y-T..y, F s) (F t - F (t - T)) t := by
    refine hh.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change (∫ s in y-T..y, F s) = (∫ s in 0..y, F s) - (∫ s in 0..y-T, F s)
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF.intervalIntegrable (0 : ℝ) (y - T)) (hF.intervalIntegrable (y - T) y)
    linarith
  have he := ((hasDerivAt_id t).const_mul (-μ)).exp
  rw [mul_one] at he
  have H := (he.mul hsub).div_const (1 - Real.exp (-μ * T))
  have hnonzero : 1 - Real.exp (-μ * T) ≠ 0 := by
    have hl := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hμ) hT)
    linarith
  have hmul : Real.exp (-μ * t) * (F t - F (t - T)) =
      h t * (1 - Real.exp (-μ * T)) := by
    have ht : h (t - T) = h t := hp.sub_eq t
    dsimp [F]
    rw [ht, mul_sub, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    rw [show -μ * t + μ * t = 0 by ring, show -μ * t + μ * (t - T) = -μ * T by ring, Real.exp_zero]
    ring
  convert H using 1
  · rfl
  · change h t - μ * periodicScalarResolvent μ T h t =
        (Real.exp (-μ * t) * -μ * (∫ s in t-T..t, F s) + Real.exp (-μ * t) * (F t - F (t-T))) /
          (1 - Real.exp (-μ * T))
    rw [hmul]
    unfold periodicScalarResolvent
    change h t - μ * (Real.exp (-μ * t) * (∫ s in t-T..t, F s) / _) = _
    rw [add_div, mul_div_cancel_right₀ _ hnonzero]
    ring

/-- Frequency indexed by `k+1`, so the zero mode never enters the Dirichlet series. -/
def dirichletFrequency (D : Domain1D) (k : ℕ) : ℝ := (k + 1 : ℝ) * Real.pi / D.length

def dirichletSine (D : Domain1D) (k : ℕ) (x : ℝ) : ℝ := Real.sin (dirichletFrequency D k * (x - D.a))

def dirichletSineCoefficient (D : Domain1D) (h : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  2 / D.length * (∫ x in D.a..D.b, h x t * dirichletSine D k x)

def dirichletMode (P : Parabolic1DProblem) (Λ T : ℝ) (h : ℝ → ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  periodicScalarResolvent (P.nu * dirichletFrequency P.dom k ^ 2 + Λ) T
    (dirichletSineCoefficient P.dom h k)

theorem dirichletFrequency_pos (D : Domain1D) (k : ℕ) : 0 < dirichletFrequency D k :=
  div_pos (mul_pos (by positivity) Real.pi_pos) D.length_pos

theorem dirichletSine_endpoints (D : Domain1D) (k : ℕ) :
    dirichletSine D k D.a = 0 ∧ dirichletSine D k D.b = 0 := by
  have he : dirichletFrequency D k * (D.b - D.a) = (k + 1 : ℝ) * Real.pi :=
    div_mul_cancel₀ _ D.length_pos.ne'
  simp [dirichletSine, he, add_mul, Real.sin_add, Real.sin_nat_mul_pi]

private theorem sinMode_deriv (D : Domain1D) (k : ℕ) (x : ℝ) :
    HasDerivAt (dirichletSine D k)
      (Real.cos (dirichletFrequency D k * (x - D.a)) * dirichletFrequency D k) x := by
  have h := (((hasDerivAt_id x).sub_const D.a).const_mul (dirichletFrequency D k)).sin
  rw [mul_one] at h
  exact h

private theorem cosMode_deriv (D : Domain1D) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => Real.cos (dirichletFrequency D k * (y - D.a)))
      (-dirichletSine D k x * dirichletFrequency D k) x := by
  have h := (((hasDerivAt_id x).sub_const D.a).const_mul (dirichletFrequency D k)).cos
  rw [mul_one] at h
  exact h

/-- Exact two integrations by parts: `h_k = -(h_xx)_k / ω_k²`. -/
theorem dirichletSineCoefficient_ibp {D : Domain1D} {h : ℝ → ℝ → ℝ} {t : ℝ}
    (J : StrongSpaceC2On D (fun x => h x t)) (ha : h D.a t = 0) (hb : h D.b t = 0) (k : ℕ) :
    dirichletSineCoefficient D h k t =
      -dirichletSineCoefficient D (fun x (_ : ℝ) => J.fxx x) k t / dirichletFrequency D k ^ 2 := by
  let ω := dirichletFrequency D k
  let s := dirichletSine D k
  let c := fun x => Real.cos (ω * (x - D.a))
  have huw : uIcc D.a D.b = D.closed := uIcc_of_le D.hab.le
  have hf1 : IntervalIntegrable J.fx MeasureTheory.volume D.a D.b :=
    (huw.symm ▸ J.continuousOn_fx).intervalIntegrable
  have hf2 : IntervalIntegrable J.fxx MeasureTheory.volume D.a D.b :=
    (huw.symm ▸ J.continuous_fxx).intervalIntegrable
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hs : Continuous s := by
    change Continuous (fun x : ℝ => Real.sin (ω * (x - D.a)))
    fun_prop
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := fun x => h x t) (u' := J.fx) (v := c) (v' := fun x => -s x * ω)
    (fun x hx => huw.symm ▸ J.deriv x (huw ▸ hx))
    (fun x _ => (cosMode_deriv D k x).hasDerivWithinAt)
    hf1 ((hs.neg.mul continuous_const).intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := J.fx) (u' := J.fxx) (v := s) (v' := fun x => c x * ω)
    (fun x hx => huw.symm ▸ J.deriv2 x (huw ▸ hx))
    (fun x _ => (sinMode_deriv D k x).hasDerivWithinAt)
    hf2 ((hc.mul continuous_const).intervalIntegrable _ _)
  obtain ⟨hsa, hsb⟩ : s D.a = 0 ∧ s D.b = 0 := dirichletSine_endpoints D k
  rw [ha, hb, zero_mul, zero_mul, sub_self, zero_sub] at h1
  rw [hsa, hsb, mul_zero, mul_zero, sub_self, zero_sub] at h2
  have h1' : -ω * (∫ x in D.a..D.b, h x t * s x) = -(∫ x in D.a..D.b, J.fx x * c x) := calc
    _ = ∫ x in D.a..D.b, -ω * (h x t * s x) := (intervalIntegral.integral_const_mul _ _).symm
    _ = _ := by
      rw [← h1]
      apply intervalIntegral.integral_congr
      intro x _
      change -ω * (h x t * s x) = h x t * (-s x * ω)
      ring
  have h2' : ω * (∫ x in D.a..D.b, J.fx x * c x) = -(∫ x in D.a..D.b, J.fxx x * s x) := calc
    _ = ∫ x in D.a..D.b, ω * (J.fx x * c x) := (intervalIntegral.integral_const_mul _ _).symm
    _ = _ := by
      rw [← h2]
      apply intervalIntegral.integral_congr
      intro x _
      change ω * (J.fx x * c x) = J.fx x * (c x * ω)
      ring
  have ho : ω ≠ 0 := (dirichletFrequency_pos D k).ne'
  change 2 / D.length * (∫ x in D.a..D.b, h x t * s x) =
    -(2 / D.length * (∫ x in D.a..D.b, J.fxx x * s x)) / ω ^ 2
  have he : (∫ x in D.a..D.b, h x t * s x) * ω ^ 2 = -(∫ x in D.a..D.b, J.fxx x * s x) := by
    nlinarith [congrArg (ω * ·) h1']
  apply (eq_div_iff (pow_ne_zero _ ho)).mpr
  rw [mul_assoc, he]
  ring

/-- The two integrations by parts yield uniform inverse-square frequency decay. -/
theorem dirichletSineCoefficient_abs_le {D : Domain1D} {h : ℝ → ℝ → ℝ} {t H : ℝ}
    (J : StrongSpaceC2On D (fun x => h x t)) (ha : h D.a t = 0) (hb : h D.b t = 0)
    (hH : ∀ x ∈ D.closed, |J.fxx x| ≤ H) (k : ℕ) :
    |dirichletSineCoefficient D h k t| ≤ 2 * H / dirichletFrequency D k ^ 2 := by
  rw [dirichletSineCoefficient_ibp J ha hb k, abs_div, abs_neg,
    abs_of_nonneg (sq_nonneg (dirichletFrequency D k)), div_le_div_iff_of_pos_right (sq_pos_of_pos (dirichletFrequency_pos D k))]
  have hb' : |∫ x in D.a..D.b, J.fxx x * dirichletSine D k x| ≤ H * D.length := by
    rw [← Real.norm_eq_abs]
    have he : |D.b - D.a| = D.length := abs_of_pos D.length_pos
    rw [← he]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le D.hab.le] at hx
    have hfx := hH x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by simpa using hfx)
  unfold dirichletSineCoefficient
  have hscale : 0 ≤ 2 / D.length := div_nonneg (by norm_num) D.length_pos.le
  rw [abs_mul, abs_of_nonneg hscale]
  refine (mul_le_mul_of_nonneg_left hb' hscale).trans_eq ?_
  field_simp [D.length_pos.ne']

private theorem scalar_ode_upper {h a da : ℝ → ℝ} {μ T H : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hp : Periodic a T) (hd : ∀ t, HasDerivAt a (da t) t) (hode : ∀ t, da t = h t - μ * a t)
    (hH : ∀ t, h t ≤ H) (t : ℝ) : a t ≤ H / μ := by
  have hc : Continuous a := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  have hm' : ∀ s, a s ≤ a x := by
    intro s
    obtain ⟨r, hr, he⟩ := hp.exists_mem_Ico₀ hT s
    exact he.trans_le (hm (Ico_subset_Icc_self hr))
  have hmx : IsMaxOn a univ x := fun s _ => hm' s
  have hx := (hmx.isLocalMax univ_mem).hasDerivAt_eq_zero (hd x)
  rw [hode] at hx
  exact (hm' t).trans ((le_div_iff₀ hμ).mpr (by linarith [hH x]))

/-- The periodic scalar resolvent has operator norm at most `1 / μ` in the sup norm. -/
theorem periodicScalarResolvent_abs_le {μ T H : ℝ} {h : ℝ → ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hc : Continuous h) (hp : Periodic h T)
    (hH : ∀ t, |h t| ≤ H) (t : ℝ) : |periodicScalarResolvent μ T h t| ≤ H / μ := by
  let a := periodicScalarResolvent μ T h
  have ha := periodicScalarResolvent_periodic hp μ
  have hd := periodicScalarResolvent_hasDerivAt hμ hT hc hp
  rw [abs_le]
  constructor
  · apply neg_le.mp
    change -a t ≤ H / μ
    exact scalar_ode_upper (h := fun s => -h s) (a := fun s => -a s) hT hμ
      (fun s => congrArg Neg.neg (ha s)) (fun s => (hd s).neg) (fun s => by ring)
      (fun s => (neg_le_abs _).trans (hH s)) t
  · exact scalar_ode_upper hT hμ ha hd (fun _ => rfl) (fun s => (le_abs_self _).trans (hH s)) t

/-- Time interpolation at arbitrary step, obtained from the mean value theorem twice. -/
theorem abs_first_deriv_le_of_abs_fun_and_second {f f' f'' : ℝ → ℝ} {A B : ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |f'' x| ≤ B) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |f' t| ≤ 2 * A / δ + B * δ := by
  have hc1 : Continuous f := continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
  have hc2 : Continuous f' := continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_of_pos_right t hδ)
    hc1.continuousOn (fun x _ => h1 x)
  obtain ⟨p, _, hp⟩ := exists_hasDerivAt_eq_slope f' f'' hs.1 hc2.continuousOn (fun x _ => h2 x)
  have hsd : s - t ≤ δ := by linarith [hs.2]
  have hBn := (abs_nonneg _).trans (hB p)
  have hfs : |f' s| ≤ 2 * A / δ := by
    rw [he, add_sub_cancel_left, abs_div, abs_of_pos hδ]
    apply div_le_div_of_nonneg_right _ hδ.le
    linarith [abs_sub (f (t + δ)) (f t), hA (t + δ), hA t]
  have hp' : |f' s - f' t| ≤ B * δ := by
    have hh := (eq_div_iff (sub_ne_zero.mpr hs.1.ne')).mp hp
    rw [← hh, abs_mul, abs_of_pos (sub_pos.mpr hs.1)]
    exact (mul_le_mul_of_nonneg_right (hB p) (sub_nonneg.mpr hs.1.le)).trans
      (mul_le_mul_of_nonneg_left hsd hBn)
  have ht := abs_sub (f' s) (f' s - f' t)
  rw [sub_sub_cancel] at ht
  linarith


private theorem upperSaturation_far {M x : ℝ} (hx : M + 1 ≤ x) :
    upperSaturation M x = M + 1 / 2 := by
  have h₀ : ¬ x - M ≤ 0 := by linarith
  rcases eq_or_lt_of_le hx with h | h
  · have h₁ : x - M = 1 := by linarith
    norm_num [upperSaturation, satRampJet, splice, h₁, satPoly]
  · have h₁ : ¬ x - M ≤ 1 := by linarith
    simp [upperSaturation, satRampJet, splice, h₀, h₁]

/-- The upper tail of the saturation is constant. -/
theorem hermiteSaturation_eq_upper_of_ge {M x : ℝ} (hM : 0 ≤ M) (hx : M + 1 ≤ x) :
    hermiteSaturation M x = M + 1 / 2 := by
  unfold hermiteSaturation
  rw [upperSaturation_far hx, upperSaturation_eq (by linarith : -(M + 1 / 2) ≤ M), neg_neg]

/-- The lower tail of the saturation is constant. -/
theorem hermiteSaturation_eq_lower_of_le {M x : ℝ} (hM : 0 ≤ M) (hx : x ≤ -(M + 1)) :
    hermiteSaturation M x = -(M + 1 / 2) := by
  unfold hermiteSaturation
  rw [upperSaturation_eq (by linarith : x ≤ M), upperSaturation_far (by linarith : M + 1 ≤ -x)]


end
end M7a1D
