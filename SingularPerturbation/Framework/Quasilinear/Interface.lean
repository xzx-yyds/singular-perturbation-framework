/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.Router.Catalog
import SingularPerturbation.Framework.Quasilinear.Core

/-! # Comparison and contraction with state-dependent drift -/

namespace M8aRobinQL

open Set Function Filter M7a1D
open scoped Topology

noncomputable section

/-- Increment of the reaction plus the state increment of the drift at a fixed gradient. -/
def effectiveDifference (reaction drift : ℝ → ℝ → ℝ → ℝ) (x t z₁ z₂ q : ℝ) : ℝ :=
  reaction x t z₁ - reaction x t z₂ + (drift x t z₁ - drift x t z₂) * q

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
structure QLPeriodicResidualLE {P : QuasilinearParabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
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
private theorem periodic_comparison_at_crossings {P : QuasilinearParabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 < T) (U : WeakParabolicPeriodicOn P.dom T u) (V : WeakParabolicPeriodicOn P.dom T v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (horder : QLPeriodicResidualLE (P := P) U V)
    (hreact : ∀ x ∈ P.dom.interior, ∀ t, v x t < u x t →
      0 < effectiveDifference P.reaction P.drift x t (u x t) (v x t) (V.ux x t)) :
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
    have hd := SpaceJet2On.at_interior_max J hi hmx
    have hdx : U.ux x t - V.ux x t = 0 := hd.1
    have hdxx : U.uxx x t - V.uxx x t ≤ 0 := hd.2
    have hmt : IsMaxOn (fun s => w (x, s)) univ t := fun s _ => hmax' x hx s
    have hdt := (hmt.isLocalMax univ_mem).hasDerivAt_eq_zero ((U.time x hi t).sub (V.time x hi t))
    have hB := horder.interior_le x hi t
    unfold QuasilinearParabolic1DProblem.stdResidual at hB
    have hR := hreact x hi t (sub_pos.mp hw)
    unfold effectiveDifference at hR
    nlinarith [mul_nonpos_of_nonneg_of_nonpos P.hnu.le hdxx,
      congrArg (P.drift x t (u x t) * ·) hdx]
  intro y hy s
  exact sub_nonpos.mp ((hmax' y hy s).trans (not_lt.mp hpos))

private theorem residual_order_of_solutions {P : QuasilinearParabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    {U : WeakParabolicPeriodicOn P.dom T u} {V : WeakParabolicPeriodicOn P.dom T v}
    (hu : (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (u x t) (U.ut x t) (U.ux x t) (U.uxx x t) = 0) ∧
      (∀ t, P.bcLeft.evalLeft (u P.dom.a t) (U.ux P.dom.a t) t = 0) ∧
      (∀ t, P.bcRight.evalRight (u P.dom.b t) (U.ux P.dom.b t) t = 0))
    (hv : (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (v x t) (V.ut x t) (V.ux x t) (V.uxx x t) = 0) ∧
      (∀ t, P.bcLeft.evalLeft (v P.dom.a t) (V.ux P.dom.a t) t = 0) ∧
      (∀ t, P.bcRight.evalRight (v P.dom.b t) (V.ux P.dom.b t) t = 0)) : QLPeriodicResidualLE (P := P) U V :=
  ⟨fun x hx t => (hu.1 x hx t).le.trans (hv.1 x hx t).ge,
    fun t => (hu.2.1 t).le.trans (hv.2.1 t).ge, fun t => (hu.2.2 t).le.trans (hv.2.2 t).ge⟩

/-- One-sided control of the drift along the upper candidate, for the spatial barrier. -/
def QLQuadraticBarrierDriftBound (P : QuasilinearParabolic1DProblem) (t0 t1 : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc t0 t1,
    -P.drift x t (u x t) * (2 * x - P.dom.a - P.dom.b) ≤ C

structure QLWindowResidualLE {P : QuasilinearParabolic1DProblem} {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ}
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

private theorem window_upper_bound {P : QuasilinearParabolic1DProblem} {t0 t1 γ M : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn P.dom t0 t1 u) (V : WeakParabolicWindowOn P.dom t0 t1 v)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (hD : QLQuadraticBarrierDriftBound P t0 t1 u) (ho : QLWindowResidualLE (P := P) U V)
    (hm : 0 ≤ M) (h0 : ∀ x ∈ P.dom.closed, u x t0 - v x t0 ≤ M)
    (hγ : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1), v x t < u x t →
      γ * (u x t - v x t) ≤ effectiveDifference P.reaction P.drift x t
        (u x t) (v x t) ((V.space t ht).fx x)) :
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
      have hd := SpaceJet2On.at_interior_max J hi hmx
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
      unfold effectiveDifference at hR
      have hlinear : γ * (u x t - v x t) + (U.ut x t - V.ut x t) - P.nu * F.fxx x +
          P.drift x t (u x t) * F.fx x ≤ 0 := by
        have hres := ho.interior_le x hi t ht'
        unfold QuasilinearParabolic1DProblem.stdResidual at hres
        dsimp [F, subJet]
        linarith
      have hbpos : 0 < K * parabola P.dom x - P.nu * 2 + P.drift x t (u x t) * parabola' P.dom x := by
        have hc' := hC x hi t ht'
        change -P.drift x t (u x t) * parabola' P.dom x ≤ C at hc'
        have hsq : 0 ≤ K * (x - (P.dom.a + P.dom.b) / 2) ^ 2 := mul_nonneg hK.le (sq_nonneg _)
        unfold parabola
        linarith
      have hdx : e t * F.fx x - q t * parabola' P.dom x = 0 := hd.1
      have hdxx : e t * F.fxx x - q t * 2 ≤ 0 := hd.2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (he t).le hlinear,
        mul_pos (hq t) hbpos, mul_nonpos_of_nonneg_of_nonpos P.hnu.le hdxx,
        congrArg (P.drift x t (u x t) * ·) hdx]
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
theorem quasilinear_window_comparison {P : QuasilinearParabolic1DProblem} {t0 t1 γ : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn P.dom t0 t1 u) (V : WeakParabolicWindowOn P.dom t0 t1 v)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (hD : QLQuadraticBarrierDriftBound P t0 t1 u) (ho : QLWindowResidualLE (P := P) U V)
    (h0 : ∀ x ∈ P.dom.closed, u x t0 ≤ v x t0)
    (hγ : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1), v x t < u x t →
      γ * (u x t - v x t) ≤ effectiveDifference P.reaction P.drift x t
        (u x t) (v x t) ((V.space t ht).fx x)) :
    ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1, u x t ≤ v x t := by
  intro x hx t ht
  have h := window_upper_bound U V hl hr hD ho le_rfl (fun x hx => sub_nonpos.mpr (h0 x hx)) hγ x hx t ht
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _))

private theorem window_order_of_solutions {P : QuasilinearParabolic1DProblem} {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ}
    {U : WeakParabolicWindowOn P.dom t0 t1 u} {V : WeakParabolicWindowOn P.dom t0 t1 v}
    (hu : (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1),
      P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0) ∧
      (∀ t (ht : t ∈ Ioc t0 t1), P.bcLeft.evalLeft (u P.dom.a t) ((U.space t ht).fx P.dom.a) t = 0) ∧
      (∀ t (ht : t ∈ Ioc t0 t1), P.bcRight.evalRight (u P.dom.b t) ((U.space t ht).fx P.dom.b) t = 0))
    (hv : (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1),
      P.stdResidual x t (v x t) (V.ut x t) ((V.space t ht).fx x) ((V.space t ht).fxx x) = 0) ∧
      (∀ t (ht : t ∈ Ioc t0 t1), P.bcLeft.evalLeft (v P.dom.a t) ((V.space t ht).fx P.dom.a) t = 0) ∧
      (∀ t (ht : t ∈ Ioc t0 t1), P.bcRight.evalRight (v P.dom.b t) ((V.space t ht).fx P.dom.b) t = 0)) :
    QLWindowResidualLE (P := P) U V :=
  ⟨fun x hx t ht => (hu.1 x hx t ht).le.trans (hv.1 x hx t ht).ge,
    fun t ht => (hu.2.1 t ht).le.trans (hv.2.1 t ht).ge, fun t ht => (hu.2.2 t ht).le.trans (hv.2.2 t ht).ge⟩

/-- Strict monotonicity of the effective reaction at the lower candidate's gradient. -/
def QLEffectiveStrict (P : QuasilinearParabolic1DProblem) (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ P.dom.interior, ∀ t z₁ z₂, z₂ < z₁ →
    0 < effectiveDifference P.reaction P.drift x t z₁ z₂ (q x t)

theorem quasilinear_periodic_comparison {P : QuasilinearParabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 < T) (U : WeakParabolicPeriodicOn P.dom T u) (V : WeakParabolicPeriodicOn P.dom T v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (ho : QLPeriodicResidualLE (P := P) U V) (heff : QLEffectiveStrict P V.ux) :
    ∀ x ∈ P.dom.closed, ∀ t, u x t ≤ v x t :=
  periodic_comparison_at_crossings hT U V hl hr ho (fun x hx t => heff x hx t (u x t) (v x t))

theorem quasilinear_periodic_comparison_of_drift_lipschitz
    {P : QuasilinearParabolic1DProblem} {T r₀ L_b M_x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 < T) (U : WeakParabolicPeriodicOn P.dom T u) (V : WeakParabolicPeriodicOn P.dom T v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (ho : QLPeriodicResidualLE (P := P) U V)
    (hR : ∀ x ∈ P.dom.interior, ∀ t z₁ z₂, z₂ < z₁ →
      r₀ * (z₁ - z₂) ≤ P.reaction x t z₁ - P.reaction x t z₂)
    (hL : ∀ x ∈ P.dom.interior, ∀ t z₁ z₂,
      |P.drift x t z₁ - P.drift x t z₂| ≤ L_b * |z₁ - z₂|)
    (hM : ∀ x ∈ P.dom.interior, ∀ t, |V.ux x t| ≤ M_x)
    (hgap : L_b * M_x < r₀) : ∀ x ∈ P.dom.closed, ∀ t, u x t ≤ v x t := by
  apply quasilinear_periodic_comparison hT U V hl hr ho
  intro x hx t z₁ z₂ hz
  have hd := sub_pos.mpr hz
  have hb := hL x hx t z₁ z₂
  rw [abs_of_pos hd] at hb
  have hh := mul_le_mul hb (hM x hx t) (abs_nonneg _) ((abs_nonneg _).trans hb)
  rw [← abs_mul] at hh
  have hg := mul_lt_mul_of_pos_right hgap hd
  have hs := neg_le_abs ((P.drift x t z₁ - P.drift x t z₂) * V.ux x t)
  unfold effectiveDifference
  nlinarith only [hh, hg, hs, hR x hx t z₁ z₂ hz]

theorem quasilinear_periodic_enclosure {P : QuasilinearParabolic1DProblem} {T : ℝ}
    {lo u hi : ℝ → ℝ → ℝ}
    (hT : 0 < T) (L : WeakParabolicPeriodicOn P.dom T lo) (U : WeakParabolicPeriodicOn P.dom T u)
    (H : WeakParabolicPeriodicOn P.dom T hi)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hlo : QLPeriodicResidualLE (P := P) L U) (hhi : QLPeriodicResidualLE (P := P) U H)
    (hloEff : QLEffectiveStrict P U.ux) (hhiEff : QLEffectiveStrict P H.ux) :
    ∀ x ∈ P.dom.closed, ∀ t, lo x t ≤ u x t ∧ u x t ≤ hi x t := by
  intro x hx t
  exact ⟨quasilinear_periodic_comparison hT L U hl hr hlo hloEff x hx t,
    quasilinear_periodic_comparison hT U H hl hr hhi hhiEff x hx t⟩

/-- The selected solution jet must satisfy the effective condition when used as a baseline. -/
def IsQLMonotoneWeakPeriodicSolution (P : QuasilinearParabolic1DProblem) (T : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ J : WeakParabolicPeriodicOn P.dom T u,
    (∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (u x t) (J.ut x t) (J.ux x t) (J.uxx x t) = 0) ∧
    (∀ t, P.bcLeft.evalLeft (u P.dom.a t) (J.ux P.dom.a t) t = 0) ∧
    (∀ t, P.bcRight.evalRight (u P.dom.b t) (J.ux P.dom.b t) t = 0) ∧ QLEffectiveStrict P J.ux

private def negBoundary (B : BoundaryOp1D) : BoundaryOp1D :=
  { B with g := fun t => -B.g t }

private theorem neg_evalLeft (B : BoundaryOp1D) (z zx t : ℝ) :
    (negBoundary B).evalLeft (-z) (-zx) t = -B.evalLeft z zx t := by
  unfold negBoundary BoundaryOp1D.evalLeft
  dsimp
  ring

private theorem neg_evalRight (B : BoundaryOp1D) (z zx t : ℝ) :
    (negBoundary B).evalRight (-z) (-zx) t = -B.evalRight z zx t := by
  unfold negBoundary BoundaryOp1D.evalRight
  dsimp
  ring

private def negQLProblem (P : QuasilinearParabolic1DProblem) : QuasilinearParabolic1DProblem :=
  { P with
    drift := fun x t z => P.drift x t (-z)
    reaction := fun x t z => -P.reaction x t (-z)
    source := fun x t => -P.source x t
    bcLeft := negBoundary P.bcLeft
    bcRight := negBoundary P.bcRight }

private def negSpaceJet {D f} (J : SpaceJet2On D f) : SpaceJet2On D (fun x => -f x) where
  fx x := -J.fx x
  fxx x := -J.fxx x
  interior_deriv x hx := ⟨(J.interior_deriv x hx).1.neg, (J.interior_deriv x hx).2.neg⟩
  left_deriv := J.left_deriv.neg
  right_deriv := J.right_deriv.neg

private def negPeriodicJet {D T u} (J : WeakParabolicPeriodicOn D T u) :
    WeakParabolicPeriodicOn D T (fun x t => -u x t) where
  continuous := J.continuous.neg
  periodic x hx t := congrArg Neg.neg (J.periodic x hx t)
  space t := negSpaceJet (J.space t)
  ut x t := -J.ut x t
  time x hx t := (J.time x hx t).neg

/-- The effective condition is needed for just one of the two solution jets. -/
theorem quasilinear_periodic_uniqueness {P : QuasilinearParabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hu : IsQLWeakPeriodicSolution P T u) (hv : IsQLMonotoneWeakPeriodicSolution P T v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet) :
    ∀ x ∈ P.dom.closed, ∀ t, u x t = v x t := by
  obtain ⟨U, huP, huL, huR⟩ := hu
  obtain ⟨V, hvP, hvL, hvR, hvE⟩ := hv
  have hUV := residual_order_of_solutions (U := U) (V := V) ⟨huP, huL, huR⟩ ⟨hvP, hvL, hvR⟩
  have hVU := residual_order_of_solutions (U := V) (V := U) ⟨hvP, hvL, hvR⟩ ⟨huP, huL, huR⟩
  let U' := negPeriodicJet U
  let V' := negPeriodicJet V
  have hn : QLPeriodicResidualLE (P := negQLProblem P) U' V' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t
      have H := hVU.interior_le x hx t
      unfold QuasilinearParabolic1DProblem.stdResidual at H ⊢
      simp only [U', V', negPeriodicJet, WeakParabolicPeriodicOn.ux, WeakParabolicPeriodicOn.uxx,
        negSpaceJet, negQLProblem, neg_neg]
      dsimp only [WeakParabolicPeriodicOn.ux, WeakParabolicPeriodicOn.uxx] at H
      linarith only [H]
    · intro t
      change (negBoundary P.bcLeft).evalLeft (-u P.dom.a t) (-U.ux P.dom.a t) t ≤
        (negBoundary P.bcLeft).evalLeft (-v P.dom.a t) (-V.ux P.dom.a t) t
      simpa only [neg_evalLeft, neg_le_neg_iff] using hVU.left_le t
    · intro t
      change (negBoundary P.bcRight).evalRight (-u P.dom.b t) (-U.ux P.dom.b t) t ≤
        (negBoundary P.bcRight).evalRight (-v P.dom.b t) (-V.ux P.dom.b t) t
      simpa only [neg_evalRight, neg_le_neg_iff] using hVU.right_le t
  have hne : QLEffectiveStrict (negQLProblem P) V'.ux := by
    intro x hx t z₁ z₂ h
    have H := hvE x hx t (-z₂) (-z₁) (neg_lt_neg h)
    unfold effectiveDifference at H ⊢
    simp only [V', WeakParabolicPeriodicOn.ux, negPeriodicJet, negSpaceJet, negQLProblem]
    dsimp only [WeakParabolicPeriodicOn.ux] at H
    linarith only [H]
  intro x hx t
  exact le_antisymm (quasilinear_periodic_comparison hT U V hl hr hUV hvE x hx t)
    (neg_le_neg_iff.mp (quasilinear_periodic_comparison (P := negQLProblem P) hT U' V' hl hr hn hne x hx t))

private theorem abs_bound_of_scaled {d γ τ M : ℝ}
    (h₁ : Real.exp (γ * τ) * d ≤ M) (h₂ : Real.exp (γ * τ) * (-d) ≤ M) :
    |d| ≤ M * Real.exp (-γ * τ) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm,
    abs_eq_max_neg, mul_max_of_nonneg _ _ (Real.exp_pos _).le, max_le_iff]
  exact ⟨h₁, h₂⟩

/-- Contraction for two candidates with the same residual and boundary data. -/
theorem quasilinear_window_exp_contraction
    {P : QuasilinearParabolic1DProblem} {t0 t1 γ M : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn P.dom t0 t1 u) (V : WeakParabolicWindowOn P.dom t0 t1 v)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (hDu : QLQuadraticBarrierDriftBound P t0 t1 u) (hDv : QLQuadraticBarrierDriftBound P t0 t1 v)
    (huv : QLWindowResidualLE (P := P) U V) (hvu : QLWindowResidualLE (P := P) V U)
    (h0 : ∀ x ∈ P.dom.closed, |u x t0 - v x t0| ≤ M)
    (hUV : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1), v x t < u x t →
      γ * (u x t - v x t) ≤ effectiveDifference P.reaction P.drift x t
        (u x t) (v x t) ((V.space t ht).fx x))
    (hVU : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t0 t1), u x t < v x t →
      γ * (v x t - u x t) ≤ effectiveDifference P.reaction P.drift x t
        (v x t) (u x t) ((U.space t ht).fx x)) :
    ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1, |u x t - v x t| ≤ M * Real.exp (-γ * (t - t0)) := by
  have ha : P.dom.a ∈ P.dom.closed := ⟨le_rfl, P.dom.hab.le⟩
  have hm := (abs_nonneg _).trans (h0 _ ha)
  intro x hx t ht
  apply abs_bound_of_scaled
  · exact window_upper_bound U V hl hr hDu huv hm
      (fun y hy => (le_abs_self _).trans (h0 y hy)) hUV x hx t ht
  · rw [neg_sub]
    exact window_upper_bound V U hl hr hDv hvu hm
      (fun y hy => (le_abs_self _).trans (by rw [abs_sub_comm]; exact h0 y hy)) hVU x hx t ht

private def movingSubJet {I t f g} (U : TwoRegionMovingSpaceJet1D I t f)
    (V : TwoRegionMovingSpaceJet1D I t g) : TwoRegionMovingSpaceJet1D I t (fun x => f x - g x) where
  uxL x := U.uxL x - V.uxL x
  uxxL x := U.uxxL x - V.uxxL x
  uxR x := U.uxR x - V.uxR x
  uxxR x := U.uxxR x - V.uxxR x
  uxOuterL := U.uxOuterL - V.uxOuterL
  uxOuterR := U.uxOuterR - V.uxOuterR
  uxIfaceL := U.uxIfaceL - V.uxIfaceL
  uxIfaceR := U.uxIfaceR - V.uxIfaceR
  spaceL x hx := ⟨(U.spaceL x hx).1.sub (V.spaceL x hx).1, (U.spaceL x hx).2.sub (V.spaceL x hx).2⟩
  spaceR x hx := ⟨(U.spaceR x hx).1.sub (V.spaceR x hx).1, (U.spaceR x hx).2.sub (V.spaceR x hx).2⟩
  outerL := U.outerL.sub V.outerL
  outerR := U.outerR.sub V.outerR
  ifaceL := U.ifaceL.sub V.ifaceL
  ifaceR := U.ifaceR.sub V.ifaceR

private theorem moving_interior_max {D : Domain1D} {f fx fxx : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hD : Icc a b ⊆ D.closed) (hm : IsMaxOn f D.closed x)
    (hd : ∀ y ∈ Ioo a b, HasDerivAt f (fx y) y ∧ HasDerivAt fx (fxx y) y)
    (hc : ContinuousOn f D.closed) : fx x = 0 ∧ fxx x ≤ 0 := by
  have hloc : IsLocalMax f x := (hm.of_subset hD).isLocalMax (Icc_mem_nhds hx.1 hx.2)
  have hdx : fx x = 0 := hloc.hasDerivAt_eq_zero (hd x hx).1
  refine ⟨hdx, ?_⟩
  by_contra! hpos
  have hsd := (hd x hx).2.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have hev : ∀ᶠ y in 𝓝[>] x, 0 < slope fx x y := hsd.eventually (Ioi_mem_nhds hpos)
  obtain ⟨c, hc', hs⟩ := (nhdsGT_basis x).eventually_iff.mp hev
  obtain ⟨z, hxz, hz⟩ := exists_between (lt_min hc' hx.2)
  have hz' := lt_min_iff.mp hz
  have hsub : Icc x z ⊆ D.closed := fun y hy => hD ⟨hx.1.le.trans hy.1, hy.2.trans hz'.2.le⟩
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope f fx hxz (hc.mono hsub)
    (fun y hy => (hd y ⟨hx.1.trans hy.1, hy.2.trans hz'.2⟩).1)
  have hyp := hs (show y ∈ Ioo x c from ⟨hy.1, hy.2.trans hz'.1⟩)
  rw [slope_def_field, hdx, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hy.1)] at hyp
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm (hsub ⟨hxz.le, le_rfl⟩))) (sub_nonneg.mpr hxz.le))) (he ▸ hyp)

/-- At the interface only the two traces of the first derivative enter. -/
private theorem moving_max_impossible {P : TwoRegionTransmissionProblem1D} {f : ℝ → ℝ} {x t : ℝ}
    (J : TwoRegionMovingSpaceJet1D P.iface t f) (hx : x ∈ P.iface.dom.closed)
    (hm : IsMaxOn f P.iface.dom.closed x) (hc : ContinuousOn f P.iface.dom.closed)
    (hLeft : x = P.iface.dom.a → J.uxOuterL ≤ 0 → False)
    (hRight : x = P.iface.dom.b → 0 ≤ J.uxOuterR → False)
    (hL : x ∈ P.iface.leftOpen t → J.uxL x = 0 → J.uxxL x ≤ 0 → False)
    (hR : x ∈ P.iface.rightOpen t → J.uxR x = 0 → J.uxxR x ≤ 0 → False)
    (hjump : 0 < P.nuR * J.uxIfaceR - P.nuL * J.uxIfaceL) : False := by
  rcases eq_or_lt_of_le hx.1 with hax | hax
  · subst x
    exact hLeft rfl (maxOn_left_deriv P.iface.dom.hab hm
      (J.outerL.mono fun _ hy => hy.1))
  rcases eq_or_lt_of_le hx.2 with hxb | hxb
  · subst x
    exact hRight rfl (maxOn_right_deriv P.iface.dom.hab hm
      (J.outerR.mono fun _ hy => hy.2))
  have hi := P.iface.in_interior t
  have hSL : Icc P.iface.dom.a (P.iface.x0 t) ⊆ P.iface.dom.closed :=
    fun _ hy => ⟨hy.1, hy.2.trans hi.2.le⟩
  have hSR : Icc (P.iface.x0 t) P.iface.dom.b ⊆ P.iface.dom.closed :=
    fun _ hy => ⟨hi.1.le.trans hy.1, hy.2⟩
  rcases lt_trichotomy x (P.iface.x0 t) with hxi | rfl | hix
  · have hh := moving_interior_max ⟨hax, hxi⟩ hSL hm J.spaceL hc
    exact hL ⟨hax, hxi⟩ hh.1 hh.2
  · have hdL := maxOn_right_deriv hi.1 (hm.of_subset hSL) (J.ifaceL.mono fun _ hy => hy.2)
    have hdR := maxOn_left_deriv hi.2 (hm.of_subset hSR) (J.ifaceR.mono fun _ hy => hy.1)
    exact (not_lt_of_ge (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos P.hnuR.le hdR).trans
      (mul_nonneg P.hnuL.le hdL)))) hjump
  · have hh := moving_interior_max ⟨hix, hxb⟩ hSR hm J.spaceR hc
    exact hR ⟨hix, hxb⟩ hh.1 hh.2

structure MovingPeriodicResidualLE {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ}
    (U : TwoRegionMovingPeriodicJet1D P.iface u) (V : TwoRegionMovingPeriodicJet1D P.iface v) : Prop where
  left_le : ∀ t, ∀ x ∈ P.iface.leftOpen t,
    P.leftResidual x t (u x t) (U.utL x t) ((U.space t).uxL x) ((U.space t).uxxL x) ≤
      P.leftResidual x t (v x t) (V.utL x t) ((V.space t).uxL x) ((V.space t).uxxL x)
  right_le : ∀ t, ∀ x ∈ P.iface.rightOpen t,
    P.rightResidual x t (u x t) (U.utR x t) ((U.space t).uxR x) ((U.space t).uxxR x) ≤
      P.rightResidual x t (v x t) (V.utR x t) ((V.space t).uxR x) ((V.space t).uxxR x)
  outerL_le : ∀ t, P.bcLeft.evalLeft (u P.iface.dom.a t) (U.space t).uxOuterL t ≤
    P.bcLeft.evalLeft (v P.iface.dom.a t) (V.space t).uxOuterL t
  outerR_le : ∀ t, P.bcRight.evalRight (u P.iface.dom.b t) (U.space t).uxOuterR t ≤
    P.bcRight.evalRight (v P.iface.dom.b t) (V.space t).uxOuterR t

def MovingEffectiveStrict {P : TwoRegionTransmissionProblem1D} {v : ℝ → ℝ → ℝ}
    (V : TwoRegionMovingPeriodicJet1D P.iface v) : Prop :=
  (∀ t, ∀ x ∈ P.iface.leftOpen t, ∀ z₁ z₂, z₂ < z₁ →
    0 < effectiveDifference P.reactionL P.driftL x t z₁ z₂ ((V.space t).uxL x)) ∧
  (∀ t, ∀ x ∈ P.iface.rightOpen t, ∀ z₁ z₂, z₂ < z₁ →
    0 < effectiveDifference P.reactionR P.driftR x t z₁ z₂ ((V.space t).uxR x))

def MovingPeriodicJumpLE {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ}
    (U : TwoRegionMovingPeriodicJet1D P.iface u) (V : TwoRegionMovingPeriodicJet1D P.iface v) : Prop :=
  ∀ t, P.fluxJumpResidual (V.space t).uxIfaceL (V.space t).uxIfaceR t ≤
    P.fluxJumpResidual (U.space t).uxIfaceL (U.space t).uxIfaceR t

private theorem exists_periodic_max {D : Domain1D} {T : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ))
    (hp : ∀ x ∈ D.closed, Periodic (f x) T) :
    ∃ x ∈ D.closed, ∃ t, ∀ y ∈ D.closed, ∀ s, f y s ≤ f x t := by
  obtain ⟨⟨x, t⟩, hxt, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show (D.closed ×ˢ Icc (0 : ℝ) T).Nonempty from ⟨(D.a, 0), ⟨⟨le_rfl, D.hab.le⟩, le_rfl, hT.le⟩⟩)
    (hc.mono (prod_mono_right (subset_univ _)))
  refine ⟨x, hxt.1, t, fun y hy s => ?_⟩
  obtain ⟨s', hs', he⟩ := (hp y hy).exists_mem_Ico₀ hT s
  exact he.trans_le (hm (show (y, s') ∈ D.closed ×ˢ Icc 0 T from ⟨hy, Ico_subset_Icc_self hs'⟩))

private theorem left_strict_exclusion {B : BoundaryOp1D} (hB : B.IsStrictRobinOrDirichlet)
    {w wx : ℝ} (hw : 0 < w) (hd : wx ≤ 0) : 0 < B.alpha * w - B.beta * wx :=
  sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hB.2 hd).trans_lt (mul_pos hB.1 hw))

private theorem right_strict_exclusion {B : BoundaryOp1D} (hB : B.IsStrictRobinOrDirichlet)
    {w wx : ℝ} (hw : 0 < w) (hd : 0 ≤ wx) : 0 < B.alpha * w + B.beta * wx :=
  add_pos_of_pos_of_nonneg (mul_pos hB.1 hw) (mul_nonneg hB.2 hd)

private theorem slice_continuous {D : Domain1D} {f : ℝ → ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ S)) (ht : t ∈ S) :
    ContinuousOn (fun x => f x t) D.closed :=
  hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, ht⟩)

/-- Strict jump comparison uses only separate partial derivatives, even at the moving interface. -/
theorem two_region_moving_periodic_comparison_strict_jump
    {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ}
    (U : TwoRegionMovingPeriodicJet1D P.iface u) (V : TwoRegionMovingPeriodicJet1D P.iface v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (ho : MovingPeriodicResidualLE (P := P) U V) (heff : MovingEffectiveStrict (P := P) V)
    (hj : ∀ t, P.fluxJumpResidual (V.space t).uxIfaceL (V.space t).uxIfaceR t <
      P.fluxJumpResidual (U.space t).uxIfaceL (U.space t).uxIfaceR t) :
    ∀ x ∈ P.iface.dom.closed, ∀ t, u x t ≤ v x t := by
  let w := fun x t => u x t - v x t
  have hc : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (P.iface.dom.closed ×ˢ univ) :=
    U.continuous.sub V.continuous
  have hp : ∀ x ∈ P.iface.dom.closed, Periodic (w x) P.iface.T :=
    fun x hx t => congrArg₂ (· - ·) (U.periodic x hx t) (V.periodic x hx t)
  obtain ⟨x, hx, t, hm⟩ := exists_periodic_max P.iface.hT hc hp
  have hw : w x t ≤ 0 := by
    by_contra! hpos
    let J := movingSubJet (U.space t) (V.space t)
    have htm : IsLocalMax (w x) t := (show IsMaxOn (w x) univ t from fun s _ => hm x hx s).isLocalMax univ_mem
    apply moving_max_impossible J hx (fun y hy => hm y hy t) (slice_continuous hc (mem_univ t))
    · intro he hd
      subst x
      have he := left_strict_exclusion hl hpos hd
      have hb := ho.outerL_le t
      unfold BoundaryOp1D.evalLeft at hb
      dsimp [w, J, movingSubJet] at he
      linarith
    · intro he hd
      subst x
      have he := right_strict_exclusion hr hpos hd
      have hb := ho.outerR_le t
      unfold BoundaryOp1D.evalRight at hb
      dsimp [w, J, movingSubJet] at he
      linarith
    · intro hi hd hdd
      have hB := ho.left_le t x hi
      have hE := heff.1 t x hi _ _ (sub_pos.mp hpos)
      have ht := htm.hasDerivAt_eq_zero ((U.timeL t x hi).sub (V.timeL t x hi))
      unfold TwoRegionTransmissionProblem1D.leftResidual at hB
      unfold effectiveDifference at hE
      dsimp [J, movingSubJet] at hd hdd
      nlinarith only [hB, hE, ht, mul_nonpos_of_nonneg_of_nonpos P.hnuL.le hdd,
        congrArg (P.driftL x t (u x t) * ·) hd]
    · intro hi hd hdd
      have hB := ho.right_le t x hi
      have hE := heff.2 t x hi _ _ (sub_pos.mp hpos)
      have ht := htm.hasDerivAt_eq_zero ((U.timeR t x hi).sub (V.timeR t x hi))
      unfold TwoRegionTransmissionProblem1D.rightResidual at hB
      unfold effectiveDifference at hE
      dsimp [J, movingSubJet] at hd hdd
      nlinarith only [hB, hE, ht, mul_nonpos_of_nonneg_of_nonpos P.hnuR.le hdd,
        congrArg (P.driftR x t (u x t) * ·) hd]
    · have hJ := hj t
      unfold TwoRegionTransmissionProblem1D.fluxJumpResidual at hJ
      dsimp [J, movingSubJet]
      linarith
  exact fun y hy s => sub_nonpos.mp ((hm y hy s).trans hw)

private def psi (I : MovingInterface1D) (C d x t : ℝ) : ℝ :=
  C - |x - I.x0 t| + (x - I.x0 t) ^ 2 / (2 * d)

private def psiSlope (I : MovingInterface1D) (d s x t : ℝ) : ℝ := s + (x - I.x0 t) / d

private theorem psi_continuous (I : MovingInterface1D) (C d : ℝ) :
    Continuous (fun p : ℝ × ℝ => psi I C d p.1 p.2) := by
  have := I.continuous
  unfold psi
  fun_prop

private theorem psi_profile_deriv {f : ℝ → ℝ} {a D y : ℝ} (C d s : ℝ) (hd : d ≠ 0)
    (hf : HasDerivAt f D y) (ha : f y = a) :
    HasDerivAt (fun z => C + s * f z + (f z) ^ 2 / (2 * d)) ((s + a / d) * D) y := by
  have h := ((hf.const_mul s).const_add C).add ((hf.pow 2).div_const (2 * d))
  convert h using 1
  rw [ha]
  norm_num
  field_simp

private theorem psi_space_deriv {I : MovingInterface1D} (C d : ℝ) (hd : d ≠ 0)
    {x t : ℝ} (h : x ≠ I.x0 t) :
    HasDerivAt (fun y => psi I C d y t) (psiSlope I d (if x < I.x0 t then 1 else -1) x t) x := by
  have hf := (hasDerivAt_id x).sub_const (I.x0 t)
  rcases h.lt_or_gt with hlt | hgt
  · rw [ite_eq_left hlt]
    have he := (Iio_mem_nhds hlt : Iio (I.x0 t) ∈ 𝓝 x)
    have H := psi_profile_deriv C d 1 hd hf (by rfl)
    rw [mul_one] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    unfold psi
    rw [abs_of_neg (sub_neg.mpr hy)]
    simp [sub_eq_add_neg]
  · rw [ite_eq_right hgt.not_gt]
    have he := (Ioi_mem_nhds hgt : Ioi (I.x0 t) ∈ 𝓝 x)
    have H := psi_profile_deriv C d (-1) hd hf (by rfl)
    rw [mul_one] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    unfold psi
    rw [abs_of_pos (sub_pos.mpr hy)]
    simp [sub_eq_add_neg]

private theorem psiSlope_deriv (I : MovingInterface1D) (d s x t : ℝ) :
    HasDerivAt (fun y => psiSlope I d s y t) (1 / d) x :=
  (((hasDerivAt_id x).sub_const (I.x0 t)).div_const d).const_add s

private def psiJet (I : MovingInterface1D) (C d : ℝ) (hd : d ≠ 0) (t : ℝ) :
    TwoRegionMovingSpaceJet1D I t (fun x => psi I C d x t) where
  uxL x := psiSlope I d 1 x t
  uxR x := psiSlope I d (-1) x t
  uxxL _ := 1 / d
  uxxR _ := 1 / d
  uxIfaceL := 1
  uxIfaceR := -1
  uxOuterL := psiSlope I d 1 I.dom.a t
  uxOuterR := psiSlope I d (-1) I.dom.b t
  spaceL x hx := ⟨by simpa only [ite_eq_left hx.2] using psi_space_deriv C d hd hx.2.ne,
    psiSlope_deriv I d 1 x t⟩
  spaceR x hx := ⟨by simpa only [ite_eq_right hx.1.not_gt] using psi_space_deriv C d hd hx.1.ne',
    psiSlope_deriv I d (-1) x t⟩
  outerL := (by simpa only [ite_eq_left (I.in_interior t).1] using
    psi_space_deriv C d hd (I.in_interior t).1.ne :
      HasDerivAt (fun x => psi I C d x t) (psiSlope I d 1 I.dom.a t) I.dom.a).hasDerivWithinAt
  outerR := (by simpa only [ite_eq_right (I.in_interior t).2.not_gt] using
    psi_space_deriv C d hd (I.in_interior t).2.ne' :
      HasDerivAt (fun x => psi I C d x t) (psiSlope I d (-1) I.dom.b t) I.dom.b).hasDerivWithinAt
  ifaceL := by
    have H := psi_profile_deriv C d 1 hd ((hasDerivAt_id (I.x0 t)).sub_const (I.x0 t))
      (show id (I.x0 t) - I.x0 t = 0 by simp)
    rw [zero_div, add_zero, mul_one] at H
    exact H.hasDerivWithinAt.congr_of_mem (fun y hy => by
      unfold psi
      rw [abs_of_nonpos (sub_nonpos.mpr hy)]
      simp [sub_eq_add_neg]) self_mem_Iic
  ifaceR := by
    have H := psi_profile_deriv C d (-1) hd ((hasDerivAt_id (I.x0 t)).sub_const (I.x0 t))
      (show id (I.x0 t) - I.x0 t = 0 by simp)
    rw [zero_div, add_zero, mul_one] at H
    exact H.hasDerivWithinAt.congr_of_mem (fun y hy => by
      unfold psi
      rw [abs_of_nonneg (sub_nonneg.mpr hy)]
      simp [sub_eq_add_neg]) self_mem_Ici

private theorem psi_time_deriv {I : MovingInterface1D} (C d : ℝ) (hd : d ≠ 0)
    {x t : ℝ} (h : x ≠ I.x0 t) :
    HasDerivAt (psi I C d x) (psiSlope I d (if x < I.x0 t then 1 else -1) x t * -I.x0' t) t := by
  have hf := (I.hasDeriv t).const_sub x
  rcases h.lt_or_gt with hlt | hgt
  · rw [ite_eq_left hlt]
    apply (psi_profile_deriv C d 1 hd hf rfl).congr_of_eventuallyEq
    filter_upwards [I.continuous.continuousAt.eventually (Ioi_mem_nhds hlt)] with s hs
    unfold psi
    rw [abs_of_neg (sub_neg.mpr hs)]
    simp [sub_eq_add_neg]
  · rw [ite_eq_right hgt.not_gt]
    apply (psi_profile_deriv C d (-1) hd hf rfl).congr_of_eventuallyEq
    filter_upwards [I.continuous.continuousAt.eventually (Iio_mem_nhds hgt)] with s hs
    unfold psi
    rw [abs_of_pos (sub_pos.mpr hs)]
    simp [sub_eq_add_neg]

private def movingWeightedJet {I t f g} (F : TwoRegionMovingSpaceJet1D I t f)
    (G : TwoRegionMovingSpaceJet1D I t g) (e q M : ℝ) :
    TwoRegionMovingSpaceJet1D I t (fun x => e * f x - M - q * g x) where
  uxL x := e * F.uxL x - q * G.uxL x
  uxR x := e * F.uxR x - q * G.uxR x
  uxxL x := e * F.uxxL x - q * G.uxxL x
  uxxR x := e * F.uxxR x - q * G.uxxR x
  uxOuterL := e * F.uxOuterL - q * G.uxOuterL
  uxOuterR := e * F.uxOuterR - q * G.uxOuterR
  uxIfaceL := e * F.uxIfaceL - q * G.uxIfaceL
  uxIfaceR := e * F.uxIfaceR - q * G.uxIfaceR
  spaceL x hx := ⟨(((F.spaceL x hx).1.const_mul e).sub_const M).sub ((G.spaceL x hx).1.const_mul q),
    ((F.spaceL x hx).2.const_mul e).sub ((G.spaceL x hx).2.const_mul q)⟩
  spaceR x hx := ⟨(((F.spaceR x hx).1.const_mul e).sub_const M).sub ((G.spaceR x hx).1.const_mul q),
    ((F.spaceR x hx).2.const_mul e).sub ((G.spaceR x hx).2.const_mul q)⟩
  outerL := ((F.outerL.const_mul e).sub_const M).sub (G.outerL.const_mul q)
  outerR := ((F.outerR.const_mul e).sub_const M).sub (G.outerR.const_mul q)
  ifaceL := ((F.ifaceL.const_mul e).sub_const M).sub (G.ifaceL.const_mul q)
  ifaceR := ((F.ifaceR.const_mul e).sub_const M).sub (G.ifaceR.const_mul q)

private theorem dist_le_length {I : MovingInterface1D} {x t : ℝ} (hx : x ∈ I.dom.closed) :
    |x - I.x0 t| ≤ I.dom.length := by
  have hi := I.in_interior t
  unfold Domain1D.length
  exact abs_le.mpr ⟨by linarith [hx.1, hi.2], by linarith [hx.2, hi.1]⟩

private theorem psi_lower {I : MovingInterface1D} {x t C d : ℝ} (hd : 0 < d)
    (hx : x ∈ I.dom.closed) : C - I.dom.length ≤ psi I C d x t := by
  unfold psi
  linarith [dist_le_length (t := t) hx, div_nonneg (sq_nonneg (x - I.x0 t)) (by positivity : 0 ≤ 2 * d)]

private theorem psiSlope_bound {I : MovingInterface1D} {s d x t : ℝ} (hd : 0 < d)
    (hs : |s| ≤ 1) (hx : x ∈ I.dom.closed) :
    |psiSlope I d s x t| ≤ 1 + I.dom.length / d := by
  unfold psiSlope
  refine (abs_add_le ..).trans (add_le_add hs ?_)
  rw [abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right (dist_le_length hx) hd.le

private theorem psiSlope_outerL {I : MovingInterface1D} {t d : ℝ} (hd : 0 < d)
    (hc : d ≤ I.leftLen t) : psiSlope I d 1 I.dom.a t ≤ 0 := by
  have h1 : (I.dom.a - I.x0 t) / d ≤ -1 := (div_le_iff₀ hd).mpr (by
    unfold MovingInterface1D.leftLen at hc
    linarith)
  unfold psiSlope
  linarith

private theorem psiSlope_outerR {I : MovingInterface1D} {t d : ℝ} (hd : 0 < d)
    (hc : d ≤ I.rightLen t) : 0 ≤ psiSlope I d (-1) I.dom.b t := by
  have h1 : 1 ≤ (I.dom.b - I.x0 t) / d := (le_div_iff₀ hd).mpr (by
    simpa [MovingInterface1D.rightLen] using hc)
  unfold psiSlope
  linarith

/-- One bound on the interface speed and the two drifts along the indicated candidate. -/
def MovingDriftSpeedBoundOn (P : TwoRegionTransmissionProblem1D) (S : Set ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ B : ℝ, (∀ t ∈ S, |P.iface.x0' t| ≤ B) ∧
    (∀ t ∈ S, ∀ x ∈ P.iface.leftOpen t, |P.driftL x t (u x t)| ≤ B) ∧
    (∀ t ∈ S, ∀ x ∈ P.iface.rightOpen t, |P.driftR x t (u x t)| ≤ B)

/-- Uniform effective secant along the reference jet, on both open sides. -/
def MovingPeriodicEffectiveSecant {P : TwoRegionTransmissionProblem1D} {v : ℝ → ℝ → ℝ}
    (V : TwoRegionMovingPeriodicJet1D P.iface v) (r : ℝ) : Prop :=
  (∀ t, ∀ x ∈ P.iface.leftOpen t, ∀ z₁ z₂, z₂ < z₁ →
    r * (z₁ - z₂) ≤ effectiveDifference P.reactionL P.driftL x t z₁ z₂ ((V.space t).uxL x)) ∧
  (∀ t, ∀ x ∈ P.iface.rightOpen t, ∀ z₁ z₂, z₂ < z₁ →
    r * (z₁ - z₂) ≤ effectiveDifference P.reactionR P.driftR x t z₁ z₂ ((V.space t).uxR x))

private theorem psi_operator_lower {I : MovingInterface1D} {d s x t b ν N B : ℝ}
    (hd : 0 < d) (hs : |s| ≤ 1) (hx : x ∈ I.dom.closed)
    (hb : |b| ≤ B) (hvel : |I.x0' t| ≤ B) (hn : ν ≤ N) :
    -(N / d + (2 * B) * (1 + I.dom.length / d)) ≤
      -ν / d + (b - I.x0' t) * psiSlope I d s x t := by
  have hrel := (abs_sub _ _).trans (add_le_add hb hvel)
  have hm := mul_le_mul hrel (psiSlope_bound (t := t) hd hs hx) (abs_nonneg _) ((abs_nonneg _).trans hrel)
  rw [← abs_mul] at hm
  have hneg := neg_le_abs ((b - I.x0' t) * psiSlope I d s x t)
  have hnu := div_le_div_of_nonneg_right hn hd.le
  rw [neg_div]
  nlinarith only [hm, hneg, hnu]

private theorem nonpos_of_small_perturbations {w A : ℝ} (hA : 0 < A)
    (h : ∀ δ : ℝ, 0 < δ → w ≤ δ * A) : w ≤ 0 := by
  by_contra! hpos
  have hh := h (w / (2 * A)) (div_pos hpos (mul_pos (by norm_num) hA))
  have he : w / (2 * A) * A = w / 2 := by field_simp
  linarith

/-- A positive, piecewise quadratic perturbation makes the jump strict in the difference. -/
theorem two_region_moving_periodic_comparison_nonstrict_jump
    {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ} {r : ℝ}
    (U : TwoRegionMovingPeriodicJet1D P.iface u) (V : TwoRegionMovingPeriodicJet1D P.iface v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (ho : MovingPeriodicResidualLE (P := P) U V) (hj : MovingPeriodicJumpLE (P := P) U V)
    (hrate : 0 < r) (heff : MovingPeriodicEffectiveSecant (P := P) V r)
    (hbounded : MovingDriftSpeedBoundOn P univ u) :
    ∀ x ∈ P.iface.dom.closed, ∀ t, u x t ≤ v x t := by
  let I := P.iface
  obtain ⟨d, hd, hclear⟩ := I.exists_uniform_clearance
  obtain ⟨B, hvel, hBL, hBR⟩ := hbounded
  let K := max P.nuL P.nuR / d + (2 * B) * (1 + I.dom.length / d)
  have hK : 0 ≤ K := by
    have hb := (abs_nonneg _).trans (hvel 0 (mem_univ _))
    have hn : 0 ≤ max P.nuL P.nuR := P.hnuL.le.trans (le_max_left ..)
    have hlen := I.dom.length_pos
    dsimp [K]
    positivity
  let C := I.dom.length + (K + 1) / r
  have hp (x t : ℝ) (hx : x ∈ I.dom.closed) : 0 < psi I C d x t := by
    have h := psi_lower (C := C) (t := t) hd hx
    have hq : 0 < (K + 1) / r := div_pos (by linarith) hrate
    dsimp [C] at h
    linarith
  have hrψ (x t : ℝ) (hx : x ∈ I.dom.closed) : K < r * psi I C d x t := by
    have h := mul_le_mul_of_nonneg_left (psi_lower (C := C) (t := t) hd hx) hrate.le
    have he : r * (C - I.dom.length) = K + 1 := by
      dsimp [C]
      field_simp [hrate.ne']
      ring
    rw [he] at h
    linarith
  have hpert (δ : ℝ) (hδ : 0 < δ) : ∀ x ∈ I.dom.closed, ∀ t,
      u x t - v x t ≤ δ * psi I C d x t := by
    let w := fun x t => u x t - v x t - δ * psi I C d x t
    have hc : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (I.dom.closed ×ˢ univ) :=
      (U.continuous.sub V.continuous).sub (continuousOn_const.mul (psi_continuous I C d).continuousOn)
    have hper : ∀ x ∈ I.dom.closed, Periodic (w x) I.T := by
      intro x hx t
      change w x (t + P.iface.T) = w x t
      simp only [w, psi, U.periodic x hx t, V.periodic x hx t, P.iface.periodic t, I]
    obtain ⟨x, hx, t, hm⟩ := exists_periodic_max I.hT hc hper
    have hw : w x t ≤ 0 := by
      by_contra! hpos
      let J := movingWeightedJet (movingSubJet (U.space t) (V.space t)) (psiJet I C d hd.ne' t) 1 δ 0
      have hcross : v x t < u x t := by
        dsimp [w] at hpos
        linarith [mul_pos hδ (hp x t hx)]
      have htm : IsLocalMax (w x) t := (show IsMaxOn (w x) univ t from fun s _ => hm x hx s).isLocalMax univ_mem
      have hA := hrψ x t hx
      have hRW : 0 < r * w x t := mul_pos hrate hpos
      refine moving_max_impossible (P := P) J hx ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro y hy
        change 1 * (u y t - v y t) - 0 - δ * psi I C d y t ≤
          1 * (u x t - v x t) - 0 - δ * psi I C d x t
        simpa only [one_mul, sub_zero] using hm y hy t
      · simpa only [one_mul, sub_zero] using slice_continuous hc (mem_univ t)
      · intro he hh
        subst x
        have hs := psiSlope_outerL hd (hclear t).1
        have hb := ho.outerL_le t
        unfold BoundaryOp1D.evalLeft at hb
        have hn := left_strict_exclusion hl hpos hh
        dsimp [w, J, movingWeightedJet, movingSubJet, psiJet] at hn
        nlinarith only [hb, hn, mul_pos hδ (mul_pos hl.1 (hp I.dom.a t hx)),
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ.le hl.2) hs]
      · intro he hh
        subst x
        have hs := psiSlope_outerR hd (hclear t).2
        have hb := ho.outerR_le t
        unfold BoundaryOp1D.evalRight at hb
        have hn := right_strict_exclusion hr hpos hh
        dsimp [w, J, movingWeightedJet, movingSubJet, psiJet] at hn
        nlinarith only [hb, hn, mul_pos hδ (mul_pos hr.1 (hp I.dom.b t hx)),
          mul_nonneg (mul_nonneg hδ.le hr.2) hs]
      · intro hi hh hhh
        have hdψ := psi_time_deriv C d hd.ne' hi.2.ne
        rw [ite_eq_left hi.2] at hdψ
        have ht := htm.hasDerivAt_eq_zero (((U.timeL t x hi).sub (V.timeL t x hi)).sub (hdψ.const_mul δ))
        have hKψ := psi_operator_lower hd (s := 1) (by norm_num) hx (hBL t (mem_univ _) x hi)
          (hvel t (mem_univ _)) (le_max_left P.nuL P.nuR)
        have hposψ : 0 < r * psi I C d x t - P.nuL / d +
            (P.driftL x t (u x t) - I.x0' t) * psiSlope I d 1 x t := by
          change -K ≤ -P.nuL / d + _ at hKψ
          have hpos' := add_lt_add_of_lt_of_le hA hKψ
          rw [add_neg_cancel, ← add_assoc, sub_eq_add_neg, neg_div] at hpos'
          exact hpos'
        have hb := ho.left_le t x hi
        have hE := heff.1 t x hi _ _ hcross
        unfold TwoRegionTransmissionProblem1D.leftResidual at hb
        unfold effectiveDifference at hE
        dsimp [J, movingWeightedJet, movingSubJet, psiJet] at hh hhh
        have hdif := mul_nonpos_of_nonneg_of_nonpos P.hnuL.le hhh
        have hdrift := congrArg (P.driftL x t (u x t) * ·) hh
        dsimp only [w, I] at hRW hposψ hdif hdrift
        simp only [div_eq_mul_inv] at hposψ hdif
        nlinarith only [hb, hE, hRW, mul_pos hδ hposψ, ht, hdif, hdrift]
      · intro hi hh hhh
        have hdψ := psi_time_deriv C d hd.ne' hi.1.ne'
        rw [ite_eq_right hi.1.not_gt] at hdψ
        have ht := htm.hasDerivAt_eq_zero (((U.timeR t x hi).sub (V.timeR t x hi)).sub (hdψ.const_mul δ))
        have hKψ := psi_operator_lower hd (s := -1) (by norm_num) hx (hBR t (mem_univ _) x hi)
          (hvel t (mem_univ _)) (le_max_right P.nuL P.nuR)
        have hposψ : 0 < r * psi I C d x t - P.nuR / d +
            (P.driftR x t (u x t) - I.x0' t) * psiSlope I d (-1) x t := by
          change -K ≤ -P.nuR / d + _ at hKψ
          have hpos' := add_lt_add_of_lt_of_le hA hKψ
          rw [add_neg_cancel, ← add_assoc, sub_eq_add_neg, neg_div] at hpos'
          exact hpos'
        have hb := ho.right_le t x hi
        have hE := heff.2 t x hi _ _ hcross
        unfold TwoRegionTransmissionProblem1D.rightResidual at hb
        unfold effectiveDifference at hE
        dsimp [J, movingWeightedJet, movingSubJet, psiJet] at hh hhh
        have hdif := mul_nonpos_of_nonneg_of_nonpos P.hnuR.le hhh
        have hdrift := congrArg (P.driftR x t (u x t) * ·) hh
        dsimp only [w, I] at hRW hposψ hdif hdrift
        simp only [div_eq_mul_inv] at hposψ hdif
        nlinarith only [hb, hE, hRW, mul_pos hδ hposψ, ht, hdif, hdrift]
      · have hb := hj t
        unfold TwoRegionTransmissionProblem1D.fluxJumpResidual at hb
        dsimp [J, movingWeightedJet, movingSubJet, psiJet]
        nlinarith only [hb, mul_pos hδ P.hnuL, mul_pos hδ P.hnuR]
    intro y hy s
    have h := (hm y hy s).trans hw
    exact sub_nonpos.mp h
  intro x hx t
  exact sub_nonpos.mp (nonpos_of_small_perturbations (hp x t hx) (fun δ hδ => hpert δ hδ x hx t))

/-- Uniqueness in the transmission solution class having a uniform effective rate. -/
def IsMovingUniformPeriodicSolution (P : TwoRegionTransmissionProblem1D) (r : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ J : TwoRegionMovingPeriodicJet1D P.iface u,
    (∀ t, ∀ x ∈ P.iface.leftOpen t,
      P.leftResidual x t (u x t) (J.utL x t) ((J.space t).uxL x) ((J.space t).uxxL x) = 0) ∧
    (∀ t, ∀ x ∈ P.iface.rightOpen t,
      P.rightResidual x t (u x t) (J.utR x t) ((J.space t).uxR x) ((J.space t).uxxR x) = 0) ∧
    (∀ t, P.bcLeft.evalLeft (u P.iface.dom.a t) (J.space t).uxOuterL t = 0) ∧
    (∀ t, P.bcRight.evalRight (u P.iface.dom.b t) (J.space t).uxOuterR t = 0) ∧
    (∀ t, P.fluxJumpResidual (J.space t).uxIfaceL (J.space t).uxIfaceR t = 0) ∧
    MovingPeriodicEffectiveSecant (P := P) J r

private def negMovingProblem (P : TwoRegionTransmissionProblem1D) : TwoRegionTransmissionProblem1D :=
  { P with
    driftL := fun x t z => P.driftL x t (-z)
    driftR := fun x t z => P.driftR x t (-z)
    reactionL := fun x t z => -P.reactionL x t (-z)
    reactionR := fun x t z => -P.reactionR x t (-z)
    sourceL := fun x t => -P.sourceL x t
    sourceR := fun x t => -P.sourceR x t
    bcLeft := negBoundary P.bcLeft
    bcRight := negBoundary P.bcRight
    fluxJumpTarget := fun t => -P.fluxJumpTarget t }

private def negMovingSpace {I t f} (J : TwoRegionMovingSpaceJet1D I t f) :
    TwoRegionMovingSpaceJet1D I t (fun x => -f x) where
  uxL x := -J.uxL x
  uxxL x := -J.uxxL x
  uxR x := -J.uxR x
  uxxR x := -J.uxxR x
  uxIfaceL := -J.uxIfaceL
  uxIfaceR := -J.uxIfaceR
  uxOuterL := -J.uxOuterL
  uxOuterR := -J.uxOuterR
  spaceL x hx := ⟨(J.spaceL x hx).1.neg, (J.spaceL x hx).2.neg⟩
  spaceR x hx := ⟨(J.spaceR x hx).1.neg, (J.spaceR x hx).2.neg⟩
  ifaceL := J.ifaceL.neg
  ifaceR := J.ifaceR.neg
  outerL := J.outerL.neg
  outerR := J.outerR.neg

private def negMovingPeriodic {I u} (J : TwoRegionMovingPeriodicJet1D I u) :
    TwoRegionMovingPeriodicJet1D I (fun x t => -u x t) where
  continuous := J.continuous.neg
  periodic x hx t := congrArg Neg.neg (J.periodic x hx t)
  space t := negMovingSpace (J.space t)
  utL x t := -J.utL x t
  utR x t := -J.utR x t
  timeL t x hx := (J.timeL t x hx).neg
  timeR t x hx := (J.timeR t x hx).neg

/-- Sign reversal permits the same reference gradient and the same drift bound in both orders. -/
theorem two_region_moving_periodic_uniqueness
    {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ} {r : ℝ}
    (hu : IsTwoRegionPeriodicSolution P u) (hv : IsMovingUniformPeriodicSolution P r v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hrate : 0 < r) (hbu : MovingDriftSpeedBoundOn P univ u) :
    ∀ x ∈ P.iface.dom.closed, ∀ t, u x t = v x t := by
  obtain ⟨U, huL, huR, hua, hub, huJ⟩ := hu
  obtain ⟨V, hvL, hvR, hva, hvb, hvJ, hvE⟩ := hv
  have hUV : MovingPeriodicResidualLE (P := P) U V := ⟨fun t x hx => ((huL t x hx).trans (hvL t x hx).symm).le,
    fun t x hx => ((huR t x hx).trans (hvR t x hx).symm).le,
    fun t => ((hua t).trans (hva t).symm).le, fun t => ((hub t).trans (hvb t).symm).le⟩
  have hVU : MovingPeriodicResidualLE (P := P) V U :=
    ⟨fun t x hx => ((hvL t x hx).trans (huL t x hx).symm).le,
      fun t x hx => ((hvR t x hx).trans (huR t x hx).symm).le,
      fun t => ((hva t).trans (hua t).symm).le, fun t => ((hvb t).trans (hub t).symm).le⟩
  let U' := negMovingPeriodic U
  let V' := negMovingPeriodic V
  have hn : MovingPeriodicResidualLE (P := negMovingProblem P) U' V' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t x hx
      have H := hVU.left_le t x hx
      unfold TwoRegionTransmissionProblem1D.leftResidual at H ⊢
      simp only [U', V', negMovingProblem, negMovingPeriodic, negMovingSpace, neg_neg]
      linarith only [H]
    · intro t x hx
      have H := hVU.right_le t x hx
      unfold TwoRegionTransmissionProblem1D.rightResidual at H ⊢
      simp only [U', V', negMovingProblem, negMovingPeriodic, negMovingSpace, neg_neg]
      linarith only [H]
    · intro t
      change (negBoundary P.bcLeft).evalLeft (-u P.iface.dom.a t) (-(U.space t).uxOuterL) t ≤
        (negBoundary P.bcLeft).evalLeft (-v P.iface.dom.a t) (-(V.space t).uxOuterL) t
      simpa only [neg_evalLeft, neg_le_neg_iff] using hVU.outerL_le t
    · intro t
      change (negBoundary P.bcRight).evalRight (-u P.iface.dom.b t) (-(U.space t).uxOuterR) t ≤
        (negBoundary P.bcRight).evalRight (-v P.iface.dom.b t) (-(V.space t).uxOuterR) t
      simpa only [neg_evalRight, neg_le_neg_iff] using hVU.outerR_le t
  have hnj : MovingPeriodicJumpLE (P := negMovingProblem P) U' V' := by
    intro t
    have H := (huJ t).trans (hvJ t).symm
    unfold TwoRegionTransmissionProblem1D.fluxJumpResidual at H ⊢
    simp only [U', V', negMovingProblem, negMovingPeriodic, negMovingSpace]
    linarith only [H]
  have hne : MovingPeriodicEffectiveSecant (P := negMovingProblem P) V' r := by
    constructor <;> intro t x hx z₁ z₂ h
    · have H := hvE.1 t x hx (-z₂) (-z₁) (neg_lt_neg h)
      unfold effectiveDifference at H ⊢
      simp only [V', negMovingProblem, negMovingPeriodic, negMovingSpace]
      linarith only [H]
    · have H := hvE.2 t x hx (-z₂) (-z₁) (neg_lt_neg h)
      unfold effectiveDifference at H ⊢
      simp only [V', negMovingProblem, negMovingPeriodic, negMovingSpace]
      linarith only [H]
  have hnb : MovingDriftSpeedBoundOn (negMovingProblem P) univ (fun x t => -u x t) := by
    simpa only [MovingDriftSpeedBoundOn, negMovingProblem, neg_neg] using hbu
  intro x hx t
  exact le_antisymm
    (two_region_moving_periodic_comparison_nonstrict_jump U V hl hr hUV
      (fun s => ((hvJ s).trans (huJ s).symm).le) hrate hvE hbu x hx t)
    (neg_le_neg_iff.mp (two_region_moving_periodic_comparison_nonstrict_jump (P := negMovingProblem P)
      U' V' hl hr hn hnj hrate hne hnb x hx t))

theorem two_region_moving_periodic_enclosure
    {P : TwoRegionTransmissionProblem1D} {lo u hi : ℝ → ℝ → ℝ} {r : ℝ}
    (L : TwoRegionMovingPeriodicJet1D P.iface lo) (U : TwoRegionMovingPeriodicJet1D P.iface u)
    (H : TwoRegionMovingPeriodicJet1D P.iface hi)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (hlo : MovingPeriodicResidualLE (P := P) L U) (hhi : MovingPeriodicResidualLE (P := P) U H)
    (hjlo : MovingPeriodicJumpLE (P := P) L U) (hjhi : MovingPeriodicJumpLE (P := P) U H)
    (hrate : 0 < r) (heU : MovingPeriodicEffectiveSecant (P := P) U r)
    (heH : MovingPeriodicEffectiveSecant (P := P) H r)
    (hbL : MovingDriftSpeedBoundOn P univ lo) (hbU : MovingDriftSpeedBoundOn P univ u) :
    ∀ x ∈ P.iface.dom.closed, ∀ t, lo x t ≤ u x t ∧ u x t ≤ hi x t :=
  fun x hx t => ⟨two_region_moving_periodic_comparison_nonstrict_jump L U hl hr hlo hjlo hrate heU hbL x hx t,
    two_region_moving_periodic_comparison_nonstrict_jump U H hl hr hhi hjhi hrate heH hbU x hx t⟩

structure MovingWindowResidualLE {P : TwoRegionTransmissionProblem1D} {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : TwoRegionMovingWindowJet1D P.iface t0 t1 u)
    (V : TwoRegionMovingWindowJet1D P.iface t0 t1 v) : Prop where
  left_le : ∀ t (ht : t ∈ Ioc t0 t1), ∀ x ∈ P.iface.leftOpen t,
    P.leftResidual x t (u x t) (U.utL x t) ((U.space t ht).uxL x) ((U.space t ht).uxxL x) ≤
      P.leftResidual x t (v x t) (V.utL x t) ((V.space t ht).uxL x) ((V.space t ht).uxxL x)
  right_le : ∀ t (ht : t ∈ Ioc t0 t1), ∀ x ∈ P.iface.rightOpen t,
    P.rightResidual x t (u x t) (U.utR x t) ((U.space t ht).uxR x) ((U.space t ht).uxxR x) ≤
      P.rightResidual x t (v x t) (V.utR x t) ((V.space t ht).uxR x) ((V.space t ht).uxxR x)
  outerL_le : ∀ t (ht : t ∈ Ioc t0 t1), P.bcLeft.evalLeft (u P.iface.dom.a t) (U.space t ht).uxOuterL t ≤
    P.bcLeft.evalLeft (v P.iface.dom.a t) (V.space t ht).uxOuterL t
  outerR_le : ∀ t (ht : t ∈ Ioc t0 t1), P.bcRight.evalRight (u P.iface.dom.b t) (U.space t ht).uxOuterR t ≤
    P.bcRight.evalRight (v P.iface.dom.b t) (V.space t ht).uxOuterR t

def MovingWindowJumpLE {P : TwoRegionTransmissionProblem1D} {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ}
    (U : TwoRegionMovingWindowJet1D P.iface t0 t1 u)
    (V : TwoRegionMovingWindowJet1D P.iface t0 t1 v) : Prop :=
  ∀ t (ht : t ∈ Ioc t0 t1), P.fluxJumpResidual (V.space t ht).uxIfaceL (V.space t ht).uxIfaceR t ≤
    P.fluxJumpResidual (U.space t ht).uxIfaceL (U.space t ht).uxIfaceR t

/-- The window estimate only uses the effective rate at crossings of the two states. -/
def MovingWindowEffectiveSecant {P : TwoRegionTransmissionProblem1D} {t0 t1 : ℝ} {v : ℝ → ℝ → ℝ}
    (V : TwoRegionMovingWindowJet1D P.iface t0 t1 v) (u : ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ t (ht : t ∈ Ioc t0 t1), ∀ x ∈ P.iface.leftOpen t, v x t < u x t →
    r * (u x t - v x t) ≤ effectiveDifference P.reactionL P.driftL x t (u x t) (v x t) ((V.space t ht).uxL x)) ∧
  (∀ t (ht : t ∈ Ioc t0 t1), ∀ x ∈ P.iface.rightOpen t, v x t < u x t →
    r * (u x t - v x t) ≤ effectiveDifference P.reactionR P.driftR x t (u x t) (v x t) ((V.space t ht).uxR x))

/-- No bounded-drift or speed assumption is needed when the jump and Robin conditions are strict. -/
theorem two_region_moving_window_comparison_strict_jump
    {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ} {t0 t1 r : ℝ}
    (U : TwoRegionMovingWindowJet1D P.iface t0 t1 u) (V : TwoRegionMovingWindowJet1D P.iface t0 t1 v)
    (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
    (ho : MovingWindowResidualLE (P := P) U V) (heff : MovingWindowEffectiveSecant (P := P) V u r)
    (hj : ∀ t (ht : t ∈ Ioc t0 t1), P.fluxJumpResidual (V.space t ht).uxIfaceL (V.space t ht).uxIfaceR t <
      P.fluxJumpResidual (U.space t ht).uxIfaceL (U.space t ht).uxIfaceR t)
    (h0 : ∀ x ∈ P.iface.dom.closed, u x t0 ≤ v x t0) :
    ∀ x ∈ P.iface.dom.closed, ∀ t ∈ Icc t0 t1, u x t ≤ v x t := by
  intro y hy s hs
  by_contra! hbad
  let e := fun t => Real.exp ((r - 1) * (t - t0))
  let w := fun p : ℝ × ℝ => e p.2 * (u p.1 p.2 - v p.1 p.2)
  let S := P.iface.dom.closed ×ˢ Icc t0 t1
  have he : Continuous (fun p : ℝ × ℝ => e p.2) := by dsimp [e]; fun_prop
  have hc : ContinuousOn w S := he.continuousOn.mul (U.continuous.sub V.continuous)
  obtain ⟨⟨x, t⟩, hxt, hm⟩ := (show IsCompact S from isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(y, s), ⟨hy, hs⟩⟩ hc
  have hx : x ∈ P.iface.dom.closed := hxt.1
  have ht : t ∈ Icc t0 t1 := hxt.2
  have hpy : 0 < w (y, s) := mul_pos (Real.exp_pos _) (sub_pos.mpr hbad)
  have hp : 0 < w (x, t) := hpy.trans_le (hm (show (y, s) ∈ S from ⟨hy, hs⟩))
  have hcross : v x t < u x t := sub_pos.mp (pos_of_mul_pos_right hp (Real.exp_pos _).le)
  have ht' : t ∈ Ioc t0 t1 := ⟨lt_of_le_of_ne ht.1 (fun h => by
    subst t
    exact (not_lt_of_ge (h0 x hx)) hcross), ht.2⟩
  let J := movingSubJet (U.space t ht') (V.space t ht')
  have hmx : IsMaxOn (fun z => u z t - v z t) P.iface.dom.closed x := by
    intro z hz
    have H : w (z, t) ≤ w (x, t) := hm (show (z,t) ∈ S from ⟨hz, ht⟩)
    exact (mul_le_mul_iff_right₀ (Real.exp_pos ((r - 1) * (t - t0)))).mp H
  have hmt : IsMaxOn (fun z => w (x, z)) (Icc t0 t) t := fun z hz => hm ⟨hx, hz.1, hz.2.trans ht.2⟩
  have htime {d : ℝ} (hd : HasDerivWithinAt (fun z => u x z - v x z) d (Icc t0 t1) t) :
      0 ≤ (r - 1) * (u x t - v x t) + d := by
    have H := (expRate_deriv (r - 1) t0 t).hasDerivWithinAt.mul hd
    have hn := maxOn_right_deriv ht'.1 hmt (H.mono (Icc_subset_Icc_right ht.2))
    have H' : 0 ≤ e t * ((r - 1) * (u x t - v x t) + d) := by
      dsimp [e]
      nlinarith only [hn]
    exact nonneg_of_mul_nonneg_right H' (Real.exp_pos _)
  apply moving_max_impossible (P := P) J hx hmx
    (slice_continuous (f := fun x t => u x t - v x t) (U.continuous.sub V.continuous) ht)
  · intro hx' hd
    subst x
    have hb := ho.outerL_le t ht'
    unfold BoundaryOp1D.evalLeft at hb
    have H := left_strict_exclusion hl (sub_pos.mpr hcross) hd
    dsimp [J, movingSubJet] at H
    linarith
  · intro hx' hd
    subst x
    have hb := ho.outerR_le t ht'
    unfold BoundaryOp1D.evalRight at hb
    have H := right_strict_exclusion hr (sub_pos.mpr hcross) hd
    dsimp [J, movingSubJet] at H
    linarith
  · intro hi hh hhh
    have hB := ho.left_le t ht' x hi
    have hE := heff.1 t ht' x hi hcross
    have hd := htime ((U.timeL t ht' x hi).sub (V.timeL t ht' x hi))
    unfold TwoRegionTransmissionProblem1D.leftResidual at hB
    unfold effectiveDifference at hE
    dsimp [J, movingSubJet] at hh hhh
    nlinarith only [hB, hE, hd, sub_pos.mpr hcross, mul_nonpos_of_nonneg_of_nonpos P.hnuL.le hhh,
      congrArg (P.driftL x t (u x t) * ·) hh]
  · intro hi hh hhh
    have hB := ho.right_le t ht' x hi
    have hE := heff.2 t ht' x hi hcross
    have hd := htime ((U.timeR t ht' x hi).sub (V.timeR t ht' x hi))
    unfold TwoRegionTransmissionProblem1D.rightResidual at hB
    unfold effectiveDifference at hE
    dsimp [J, movingSubJet] at hh hhh
    nlinarith only [hB, hE, hd, sub_pos.mpr hcross, mul_nonpos_of_nonneg_of_nonpos P.hnuR.le hhh,
      congrArg (P.driftR x t (u x t) * ·) hh]
  · have hb := hj t ht'
    unfold TwoRegionTransmissionProblem1D.fluxJumpResidual at hb
    dsimp [J, movingSubJet]
    linarith

private theorem barrier_left_sign {B : BoundaryOp1D} (hB : B.IsOutwardNonneg)
    {p d : ℝ} (hp : 0 < p) (hd : d < 0) : 0 < B.alpha * p - B.beta * d := by
  rcases hB.1.eq_or_lt with h | h
  · have hb : 0 < B.beta := by linarith [hB.2.2]
    rw [← h, zero_mul, zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hb hd)
  · exact left_strict_exclusion ⟨h, hB.2.1⟩ hp hd.le

private theorem barrier_right_sign {B : BoundaryOp1D} (hB : B.IsOutwardNonneg)
    {p d : ℝ} (hp : 0 < p) (hd : 0 < d) : 0 < B.alpha * p + B.beta * d := by
  rcases hB.1.eq_or_lt with h | h
  · have hb : 0 < B.beta := by linarith [hB.2.2]
    rw [← h, zero_mul, zero_add]
    exact mul_pos hb hd
  · exact right_strict_exclusion ⟨h, hB.2.1⟩ hp hd.le

private theorem moving_window_upper_bound
    {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ} {t0 t1 r M : ℝ}
    (U : TwoRegionMovingWindowJet1D P.iface t0 t1 u) (V : TwoRegionMovingWindowJet1D P.iface t0 t1 v)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (ho : MovingWindowResidualLE (P := P) U V) (hj : MovingWindowJumpLE (P := P) U V)
    (heff : MovingWindowEffectiveSecant (P := P) V u r)
    (hb : MovingDriftSpeedBoundOn P (Ioc t0 t1) u) (hM : 0 ≤ M)
    (h0 : ∀ x ∈ P.iface.dom.closed, u x t0 - v x t0 ≤ M) :
    ∀ x ∈ P.iface.dom.closed, ∀ t ∈ Icc t0 t1, Real.exp (r * (t - t0)) * (u x t - v x t) ≤ M := by
  obtain ⟨d₀, hd₀, hclear⟩ := P.iface.exists_uniform_clearance
  let d := d₀ / 2
  have hd : 0 < d := half_pos hd₀
  obtain ⟨B, hvel, hBL, hBR⟩ := hb
  let K₀ := max P.nuL P.nuR / d + 2 * B * (1 + P.iface.dom.length / d)
  let K := max K₀ 0 + 1
  have hK : 0 < K := lt_add_of_le_of_pos (le_max_right ..) zero_lt_one
  have hKK : K₀ < K := lt_add_of_le_of_pos (le_max_left ..) zero_lt_one
  let C := P.iface.dom.length + 1
  have hp (x t : ℝ) (hx : x ∈ P.iface.dom.closed) : 1 ≤ psi P.iface C d x t := by
    have H := psi_lower (C := C) (t := t) hd hx
    dsimp [C] at H
    linarith
  let e := fun t => Real.exp (r * (t - t0))
  have he (t : ℝ) : 0 < e t := Real.exp_pos _
  intro y hy s hs
  suffices H : e s * (u y s - v y s) - M ≤ 0 by linarith
  have hψpos : 0 < psi P.iface C d y s := zero_lt_one.trans_le (hp y s hy)
  apply nonpos_of_small_perturbations (mul_pos (Real.exp_pos (K * (s - t0))) hψpos)
  intro δ hδ
  let q := fun t => δ * Real.exp (K * (t - t0))
  have hq (t : ℝ) : 0 < q t := mul_pos hδ (Real.exp_pos _)
  let w := fun x t => e t * (u x t - v x t) - M - q t * psi P.iface C d x t
  let S := P.iface.dom.closed ×ˢ Icc t0 t1
  have hc : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S := by
    refine (((?_ : Continuous (fun p : ℝ × ℝ => e p.2)).continuousOn.mul
      (U.continuous.sub V.continuous)).sub continuousOn_const).sub
      ((?_ : Continuous (fun p : ℝ × ℝ => q p.2)).continuousOn.mul (psi_continuous _ _ _).continuousOn)
    · dsimp [e]; fun_prop
    · dsimp [q]; fun_prop
  obtain ⟨⟨x, t⟩, hxt, hm⟩ := (show IsCompact S from isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(y, s), ⟨hy, hs⟩⟩ hc
  have hx : x ∈ P.iface.dom.closed := hxt.1
  have ht : t ∈ Icc t0 t1 := hxt.2
  have hmax : w x t ≤ 0 := by
    by_contra! hpos
    have hcross : v x t < u x t := by
      by_contra! hneg
      have H := mul_nonpos_of_nonneg_of_nonpos (he t).le (sub_nonpos.mpr hneg)
      have Hψ := mul_pos (hq t) (show 0 < psi P.iface C d x t by linarith [hp x t hx])
      dsimp only [w] at hpos
      linarith only [hpos, H, Hψ, hM]
    have ht' : t ∈ Ioc t0 t1 := by
      refine ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩
      intro eqt
      subst t
      have He : e t0 = 1 := by simp [e]
      have Hψ := mul_pos (hq t0) (show 0 < psi P.iface C d x t0 by linarith [hp x t0 hx])
      dsimp only [w] at hpos
      rw [He, one_mul] at hpos
      linarith only [hpos, Hψ, h0 x hx]
    let J := movingWeightedJet (movingSubJet (U.space t ht') (V.space t ht'))
      (psiJet P.iface C d hd.ne' t) (e t) (q t) M
    have hmt : IsMaxOn (w x) (Icc t0 t) t := fun z hz => hm (show (x,z) ∈ S from ⟨hx, hz.1, hz.2.trans ht.2⟩)
    have htime {dt dp : ℝ}
        (hdt : HasDerivWithinAt (fun z => u x z - v x z) dt (Icc t0 t1) t)
        (hψ : HasDerivAt (psi P.iface C d x) dp t) :
        0 ≤ r * e t * (u x t - v x t) + e t * dt - (K * q t * psi P.iface C d x t + q t * dp) := by
      have hq' := (expRate_deriv K t0 t).const_mul δ
      have hqeq : δ * (K * Real.exp (K * (t - t0))) = K * q t := by dsimp [q]; ring
      rw [hqeq] at hq'
      have H := ((((expRate_deriv r t0 t).hasDerivWithinAt.mul hdt).sub_const M).sub
        (hq'.hasDerivWithinAt.mul hψ.hasDerivWithinAt))
      exact maxOn_right_deriv ht'.1 hmt (H.mono (Icc_subset_Icc_right ht.2))
    have hKψ : K₀ < K * psi P.iface C d x t := hKK.trans_le (le_mul_of_one_le_right hK.le (hp x t hx))
    apply moving_max_impossible (P := P) J hx
      (fun z hz => hm (show (z,t) ∈ S from ⟨hz, ht⟩)) (slice_continuous hc ht)
    · intro hxa hJ
      subst x
      have hb₀ := ho.outerL_le t ht'
      unfold BoundaryOp1D.evalLeft at hb₀
      have hdL : psiSlope P.iface d 1 P.iface.dom.a t < 0 := by
        have hsL := (div_lt_iff₀ hd).mpr (show P.iface.dom.a - P.iface.x0 t < -1 * d by
          have hh := (hclear t).1
          unfold MovingInterface1D.leftLen at hh
          dsimp [d]
          linarith)
        unfold psiSlope
        linarith
      have H := left_robin_exclusion hl hpos hJ
      have hψ := barrier_left_sign hl (show 0 < psi P.iface C d P.iface.dom.a t by linarith [hp _ t hx]) hdL
      dsimp only [w, J, movingWeightedJet, movingSubJet, psiJet] at H
      have hBd : P.bcLeft.alpha * (u P.iface.dom.a t - v P.iface.dom.a t) -
          P.bcLeft.beta * ((U.space t ht').uxOuterL - (V.space t ht').uxOuterL) ≤ 0 := by linarith only [hb₀]
      nlinarith only [H, mul_nonpos_of_nonneg_of_nonpos (he t).le hBd, mul_nonneg hl.1 hM, mul_pos (hq t) hψ]
    · intro hxb hJ
      subst x
      have hb₀ := ho.outerR_le t ht'
      unfold BoundaryOp1D.evalRight at hb₀
      have hdR : 0 < psiSlope P.iface d (-1) P.iface.dom.b t := by
        have hsR := (lt_div_iff₀ hd).mpr (show 1 * d < P.iface.dom.b - P.iface.x0 t by
          have hh := (hclear t).2
          unfold MovingInterface1D.rightLen at hh
          dsimp [d]
          linarith)
        unfold psiSlope
        linarith
      have H := right_robin_exclusion hr hpos hJ
      have hψ := barrier_right_sign hr (show 0 < psi P.iface C d P.iface.dom.b t by linarith [hp _ t hx]) hdR
      dsimp only [w, J, movingWeightedJet, movingSubJet, psiJet] at H
      have hBd : P.bcRight.alpha * (u P.iface.dom.b t - v P.iface.dom.b t) +
          P.bcRight.beta * ((U.space t ht').uxOuterR - (V.space t ht').uxOuterR) ≤ 0 := by linarith only [hb₀]
      nlinarith only [H, mul_nonpos_of_nonneg_of_nonpos (he t).le hBd, mul_nonneg hr.1 hM, mul_pos (hq t) hψ]
    · intro hi hJ hJJ
      have hψ := psi_time_deriv C d hd.ne' hi.2.ne
      rw [ite_eq_left hi.2] at hψ
      have hdt := htime ((U.timeL t ht' x hi).sub (V.timeL t ht' x hi)) hψ
      have hb₀ := ho.left_le t ht' x hi
      have hE := heff.1 t ht' x hi hcross
      unfold TwoRegionTransmissionProblem1D.leftResidual at hb₀
      unfold effectiveDifference at hE
      have hlin : r * (u x t - v x t) + (U.utL x t - V.utL x t) -
          P.nuL * ((U.space t ht').uxxL x - (V.space t ht').uxxL x) +
          P.driftL x t (u x t) * ((U.space t ht').uxL x - (V.space t ht').uxL x) ≤ 0 := by
        linarith only [hb₀, hE]
      have Hψ := psi_operator_lower hd (s := 1) (by norm_num) hx (hBL t ht' x hi) (hvel t ht') (le_max_left P.nuL P.nuR)
      change -K₀ ≤ -P.nuL / d + _ at Hψ
      have hposψ := add_lt_add_of_lt_of_le hKψ Hψ
      rw [add_neg_cancel] at hposψ
      dsimp only [J, movingWeightedJet, movingSubJet, psiJet] at hJ hJJ
      simp only [div_eq_mul_inv, one_mul] at hJJ hposψ
      nlinarith only [hdt, mul_nonpos_of_nonneg_of_nonpos (he t).le hlin, mul_pos (hq t) hposψ,
        mul_nonpos_of_nonneg_of_nonpos P.hnuL.le hJJ, congrArg (P.driftL x t (u x t) * ·) hJ]
    · intro hi hJ hJJ
      have hψ := psi_time_deriv C d hd.ne' hi.1.ne'
      rw [ite_eq_right hi.1.not_gt] at hψ
      have hdt := htime ((U.timeR t ht' x hi).sub (V.timeR t ht' x hi)) hψ
      have hb₀ := ho.right_le t ht' x hi
      have hE := heff.2 t ht' x hi hcross
      unfold TwoRegionTransmissionProblem1D.rightResidual at hb₀
      unfold effectiveDifference at hE
      have hlin : r * (u x t - v x t) + (U.utR x t - V.utR x t) -
          P.nuR * ((U.space t ht').uxxR x - (V.space t ht').uxxR x) +
          P.driftR x t (u x t) * ((U.space t ht').uxR x - (V.space t ht').uxR x) ≤ 0 := by
        linarith only [hb₀, hE]
      have Hψ := psi_operator_lower hd (s := -1) (by norm_num) hx (hBR t ht' x hi) (hvel t ht') (le_max_right P.nuL P.nuR)
      change -K₀ ≤ -P.nuR / d + _ at Hψ
      have hposψ := add_lt_add_of_lt_of_le hKψ Hψ
      rw [add_neg_cancel] at hposψ
      dsimp only [J, movingWeightedJet, movingSubJet, psiJet] at hJ hJJ
      simp only [div_eq_mul_inv, one_mul] at hJJ hposψ
      nlinarith only [hdt, mul_nonpos_of_nonneg_of_nonpos (he t).le hlin, mul_pos (hq t) hposψ,
        mul_nonpos_of_nonneg_of_nonpos P.hnuR.le hJJ, congrArg (P.driftR x t (u x t) * ·) hJ]
    · have hJ := hj t ht'
      unfold TwoRegionTransmissionProblem1D.fluxJumpResidual at hJ
      have H : 0 ≤ P.nuR * ((U.space t ht').uxIfaceR - (V.space t ht').uxIfaceR) -
          P.nuL * ((U.space t ht').uxIfaceL - (V.space t ht').uxIfaceL) := by linarith only [hJ]
      dsimp only [J, movingWeightedJet, movingSubJet, psiJet]
      nlinarith only [mul_nonneg (he t).le H, mul_pos (hq t) P.hnuL, mul_pos (hq t) P.hnuR]
  have H := (hm (show (y,s) ∈ S from ⟨hy, hs⟩)).trans hmax
  dsimp only [w] at H
  rw [← mul_assoc]
  exact sub_nonpos.mp H

/-- Ordered transmission jumps need not be strict for finite-window comparison. -/
theorem two_region_moving_window_comparison_nonstrict_jump
    {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ} {t0 t1 r : ℝ}
    (U : TwoRegionMovingWindowJet1D P.iface t0 t1 u) (V : TwoRegionMovingWindowJet1D P.iface t0 t1 v)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (ho : MovingWindowResidualLE (P := P) U V) (hj : MovingWindowJumpLE (P := P) U V)
    (heff : MovingWindowEffectiveSecant (P := P) V u r)
    (hb : MovingDriftSpeedBoundOn P (Ioc t0 t1) u)
    (h0 : ∀ x ∈ P.iface.dom.closed, u x t0 ≤ v x t0) :
    ∀ x ∈ P.iface.dom.closed, ∀ t ∈ Icc t0 t1, u x t ≤ v x t := by
  intro x hx t ht
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (moving_window_upper_bound U V hl hr ho hj heff hb le_rfl (fun y hy => sub_nonpos.mpr (h0 y hy)) x hx t ht)
    (Real.exp_pos _))

/-- Two transmission candidates with identical residuals, boundary data and flux jump contract. -/
theorem two_region_moving_window_exp_contraction
    {P : TwoRegionTransmissionProblem1D} {u v : ℝ → ℝ → ℝ} {t0 t1 r M : ℝ}
    (U : TwoRegionMovingWindowJet1D P.iface t0 t1 u) (V : TwoRegionMovingWindowJet1D P.iface t0 t1 v)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (huv : MovingWindowResidualLE (P := P) U V) (hvu : MovingWindowResidualLE (P := P) V U)
    (hjuv : MovingWindowJumpLE (P := P) U V) (hjvu : MovingWindowJumpLE (P := P) V U)
    (heuv : MovingWindowEffectiveSecant (P := P) V u r) (hevu : MovingWindowEffectiveSecant (P := P) U v r)
    (hbu : MovingDriftSpeedBoundOn P (Ioc t0 t1) u) (hbv : MovingDriftSpeedBoundOn P (Ioc t0 t1) v)
    (h0 : ∀ x ∈ P.iface.dom.closed, |u x t0 - v x t0| ≤ M) :
    ∀ x ∈ P.iface.dom.closed, ∀ t ∈ Icc t0 t1, |u x t - v x t| ≤ M * Real.exp (-r * (t - t0)) := by
  have ha : P.iface.dom.a ∈ P.iface.dom.closed := ⟨le_rfl, P.iface.dom.hab.le⟩
  have hM := (abs_nonneg _).trans (h0 _ ha)
  intro x hx t ht
  apply abs_bound_of_scaled
  · exact moving_window_upper_bound U V hl hr huv hjuv heuv hbu hM
      (fun y hy => (le_abs_self _).trans (h0 y hy)) x hx t ht
  · rw [neg_sub]
    exact moving_window_upper_bound V U hl hr hvu hjvu hevu hbv hM
      (fun y hy => (le_abs_self _).trans (by rw [abs_sub_comm]; exact h0 y hy)) x hx t ht

theorem two_region_moving_window_enclosure
    {P : TwoRegionTransmissionProblem1D} {lo u hi : ℝ → ℝ → ℝ} {t0 t1 r : ℝ}
    (L : TwoRegionMovingWindowJet1D P.iface t0 t1 lo)
    (U : TwoRegionMovingWindowJet1D P.iface t0 t1 u)
    (H : TwoRegionMovingWindowJet1D P.iface t0 t1 hi)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (hlo : MovingWindowResidualLE (P := P) L U) (hhi : MovingWindowResidualLE (P := P) U H)
    (hjlo : MovingWindowJumpLE (P := P) L U) (hjhi : MovingWindowJumpLE (P := P) U H)
    (heU : MovingWindowEffectiveSecant (P := P) U lo r)
    (heH : MovingWindowEffectiveSecant (P := P) H u r)
    (hbL : MovingDriftSpeedBoundOn P (Ioc t0 t1) lo) (hbU : MovingDriftSpeedBoundOn P (Ioc t0 t1) u)
    (h0L : ∀ x ∈ P.iface.dom.closed, lo x t0 ≤ u x t0)
    (h0H : ∀ x ∈ P.iface.dom.closed, u x t0 ≤ hi x t0) :
    ∀ x ∈ P.iface.dom.closed, ∀ t ∈ Icc t0 t1, lo x t ≤ u x t ∧ u x t ≤ hi x t :=
  fun x hx t ht => ⟨two_region_moving_window_comparison_nonstrict_jump L U hl hr hlo hjlo heU hbL h0L x hx t ht,
    two_region_moving_window_comparison_nonstrict_jump U H hl hr hhi hjhi heH hbU h0H x hx t ht⟩

end

end M8aRobinQL

