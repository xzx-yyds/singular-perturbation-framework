/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.CoupledRoots.Core

/-! Single-corner comparison and Green iteration for scalar Dirichlet equations. -/

namespace M8bCoupledRoots

open M7a1D Set
open scoped Topology

/-- Two open-side second-order jets and the one-sided slopes at a common point.
The function is continuous on the whole closed interval. -/
structure SingleCornerJet (D : Domain1D) (t : ℝ) (w : ℝ → ℝ) where
  continuousOn : ContinuousOn w D.closed
  fxL : ℝ → ℝ
  fxR : ℝ → ℝ
  fxxL : ℝ → ℝ
  fxxR : ℝ → ℝ
  left_deriv : ∀ x ∈ Ioo D.a t, HasDerivAt w (fxL x) x ∧ HasDerivAt fxL (fxxL x) x
  right_deriv : ∀ x ∈ Ioo t D.b, HasDerivAt w (fxR x) x ∧ HasDerivAt fxR (fxxR x) x
  left_trace : HasDerivWithinAt w (fxL t) (Icc D.a t) t
  right_trace : HasDerivWithinAt w (fxR t) (Icc t D.b) t

namespace SingleCornerJet

/-- A smooth jet can use any point strictly inside the interval as its split. -/
def ofStrongSpaceC2On {D : Domain1D} {t : ℝ} {w : ℝ → ℝ}
    (J : StrongSpaceC2On D w) (ht : t ∈ D.interior) : SingleCornerJet D t w where
  continuousOn := J.continuousOn
  fxL := J.fx
  fxR := J.fx
  fxxL := J.fxx
  fxxR := J.fxx
  left_deriv x hx := J.toSpaceJet2On.interior_deriv x ⟨hx.1, hx.2.trans ht.2⟩
  right_deriv x hx := J.toSpaceJet2On.interior_deriv x ⟨ht.1.trans hx.1, hx.2⟩
  left_trace := (J.deriv t (Ioo_subset_Icc_self ht)).mono
    (fun _ hx => ⟨hx.1, hx.2.trans ht.2.le⟩)
  right_trace := (J.deriv t (Ioo_subset_Icc_self ht)).mono
    (fun _ hx => ⟨ht.1.le.trans hx.1, hx.2⟩)

/-- Subtraction of jets split at the same point. -/
def sub {D : Domain1D} {t : ℝ} {u v : ℝ → ℝ}
    (U : SingleCornerJet D t u) (V : SingleCornerJet D t v) :
    SingleCornerJet D t (fun x => u x - v x) where
  continuousOn := U.continuousOn.sub V.continuousOn
  fxL := fun x => U.fxL x - V.fxL x
  fxR := fun x => U.fxR x - V.fxR x
  fxxL := fun x => U.fxxL x - V.fxxL x
  fxxR := fun x => U.fxxR x - V.fxxR x
  left_deriv x hx := ⟨(U.left_deriv x hx).1.sub (V.left_deriv x hx).1,
    (U.left_deriv x hx).2.sub (V.left_deriv x hx).2⟩
  right_deriv x hx := ⟨(U.right_deriv x hx).1.sub (V.right_deriv x hx).1,
    (U.right_deriv x hx).2.sub (V.right_deriv x hx).2⟩
  left_trace := U.left_trace.sub V.left_trace
  right_trace := U.right_trace.sub V.right_trace

/-- The two affine branches of a scaled and translated absolute value. -/
def absAffine (D : Domain1D) (t k δ : ℝ) (ht : t ∈ D.interior) :
    SingleCornerJet D t (fun x => k + δ * |x - t|) where
  continuousOn := continuous_const.continuousOn.add
    (((continuous_id.sub continuous_const).abs.const_mul δ).continuousOn)
  fxL := fun _ => -δ
  fxR := fun _ => δ
  fxxL := fun _ => 0
  fxxR := fun _ => 0
  left_deriv x hx := by
    refine ⟨?_, hasDerivAt_const _ _⟩
    have h := (HasDerivAt.const_mul δ ((hasDerivAt_id x).sub_const t).neg).const_add k
    rw [mul_neg, mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx.2] with y hy
    change k + δ * |y - t| = k + δ * -(y - t)
    rw [abs_of_neg (sub_neg.mpr (show y < t from hy))]
  right_deriv x hx := by
    refine ⟨?_, hasDerivAt_const _ _⟩
    have h := (HasDerivAt.const_mul δ ((hasDerivAt_id x).sub_const t)).const_add k
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx.1] with y hy
    change k + δ * |y - t| = k + δ * (y - t)
    rw [abs_of_pos (sub_pos.mpr (show t < y from hy))]
  left_trace := by
    have h := (HasDerivAt.const_mul δ ((hasDerivAt_id t).sub_const t).neg).const_add k
    rw [mul_neg, mul_one] at h
    exact h.hasDerivWithinAt.congr_of_mem
      (fun x hx => by simp [abs_of_nonpos (sub_nonpos.mpr hx.2)]) ⟨ht.1.le, le_rfl⟩
  right_trace := by
    have h := (HasDerivAt.const_mul δ ((hasDerivAt_id t).sub_const t)).const_add k
    rw [mul_one] at h
    exact h.hasDerivWithinAt.congr_of_mem
      (fun x hx => by simp [abs_of_nonneg (sub_nonneg.mpr hx.1)]) ⟨le_rfl, ht.2.le⟩

end SingleCornerJet

private theorem second_nonpos_on_open_side {a b x : ℝ} {w wx wxx : ℝ → ℝ}
    (hx : x ∈ Ioo a b) (hm : IsMaxOn w (Icc a b) x)
    (hjet : ∀ y ∈ Ioo a b, HasDerivAt w (wx y) y ∧ HasDerivAt wx (wxx y) y) :
    wxx x ≤ 0 := by
  obtain ⟨l, hal, hlx⟩ := exists_between hx.1
  obtain ⟨r, hxr, hrb⟩ := exists_between hx.2
  let E : Domain1D := ⟨l, r, hlx.trans hxr⟩
  let J : SpaceJet2On E w := {
    fx := wx
    fxx := wxx
    interior_deriv := fun y hy => hjet y ⟨hal.trans hy.1, hy.2.trans hrb⟩
    left_deriv := (hjet l ⟨hal, hlx.trans hx.2⟩).1.hasDerivWithinAt
    right_deriv := (hjet r ⟨hx.1.trans hxr, hrb⟩).1.hasDerivWithinAt }
  exact (spaceJet2On_at_interior_max J ⟨hlx, hxr⟩
    (hm.of_subset fun _ hy => ⟨hal.le.trans hy.1, hy.2.trans hrb.le⟩)).2

private theorem corner_slopes_at_max {D : Domain1D} {t : ℝ} {w : ℝ → ℝ}
    (J : SingleCornerJet D t w) (ht : t ∈ D.interior) (hm : IsMaxOn w D.closed t) :
    0 ≤ J.fxL t ∧ J.fxR t ≤ 0 := by
  have hL : D.a - t ∈ posTangentConeAt (Icc D.a t) t :=
    sub_mem_posTangentConeAt_of_segment_subset (by
      rw [segment_symm, segment_eq_Icc ht.1.le])
  have hR : D.b - t ∈ posTangentConeAt (Icc t D.b) t :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc ht.2.le])
  have hl := (hm.of_subset (fun _ (hy : _ ∈ Icc D.a t) =>
    ⟨hy.1, hy.2.trans ht.2.le⟩)).isLocalMaxOn.hasFDerivWithinAt_nonpos
      J.left_trace.hasFDerivWithinAt hL
  have hr := (hm.of_subset (fun _ (hy : _ ∈ Icc t D.b) =>
    ⟨ht.1.le.trans hy.1, hy.2⟩)).isLocalMaxOn.hasFDerivWithinAt_nonpos
      J.right_trace.hasFDerivWithinAt hR
  change (D.a - t) * J.fxL t ≤ 0 at hl
  change (D.b - t) * J.fxR t ≤ 0 at hr
  constructor
  · by_contra! h
    exact (not_lt_of_ge hl) (mul_pos_of_neg_of_neg (sub_neg.mpr ht.1) h)
  · by_contra! h
    exact (not_lt_of_ge hr) (mul_pos (sub_pos.mpr ht.2) h)

private theorem screened_single_corner_maximum_strict {D : Domain1D} {ν c t : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {w : ℝ → ℝ} (J : SingleCornerJet D t w) (ht : t ∈ D.interior)
    (hends : w D.a ≤ 0 ∧ w D.b ≤ 0) (hjump : J.fxL t < J.fxR t)
    (hL : ∀ x ∈ Ioo D.a t, -ν * J.fxxL x + c * w x ≤ 0)
    (hR : ∀ x ∈ Ioo t D.b, -ν * J.fxxR x + c * w x ≤ 0) :
    ∀ x ∈ D.closed, w x ≤ 0 := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ J.continuousOn
  suffices w x ≤ 0 from fun y hy => (hm hy).trans this
  by_contra! hp
  have ha : D.a < x := lt_of_le_of_ne hx.1 (fun h => (not_lt_of_ge (h ▸ hends.1)) hp)
  have hb : x < D.b := lt_of_le_of_ne hx.2 (fun h => (not_lt_of_ge (h ▸ hends.2)) hp)
  rcases lt_trichotomy x t with hxt | rfl | htx
  · have hi : x ∈ Ioo D.a t := ⟨ha, hxt⟩
    have hd := second_nonpos_on_open_side hi
      (hm.of_subset (fun _ (hy : _ ∈ Icc D.a t) => ⟨hy.1, hy.2.trans ht.2.le⟩)) J.left_deriv
    linarith [hL x hi, mul_nonpos_of_nonneg_of_nonpos hν.le hd, mul_pos hc hp]
  · obtain ⟨hl, hr⟩ := corner_slopes_at_max J ht hm
    linarith
  · have hi : x ∈ Ioo t D.b := ⟨htx, hb⟩
    have hd := second_nonpos_on_open_side hi
      (hm.of_subset (fun _ (hy : _ ∈ Icc t D.b) => ⟨ht.1.le.trans hy.1, hy.2⟩)) J.right_deriv
    linarith [hR x hi, mul_nonpos_of_nonneg_of_nonpos hν.le hd, mul_pos hc hp]

/-- Screened Dirichlet comparison with one corner and a weak upward slope jump.
Add `δ * (|x - t| - max (t - a) (b - t))` to make the jump strict, then let `δ` decrease to zero. -/
theorem screened_single_corner_maximum {D : Domain1D} {ν c t : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {w : ℝ → ℝ} (J : SingleCornerJet D t w) (ht : t ∈ D.interior)
    (hends : w D.a ≤ 0 ∧ w D.b ≤ 0) (hjump : J.fxL t ≤ J.fxR t)
    (hL : ∀ x ∈ Ioo D.a t, -ν * J.fxxL x + c * w x ≤ 0)
    (hR : ∀ x ∈ Ioo t D.b, -ν * J.fxxR x + c * w x ≤ 0) :
    ∀ x ∈ D.closed, w x ≤ 0 := by
  let M := max (t - D.a) (D.b - t)
  have hM : 0 ≤ M := (sub_nonneg.mpr ht.1.le).trans (le_max_left _ _)
  have habs (y : ℝ) (hy : y ∈ D.closed) : |y - t| ≤ M := by
    apply abs_le.mpr
    constructor
    · linarith [hy.1, le_max_left (t - D.a) (D.b - t)]
    · linarith [hy.2, le_max_right (t - D.a) (D.b - t)]
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδε : δ * (M + 1) = ε := div_mul_cancel₀ _ (by linarith)
  let K := SingleCornerJet.absAffine D t (δ * M) (-δ) ht
  have hK (y : ℝ) (hy : y ∈ D.closed) : 0 ≤ δ * M + -δ * |y - t| := by
    linarith [mul_nonneg hδ.le (sub_nonneg.mpr (habs y hy))]
  have hn := screened_single_corner_maximum_strict hν hc (J.sub K) ht
    ⟨sub_nonpos.mpr (hends.1.trans (hK D.a ⟨le_rfl, D.hab.le⟩)),
      sub_nonpos.mpr (hends.2.trans (hK D.b ⟨D.hab.le, le_rfl⟩))⟩
    (by change J.fxL t - -(-δ) < J.fxR t - -δ; linarith)
    (fun y hy => by
      change -ν * (J.fxxL y - 0) + c * (w y - (δ * M + -δ * |y - t|)) ≤ 0
      linarith [hL y hy, mul_nonneg hc.le (hK y ⟨hy.1.le, (hy.2.trans ht.2).le⟩)])
    (fun y hy => by
      change -ν * (J.fxxR y - 0) + c * (w y - (δ * M + -δ * |y - t|)) ≤ 0
      linarith [hR y hy, mul_nonneg hc.le (hK y ⟨(ht.1.trans hy.1).le, hy.2.le⟩)])
    x hx
  change w x - (δ * M + -δ * |x - t|) ≤ 0 at hn
  linarith [mul_nonneg hδ.le (abs_nonneg (x - t))]

/-- Classical Dirichlet existence between continuous barriers with independently located corners. -/
theorem elliptic_1d_single_corner_barrier_exists
    {D : Domain1D} {ν c ga gb tα tβ : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (A : SingleCornerJet D tα α) (B : SingleCornerJet D tβ β)
    (htα : tα ∈ D.interior) (htβ : tβ ∈ D.interior)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hjumpA : A.fxL tα ≤ A.fxR tα) (hjumpB : B.fxR tβ ≤ B.fxL tβ)
    (hAL : ∀ x ∈ Ioo D.a tα, F x (α x) ≤ ν * A.fxxL x)
    (hAR : ∀ x ∈ Ioo tα D.b, F x (α x) ≤ ν * A.fxxR x)
    (hBL : ∀ x ∈ Ioo D.a tβ, ν * B.fxxL x ≤ F x (β x))
    (hBR : ∀ x ∈ Ioo tβ D.b, ν * B.fxxR x ≤ F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ D.closed, MonotoneOn (fun s => c * s - F x s) (Icc (α x) (β x))) :
    ∃ u, IsDirichletSemilinearSolution D ν ga gb F u ∧
      ∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ β x := by
  let g := fun (w : ℝ → ℝ) x => c * w x - F x (w x)
  let T := fun w => screenedGreenSolve D ν c ga gb (g w)
  have hg (w : ℝ → ℝ) (hw : ContinuousOn w D.closed)
      (hwband : ∀ x ∈ D.closed, α x ≤ w x ∧ w x ≤ β x) : ContinuousOn (g w) D.closed := by
    exact (hw.const_mul c).sub
      (hF.comp (continuous_id.continuousOn.prodMk hw) (fun x hx => ⟨hx, hwband x hx⟩))
  have hgA := hg α A.continuousOn (fun x hx => ⟨le_rfl, hαβ x hx⟩)
  have hgB := hg β B.continuousOn (fun x hx => ⟨hαβ x hx, le_rfl⟩)
  let JA := screenedGreenSolveJet D hν hc ga gb hgA
  let JB := screenedGreenSolveJet D hν hc ga gb hgB
  obtain ⟨heA, haA, hbA⟩ := screenedGreenSolve_equation D hν hc ga gb hgA
  obtain ⟨heB, haB, hbB⟩ := screenedGreenSolve_equation D hν hc ga gb hgB
  have hA : ∀ x ∈ D.closed, α x ≤ T α x := by
    let W := A.sub (SingleCornerJet.ofStrongSpaceC2On JA htα)
    intro x hx
    apply sub_nonpos.mp
    refine screened_single_corner_maximum hν hc W htα
      ⟨sub_nonpos.mpr (hleft.1.trans_eq haA.symm), sub_nonpos.mpr (hright.1.trans_eq hbA.symm)⟩
      (sub_le_sub_right hjumpA _) ?_ ?_ x hx
    · intro y hy
      have he := heA y ⟨hy.1.le, (hy.2.trans htα.2).le⟩
      change -ν * JA.fxx y + c * T α y = g α y at he
      change -ν * (A.fxxL y - JA.fxx y) + c * (α y - T α y) ≤ 0
      dsimp [g] at he
      linarith [hAL y hy]
    · intro y hy
      have he := heA y ⟨(htα.1.trans hy.1).le, hy.2.le⟩
      change -ν * JA.fxx y + c * T α y = g α y at he
      change -ν * (A.fxxR y - JA.fxx y) + c * (α y - T α y) ≤ 0
      dsimp [g] at he
      linarith [hAR y hy]
  have hB : ∀ x ∈ D.closed, T β x ≤ β x := by
    let W := (SingleCornerJet.ofStrongSpaceC2On JB htβ).sub B
    intro x hx
    apply sub_nonpos.mp
    refine screened_single_corner_maximum hν hc W htβ
      ⟨sub_nonpos.mpr (haB.trans_le hleft.2), sub_nonpos.mpr (hbB.trans_le hright.2)⟩
      (sub_le_sub_left hjumpB _) ?_ ?_ x hx
    · intro y hy
      have he := heB y ⟨hy.1.le, (hy.2.trans htβ.2).le⟩
      change -ν * JB.fxx y + c * T β y = g β y at he
      change -ν * (JB.fxx y - B.fxxL y) + c * (T β y - β y) ≤ 0
      dsimp [g] at he
      linarith [hBL y hy]
    · intro y hy
      have he := heB y ⟨(htβ.1.trans hy.1).le, hy.2.le⟩
      change -ν * JB.fxx y + c * T β y = g β y at he
      change -ν * (JB.fxx y - B.fxxR y) + c * (T β y - β y) ≤ 0
      dsimp [g] at he
      linarith [hBR y hy]
  have hpreserve (w : ℝ → ℝ) (hgw : ContinuousOn (g w) D.closed)
      (hw : ∀ x ∈ D.closed, α x ≤ w x ∧ w x ≤ β x) :
      ∀ x ∈ D.closed, α x ≤ T w x ∧ T w x ≤ β x := by
    have hl := screenedGreenSolve_mono hν hc hgA hgw (le_refl ga) (le_refl gb)
      (fun x hx => hmono x hx ⟨le_rfl, hαβ x hx⟩ (hw x hx) (hw x hx).1)
    have hr := screenedGreenSolve_mono hν hc hgw hgB (le_refl ga) (le_refl gb)
      (fun x hx => hmono x hx (hw x hx) ⟨hαβ x hx, le_rfl⟩ (hw x hx).2)
    exact fun x hx => ⟨(hA x hx).trans (hl x hx), (hr x hx).trans (hB x hx)⟩
  obtain ⟨u, v, hu, _, huv, _⟩ :=
    elliptic_1d_monotone_green_extremal_of_preserves_band hν hc A.continuousOn B.continuousOn
      hαβ hF hmono hpreserve
  exact ⟨u, hu, fun x hx => ⟨(huv x hx).1, (huv x hx).2.1.trans (huv x hx).2.2⟩⟩

end M8bCoupledRoots
