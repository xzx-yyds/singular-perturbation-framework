/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.OneDim.DriftDirichlet
import SingularPerturbation.Framework.CoupledRoots.ScalarCornerDirichlet

/-! Scalar Dirichlet existence with drift and independently located barrier corners. -/

namespace M8bCoupledRoots.SingleCornerJet

open M7a1D Set
open scoped Topology

/-- Multiplication by a smooth weight, with both one-sided derivatives tracked at the split. -/
def mulWeight {D : Domain1D} {t : ℝ} {w u : ℝ → ℝ} (U : SingleCornerJet D t u)
    (W : StrongSpaceC2On D w) (ht : t ∈ D.interior) :
    SingleCornerJet D t (fun x => w x * u x) where
  continuousOn := W.continuousOn.mul U.continuousOn
  fxL x := w x * U.fxL x + W.fx x * u x
  fxR x := w x * U.fxR x + W.fx x * u x
  fxxL x := w x * U.fxxL x + 2 * W.fx x * U.fxL x + W.fxx x * u x
  fxxR x := w x * U.fxxR x + 2 * W.fx x * U.fxR x + W.fxx x * u x
  left_deriv x hx := by
    obtain ⟨dw, ddw⟩ := W.toSpaceJet2On.interior_deriv x ⟨hx.1, hx.2.trans ht.2⟩
    change HasDerivAt w (W.fx x) x at dw
    change HasDerivAt W.fx (W.fxx x) x at ddw
    obtain ⟨du, ddu⟩ := U.left_deriv x hx
    exact ⟨(dw.mul du).congr_deriv (by ring), ((dw.mul ddu).add (ddw.mul du)).congr_deriv (by ring)⟩
  right_deriv x hx := by
    obtain ⟨dw, ddw⟩ := W.toSpaceJet2On.interior_deriv x ⟨ht.1.trans hx.1, hx.2⟩
    change HasDerivAt w (W.fx x) x at dw
    change HasDerivAt W.fx (W.fxx x) x at ddw
    obtain ⟨du, ddu⟩ := U.right_deriv x hx
    exact ⟨(dw.mul du).congr_deriv (by ring), ((dw.mul ddu).add (ddw.mul du)).congr_deriv (by ring)⟩
  left_trace :=
    (((W.deriv t (Ioo_subset_Icc_self ht)).mono
      (fun _ hx => ⟨hx.1, hx.2.trans ht.2.le⟩)).mul U.left_trace).congr_deriv (by ring)
  right_trace :=
    (((W.deriv t (Ioo_subset_Icc_self ht)).mono
      (fun _ hx => ⟨ht.1.le.trans hx.1, hx.2⟩)).mul U.right_trace).congr_deriv (by ring)

/-- Multiplication by the (single) weight value at the split rescales the derivative jump. -/
theorem mulWeight_jump {D : Domain1D} {t : ℝ} {w u : ℝ → ℝ} (U : SingleCornerJet D t u)
    (W : StrongSpaceC2On D w) (ht : t ∈ D.interior) :
    (U.mulWeight W ht).fxR t - (U.mulWeight W ht).fxL t = w t * (U.fxR t - U.fxL t) := by
  dsimp only [mulWeight]
  ring

end M8bCoupledRoots.SingleCornerJet

namespace M7a1D

open Set M8bCoupledRoots
open scoped Interval

noncomputable section

private theorem primitive_deriv {D : Domain1D} {q : ℝ → ℝ} (hq : ContinuousOn q D.closed)
    {x : ℝ} (hx : x ∈ D.closed) :
    HasDerivWithinAt (fun y => ∫ s in D.a..y, q s) (q x) D.closed x := by
  have hs : [[D.a,x]] ⊆ D.closed := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  let _ : Fact (x ∈ Icc D.a D.b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc D.a D.b) (t := Icc D.a D.b)
    ((hq.mono hs).intervalIntegrable)
    (hq.stronglyMeasurableAtFilter_nhdsWithin isClosed_Icc.measurableSet x) (hq x hx)

private def gaugeJet {D : Domain1D} {u P q r : ℝ → ℝ}
    (U : StrongSpaceC2On D u)
    (hP : ∀ x ∈ D.closed, HasDerivWithinAt P (q x) D.closed x)
    (hq : ∀ x ∈ D.closed, HasDerivWithinAt q (r x) D.closed x)
    (hr : ContinuousOn r D.closed) :
    StrongSpaceC2On D (fun x => Real.exp (P x) * u x) where
  fx x := Real.exp (P x) * (U.fx x + q x * u x)
  fxx x := Real.exp (P x) * (U.fxx x + 2 * q x * U.fx x + (q x ^ 2 + r x) * u x)
  deriv x hx := (((hP x hx).exp).mul (U.deriv x hx)).congr_deriv (by ring)
  deriv2 x hx :=
    (((hP x hx).exp).mul ((U.deriv2 x hx).add ((hq x hx).mul (U.deriv x hx)))).congr_deriv
      (by simp only [Pi.mul_apply, Pi.add_apply]; ring)
  continuous_fxx :=
    have hPc : ContinuousOn P D.closed := fun x hx => (hP x hx).continuousWithinAt
    have hqc : ContinuousOn q D.closed := fun x hx => (hq x hx).continuousWithinAt
    (Real.continuous_exp.comp_continuousOn hPc).mul ((U.continuous_fxx.add ((hqc.const_mul 2).mul U.continuousOn_fx)).add
      (((hqc.pow 2).add hr).mul U.continuousOn))

private theorem exists_closed_upper {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f D.closed) : ∃ C, ∀ x ∈ D.closed, f x ≤ C := by
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ hf
  exact ⟨f x, fun y hy => hm hy⟩

/-- Existence between ordered, continuous single-corner barriers for `-ν u'' - a u' + F(x,u) = 0`.
The primitive, positive exponential weight, and screening parameter are constructed internally. -/
theorem elliptic_1d_drift_single_corner_barrier_exists {D : Domain1D} {ν ga gb K tα tβ : ℝ}
    {a α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hν : 0 < ν) (ha : ContDiffOn ℝ 1 a D.closed)
    (A : SingleCornerJet D tα α) (B : SingleCornerJet D tβ β)
    (htα : tα ∈ D.interior) (htβ : tβ ∈ D.interior)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hjumpA : A.fxL tα ≤ A.fxR tα) (hjumpB : B.fxR tβ ≤ B.fxL tβ)
    (hAL : ∀ x ∈ Ioo D.a tα, -ν * A.fxxL x - a x * A.fxL x + F x (α x) ≤ 0)
    (hAR : ∀ x ∈ Ioo tα D.b, -ν * A.fxxR x - a x * A.fxR x + F x (α x) ≤ 0)
    (hBL : ∀ x ∈ Ioo D.a tβ, 0 ≤ -ν * B.fxxL x - a x * B.fxL x + F x (β x))
    (hBR : ∀ x ∈ Ioo tβ D.b, 0 ≤ -ν * B.fxxR x - a x * B.fxR x + F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hK : ∀ x ∈ D.closed, ∀ s ∈ Icc (α x) (β x), ∀ t ∈ Icc (α x) (β x),
      s ≤ t → F x t - F x s ≤ K * (t - s)) :
    ∃ (u : ℝ → ℝ) (U : StrongSpaceC2On D u), u D.a = ga ∧ u D.b = gb ∧
      (∀ x ∈ D.interior, -ν * U.fxx x - a x * U.fx x + F x (u x) = 0) ∧
      ∀ x ∈ D.closed, u x ∈ Icc (α x) (β x) := by
  let q := fun x => a x / (2 * ν)
  let r := fun x => derivWithin a D.closed x / (2 * ν)
  have hqc : ContinuousOn q D.closed := ha.continuousOn.div_const _
  have hqd (x) (hx : x ∈ D.closed) : HasDerivWithinAt q (r x) D.closed x :=
    (((ha.differentiableOn (by decide)) x hx).hasDerivWithinAt).div_const _
  have hrc : ContinuousOn r D.closed :=
    (ha.continuousOn_derivWithin (uniqueDiffOn_Icc D.hab) le_rfl).div_const _
  let P := fun y => ∫ s in D.a..y, q s
  have hP (x) (hx : x ∈ D.closed) : HasDerivWithinAt P (q x) D.closed x :=
    primitive_deriv hqc hx
  let W := fun x => Real.exp (P x)
  let I := fun x => Real.exp (-P x)
  have hW (x) : 0 < W x := Real.exp_pos _
  have hI (x) : 0 < I x := Real.exp_pos _
  have hIW (x) : I x * W x = 1 := by
    dsimp [I, W]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have unscale (x z : ℝ) : I x * (W x * z) = z := by rw [← mul_assoc, hIW, one_mul]
  have scale (x z : ℝ) : W x * (I x * z) = z := by
    rw [← mul_assoc, mul_comm (W x), hIW, one_mul]
  have hPc : ContinuousOn P D.closed := fun x hx => (hP x hx).continuousWithinAt
  have hWc : ContinuousOn W D.closed := Real.continuous_exp.comp_continuousOn hPc
  have hIc : ContinuousOn I D.closed := Real.continuous_exp.comp_continuousOn hPc.neg
  let V := fun x => ν * (q x ^ 2 + r x)
  have hVc : ContinuousOn V D.closed := ((hqc.pow 2).add hrc).const_mul ν
  let αw := fun x => W x * α x
  let βw := fun x => W x * β x
  let G := fun x z => V x * z + W x * F x (I x * z)
  have hband (x z : ℝ) : z ∈ Icc (αw x) (βw x) ↔ I x * z ∈ Icc (α x) (β x) := by
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨by simpa only [αw, unscale] using mul_le_mul_of_nonneg_left hl (hI x).le,
        by simpa only [βw, unscale] using mul_le_mul_of_nonneg_left hu (hI x).le⟩
    · rintro ⟨hl, hu⟩
      exact ⟨by simpa only [αw, scale] using mul_le_mul_of_nonneg_left hl (hW x).le,
        by simpa only [βw, scale] using mul_le_mul_of_nonneg_left hu (hW x).le⟩
  let S := {p : ℝ × ℝ | p.1 ∈ D.closed ∧ p.2 ∈ Icc (αw p.1) (βw p.1)}
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) S := by
    have hp : MapsTo Prod.fst S D.closed := fun _ h => h.1
    have hw := hWc.comp continuous_fst.continuousOn hp
    have hi := hIc.comp continuous_fst.continuousOn hp
    exact ((hVc.comp continuous_fst.continuousOn hp).mul continuous_snd.continuousOn).add
      (hw.mul (hF.comp (continuous_fst.continuousOn.prodMk (hi.mul continuous_snd.continuousOn))
        (fun p hp => ⟨hp.1, (hband p.1 p.2).mp hp.2⟩)))
  obtain ⟨M, hM⟩ := exists_closed_upper hVc
  let c := max 1 (M + K)
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have hmono (x) (hx : x ∈ D.closed) :
      MonotoneOn (fun z => c * z - G x z) (Icc (αw x) (βw x)) := by
    intro s hs t ht hst
    have h := hK x hx _ ((hband x s).mp hs) _ ((hband x t).mp ht)
      (mul_le_mul_of_nonneg_left hst (hI x).le)
    have h' := mul_le_mul_of_nonneg_left h (hW x).le
    have hw : W x * (K * (I x * t - I x * s)) = K * (t - s) := by
      calc
        _ = K * (W x * (I x * t) - W x * (I x * s)) := by ring
        _ = _ := by rw [scale, scale]
    rw [hw] at h'
    have hC : V x + K ≤ c := by linarith [hM x hx, le_max_right 1 (M + K)]
    dsimp [G]
    nlinarith [mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hst)]
  let WJet : StrongSpaceC2On D W := {
    fx x := W x * q x
    fxx x := W x * (q x ^ 2 + r x)
    deriv x hx := (hP x hx).exp.congr_deriv (by ring)
    deriv2 x hx := ((hP x hx).exp.mul (hqd x hx)).congr_deriv (by ring)
    continuous_fxx := hWc.mul ((hqc.pow 2).add hrc) }
  let Aw := A.mulWeight WJet htα
  let Bw := B.mulWeight WJet htβ
  have hqeq (x : ℝ) : 2 * ν * q x = a x := by
    dsimp [q]
    field_simp
  have forward (x z p d : ℝ) :
      -ν * (W x * d + 2 * WJet.fx x * p + WJet.fxx x * z) + G x (W x * z) =
        W x * (-ν * d - a x * p + F x z) := by
    change -ν * (W x * d + 2 * (W x * q x) * p + W x * (q x ^ 2 + r x) * z) +
      (V x * (W x * z) + W x * F x (I x * (W x * z))) = _
    rw [unscale, ← hqeq x]
    dsimp only [V]
    ring
  have hjA : Aw.fxL tα ≤ Aw.fxR tα := by
    apply sub_nonneg.mp
    rw [A.mulWeight_jump WJet htα]
    exact mul_nonneg (hW _).le (sub_nonneg.mpr hjumpA)
  have hjB : Bw.fxR tβ ≤ Bw.fxL tβ := by
    apply sub_nonpos.mp
    rw [B.mulWeight_jump WJet htβ]
    exact mul_nonpos_of_nonneg_of_nonpos (hW _).le (sub_nonpos.mpr hjumpB)
  have lower (x z p d : ℝ) (h : -ν * d - a x * p + F x z ≤ 0) :
      G x (W x * z) ≤ ν * (W x * d + 2 * WJet.fx x * p + WJet.fxx x * z) := by
    have hh := mul_nonpos_of_nonneg_of_nonpos (hW x).le h
    rw [← forward] at hh
    linarith
  have upper (x z p d : ℝ) (h : 0 ≤ -ν * d - a x * p + F x z) :
      ν * (W x * d + 2 * WJet.fx x * p + WJet.fxx x * z) ≤ G x (W x * z) := by
    have hh := mul_nonneg (hW x).le h
    rw [← forward] at hh
    linarith
  obtain ⟨v, ⟨J, hvl, hvr, hv⟩, hvband⟩ :=
    elliptic_1d_single_corner_barrier_exists hν hc Aw Bw htα htβ
      (fun x hx => mul_le_mul_of_nonneg_left (hαβ x hx) (hW x).le)
      (⟨mul_le_mul_of_nonneg_left hleft.1 (hW _).le, mul_le_mul_of_nonneg_left hleft.2 (hW _).le⟩)
      (⟨mul_le_mul_of_nonneg_left hright.1 (hW _).le, mul_le_mul_of_nonneg_left hright.2 (hW _).le⟩)
      hjA hjB
      (fun x hx => lower x _ _ _ (hAL x hx)) (fun x hx => lower x _ _ _ (hAR x hx))
      (fun x hx => upper x _ _ _ (hBL x hx)) (fun x hx => upper x _ _ _ (hBR x hx)) hG hmono
  let U := gaugeJet J (fun x hx => (hP x hx).fun_neg)
    (fun x hx => (hqd x hx).fun_neg) hrc.neg
  refine ⟨fun x => I x * v x, U, ?_, ?_, ?_, ?_⟩
  · change I D.a * v D.a = ga
    rw [hvl]
    exact unscale _ _
  · change I D.b * v D.b = gb
    rw [hvr]
    exact unscale _ _
  · intro x hx
    change -ν * (I x * (J.fxx x + 2 * (-q x) * J.fx x + ((-q x) ^ 2 + -r x) * v x)) -
      a x * (I x * (J.fx x + (-q x) * v x)) + F x (I x * v x) = 0
    have he := hv x hx
    change -ν * J.fxx x + (V x * v x + W x * F x (I x * v x)) = 0 at he
    calc
      _ = I x * (-ν * J.fxx x + (V x * v x + W x * F x (I x * v x))) := by
        rw [← hqeq x]
        dsimp only [V]
        rw [mul_add (I x) (-ν * J.fxx x), mul_add (I x) (ν * (q x ^ 2 + r x) * v x), unscale]
        ring
      _ = 0 := by rw [he, mul_zero]
  · intro x hx
    exact (hband x (v x)).mp (hvband x hx)

end

end M7a1D
