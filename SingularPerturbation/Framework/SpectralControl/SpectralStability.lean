/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.TwoDim.Core
import SingularPerturbation.Framework.TwoDim.Comparison
import SingularPerturbation.Framework.SpectralControl.Core

namespace M6bSpecCtrl

open Set Function M7a1D M6a2D
noncomputable section

/-- The exit time of a mode starting at `d` and growing at rate `σ`. -/
def escapeTime (σ η d : ℝ) : ℝ := Real.log (η / d) / σ

def growingAmplitude (σ d t : ℝ) : ℝ := d * Real.exp (σ * t)

private theorem expRate_deriv (k t₀ t : ℝ) :
    HasDerivAt (fun s => Real.exp (k * (s - t₀))) (k * Real.exp (k * (t - t₀))) t := by
  convert (((hasDerivAt_id t).sub_const t₀).const_mul k).exp using 1 <;> simp [mul_comm]

private theorem growing_deriv (σ d t : ℝ) :
    HasDerivAt (growingAmplitude σ d) (σ * growingAmplitude σ d t) t := by
  unfold growingAmplitude
  simpa [sub_zero, mul_left_comm] using (expRate_deriv σ 0 t).const_mul d

theorem growing_subsolution_amplitude_props {σ d η μ Ω : ℝ} (hσ : 0 < σ)
    (hd : 0 < d) (hdη : d < η) (hgap : Ω < -μ - σ) :
    0 < escapeTime σ η d ∧ growingAmplitude σ d 0 = d ∧
    growingAmplitude σ d (escapeTime σ η d) = η ∧
    ∀ t ∈ Icc 0 (escapeTime σ η d),
      d ≤ growingAmplitude σ d t ∧ growingAmplitude σ d t ≤ η ∧
      HasDerivAt (growingAmplitude σ d) (σ * growingAmplitude σ d t) t ∧
      σ * growingAmplitude σ d t + μ * growingAmplitude σ d t + Ω * growingAmplitude σ d t < 0 := by
  have hη : 0 < η := hd.trans hdη
  have htime : 0 < escapeTime σ η d :=
    div_pos (Real.log_pos ((one_lt_div hd).mpr hdη)) hσ
  have ha0 : growingAmplitude σ d 0 = d := by simp [growingAmplitude]
  have ha1 : growingAmplitude σ d (escapeTime σ η d) = η := by
    have he : σ * escapeTime σ η d = Real.log (η / d) := by unfold escapeTime; field_simp
    rw [growingAmplitude, he, Real.exp_log (div_pos hη hd)]
    field_simp
  have hmono : Monotone (growingAmplitude σ d) := fun _ _ ht =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hσ.le)) hd.le
  refine ⟨htime, ha0, ha1, fun t ht => ⟨ha0.ge.trans (hmono ht.1),
    (hmono ht.2).trans ha1.le, growing_deriv .., ?_⟩⟩
  have hp : 0 < growingAmplitude σ d t := mul_pos hd (Real.exp_pos _)
  nlinarith only [mul_neg_of_neg_of_pos (show σ + μ + Ω < 0 by linarith) hp]

private def affineSpace1D {D : Domain1D} {u w : ℝ → ℝ} (U : SpaceJet2On D u)
    (W : SpaceJet2On D w) (a : ℝ) : SpaceJet2On D (fun x => u x + a * w x) where
  fx x := U.fx x + a * W.fx x
  fxx x := U.fxx x + a * W.fxx x
  interior_deriv x hx := ⟨(U.interior_deriv x hx).1.add ((W.interior_deriv x hx).1.const_mul a),
    (U.interior_deriv x hx).2.add ((W.interior_deriv x hx).2.const_mul a)⟩
  left_deriv := U.left_deriv.add (W.left_deriv.const_mul a)
  right_deriv := U.right_deriv.add (W.right_deriv.const_mul a)

private def affineWindow1D {D : Domain1D} {t₀ t₁ : ℝ} {u w : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn D t₀ t₁ u) (W : WeakParabolicWindowOn D t₀ t₁ w) {a a' : ℝ → ℝ}
    (ha : Continuous a) (hd : ∀ t ∈ Ioc t₀ t₁, HasDerivAt a (a' t) t) :
    WeakParabolicWindowOn D t₀ t₁ (fun x t => u x t + a t * w x t) where
  continuous := U.continuous.add ((ha.comp continuous_snd).continuousOn.mul W.continuous)
  space t ht := affineSpace1D (U.space t ht) (W.space t ht) (a t)
  ut x t := U.ut x t + (a' t * w x t + a t * W.ut x t)
  time x hx t ht := ((U.time x hx t ht).add
    ((hd t ht).hasDerivWithinAt.mul (W.time x hx t ht))).congr_deriv (by ring)

private def stationaryWindow1D {D : Domain1D} {s : ℝ → ℝ} (J : SpaceJet2On D s)
    (hc : ContinuousOn s D.closed) (t₀ t₁ : ℝ) : WeakParabolicWindowOn D t₀ t₁ (fun x _ => s x) where
  continuous := hc.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  space _ _ := J
  ut _ _ := 0
  time x _ t _ := hasDerivWithinAt_const t _ (s x)

private def affineStripSpace {S : Strip2D} {u w : ℝ → ℝ → ℝ} (U : StripSpaceJet2D S u)
    (W : StripSpaceJet2D S w) (a : ℝ) : StripSpaceJet2D S (fun x y => u x y + a * w x y) where
  ux x y := U.ux x y + a * W.ux x y
  uxx x y := U.uxx x y + a * W.uxx x y
  uy x y := U.uy x y + a * W.uy x y
  uyy x y := U.uyy x y + a * W.uyy x y
  dx x y h := (U.dx x y h).add ((W.dx x y h).const_mul a)
  dxx x y h := (U.dxx x y h).add ((W.dxx x y h).const_mul a)
  dy x y h := (U.dy x y h).add ((W.dy x y h).const_mul a)
  dyy x y h := (U.dyy x y h).add ((W.dyy x y h).const_mul a)
  left y := (U.left y).add ((W.left y).const_mul a)
  right y := (U.right y).add ((W.right y).const_mul a)

private def affineStripWindow {S : Strip2D} {t₀ t₁ : ℝ} {u w : ℝ → ℝ → ℝ → ℝ}
    (U : StripParabolicWindowJet2D S t₀ t₁ u) (W : StripParabolicWindowJet2D S t₀ t₁ w)
    {a a' : ℝ → ℝ} (ha : Continuous a) (hd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt a (a' t) t) :
    StripParabolicWindowJet2D S t₀ t₁ (fun x y t => u x y t + a t * w x y t) where
  continuousOn := U.continuousOn.add ((ha.comp continuous_snd.snd).continuousOn.mul W.continuousOn)
  space t ht := affineStripSpace (U.space t ht) (W.space t ht) (a t)
  periodicY x hx t ht y := by
    have hu := U.periodicY x hx t ht y
    have hw := W.periodicY x hx t ht y
    dsimp at hu hw ⊢
    rw [hu, hw]
  ut x y t := U.ut x y t + (a' t * w x y t + a t * W.ut x y t)
  dt x hx y t ht := ((U.dt x hx y t ht).add ((hd t ht).mul (W.dt x hx y t ht))).congr_deriv (by ring)

private def stationaryStripWindow {S : Strip2D} {s : ℝ → ℝ → ℝ} (J : StripEllipticJet2D S s)
    (t₀ t₁ : ℝ) : StripParabolicWindowJet2D S t₀ t₁ (fun x y _ => s x y) where
  continuousOn := J.continuousOn.comp
    (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop) (fun _ hp => ⟨hp.1, mem_univ _⟩)
  space _ _ := J.toStripSpaceJet2D
  periodicY x hx _ _ := J.periodicY x hx
  ut _ _ _ := 0
  dt x _ y t _ := hasDerivAt_const t (s x y)

/-- 1D escape data. The frozen reaction has sign `-f`, so the physical remainder is
`reaction(us) - reaction(us+aψ) + q*aψ`. The bound is needed only on the amplitude window. -/
structure NegativeEigenmode1D (P : Parabolic1DProblem) (us ψ : ℝ → ℝ) (μ : ℝ) where
  steady : SpaceJet2On P.dom us
  mode : SpaceJet2On P.dom ψ
  left_zero : ψ P.dom.a = 0
  right_zero : ψ P.dom.b = 0
  positive : ∀ x ∈ P.dom.interior, 0 < ψ x
  upper : ∀ x ∈ P.dom.closed, ψ x ≤ 1
  peak : ℝ
  peak_mem : peak ∈ P.dom.interior
  peak_value : ψ peak = 1
  q : ℝ → ℝ
  eigen : ∀ x ∈ P.dom.interior, -P.nu * mode.fxx x + P.drift x * mode.fx x + q x * ψ x = μ * ψ x
  equilibrium : ∀ x ∈ P.dom.interior, ∀ t, P.stdResidual x t (us x) 0 (steady.fx x) (steady.fxx x) = 0

private theorem mode_residual_nonpos {a σ μ Ω ψ N : ℝ} (ha : 0 ≤ a) (hψ : 0 ≤ ψ)
    (hN : |N| ≤ Ω * a * ψ) (hgap : σ + μ + Ω ≤ 0) :
    (σ * a + μ * a) * ψ - N ≤ 0 := by
  have hn := (neg_le_abs N).trans hN
  nlinarith only [hn, mul_nonpos_of_nonpos_of_nonneg hgap (mul_nonneg ha hψ)]

/-- Comparison against the explicitly constructed growing lower solution; no solution is constructed. -/
theorem a5_spec_1d_negative_eigenvalue_escape {P : Parabolic1DProblem} {us ψ : ℝ → ℝ}
    {μ σ η d γ : ℝ} {ω : ℝ → ℝ} (E : NegativeEigenmode1D P us ψ μ)
    (hσ : 0 < σ) (hd : 0 < d) (hdη : d < η) (hgap : ω η < -μ - σ)
    (hω : ∀ a ∈ Icc 0 η, ω a ≤ ω η)
    (hN : ∀ x ∈ P.dom.interior, ∀ t, ∀ a ∈ Icc d η,
      |P.reaction x t (us x) - P.reaction x t (us x + a * ψ x) + E.q x * (a * ψ x)| ≤
        ω a * a * ψ x)
    (hD : QuadraticBarrierDriftBound P) {u : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn P.dom 0 (escapeTime σ η d) u)
    (hu : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc 0 (escapeTime σ η d)),
      P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0)
    (hb : ∀ t ∈ Ioc 0 (escapeTime σ η d), us P.dom.a ≤ u P.dom.a t ∧ us P.dom.b ≤ u P.dom.b t)
    (hi : ∀ x ∈ P.dom.closed, us x + d * ψ x ≤ u x 0)
    (hsec : ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc 0 (escapeTime σ η d),
      let l := us x + growingAmplitude σ d t * ψ x
      u x t < l → γ * (l - u x t) ≤ P.reaction x t l - P.reaction x t (u x t)) :
    (∀ t ∈ Icc 0 (escapeTime σ η d), ∀ x ∈ P.dom.closed, us x + growingAmplitude σ d t * ψ x ≤ u x t) ∧
      η ≤ u E.peak (escapeTime σ η d) - us E.peak ∧ σ < -μ := by
  obtain ⟨htd, ha0, ha1, hA⟩ := growing_subsolution_amplitude_props hσ hd hdη hgap
  let Q : Parabolic1DProblem := { P with bcLeft := .dirichlet 0, bcRight := .dirichlet 0 }
  let L := affineWindow1D (stationaryWindow1D E.steady E.steady.continuousOn 0 (escapeTime σ η d))
    (stationaryWindow1D E.mode E.mode.continuousOn 0 (escapeTime σ η d))
    (a := growingAmplitude σ d) (a' := fun t => σ * growingAmplitude σ d t)
    (by unfold growingAmplitude; fun_prop) (fun t _ => growing_deriv σ d t)
  have hB : (BoundaryOp1D.dirichlet 0).IsOutwardNonneg := by
    norm_num [BoundaryOp1D.IsOutwardNonneg, BoundaryOp1D.dirichlet]
  have ho : WindowResidualLE (P := Q) L U := by
    constructor
    · intro x hx t ht
      let a := growingAmplitude σ d t
      have ha := hA t (Ioc_subset_Icc_self ht)
      have ha' := hd.le.trans ha.1
      have hp := (E.positive x hx).le
      have hn := (hN x hx t a ⟨ha.1, ha.2.1⟩).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hω a ⟨ha', ha.2.1⟩) ha') hp)
      have h := mode_residual_nonpos ha' hp hn (show σ + μ + ω η ≤ 0 by linarith)
      have he := congrArg (a * ·) (E.eigen x hx)
      have hs := E.equilibrium x hx t
      change P.stdResidual x t (us x + a * ψ x) (0 + (σ * a * ψ x + a * 0))
        (E.steady.fx x + a * E.mode.fx x) (E.steady.fxx x + a * E.mode.fxx x) ≤ _
      change _ ≤ P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x)
      rw [hu x hx t ht]
      unfold Parabolic1DProblem.stdResidual at hs ⊢
      linarith only [h, he, hs]
    · intro t ht
      simpa [Q, BoundaryOp1D.dirichlet, BoundaryOp1D.evalLeft, E.left_zero] using (hb t ht).1
    · intro t ht
      simpa [Q, BoundaryOp1D.dirichlet, BoundaryOp1D.evalRight, E.right_zero] using (hb t ht).2
  have h := parabolic_window_comparison (P := Q) L U hB hB hD ho
    (fun x hx => by rw [ha0]; exact hi x hx) hsec
  refine ⟨fun t ht x hx => h x hx t ht, ?_, ?_⟩
  · have hh := h E.peak (Ioo_subset_Icc_self E.peak_mem) _ ⟨htd.le, le_rfl⟩
    rw [ha1, E.peak_value, mul_one] at hh
    linarith
  · have hωη : 0 ≤ ω η := by
      have hh := (abs_nonneg _).trans (hN E.peak E.peak_mem 0 η ⟨hdη.le, le_rfl⟩)
      rw [E.peak_value, mul_one] at hh
      exact nonneg_of_mul_nonneg_left hh (hd.trans hdη)
    linarith

private def zeroStripJet (S : Strip2D) : StripEllipticJet2D S (fun _ _ => 0) :=
  { ux := 0, uxx := 0, uy := 0, uyy := 0
    dx := fun x _ _ => hasDerivAt_const x 0
    dxx := fun x _ _ => hasDerivAt_const x 0
    dy := fun _ y _ => hasDerivAt_const y 0
    dyy := fun _ y _ => hasDerivAt_const y 0
    left := fun _ => hasDerivWithinAt_const _ _ 0
    right := fun _ => hasDerivWithinAt_const _ _ 0
    continuousOn := continuousOn_const
    periodicY := fun _ _ _ => rfl }

/-- Rescale both solutions by the same positive time factor to make an ordered secant nonnegative. -/
private theorem strip_compare_secant {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {t₀ t₁ γ : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} (U : StripParabolicWindowJet2D S t₀ t₁ u)
    (V : StripParabolicWindowJet2D S t₀ t₁ v)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
    (hD : StripQuadraticDriftBound S P.b1) (ho : StripWindowOrder P Bl Br U V)
    (hini : ∀ x ∈ S.domX.closed, ∀ y, u x y t₀ ≤ v x y t₀)
    (hsec : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t₀ t₁ → v x y t < u x y t →
      γ * (u x y t - v x y t) ≤ P.reaction x y t (u x y t) - P.reaction x y t (v x y t)) :
    ∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t₀ t₁ → u x y t ≤ v x y t := by
  let e (t : ℝ) := Real.exp (γ * (t - t₀))
  let W := stationaryStripWindow (zeroStripJet S) t₀ t₁
  have hec : Continuous e := by unfold e; fun_prop
  let U' := affineStripWindow W U (a' := fun t => γ * e t) hec (fun t _ => expRate_deriv γ t₀ t)
  let V' := affineStripWindow W V (a' := fun t => γ * e t) hec (fun t _ => expRate_deriv γ t₀ t)
  let Q : Parabolic2DProblem S.interior := { P with
    reaction := fun x y t p => e t * P.reaction x y t (p / e t) - γ * p
    source := fun x y t => e t * P.source x y t }
  have he (t : ℝ) : 0 < e t := Real.exp_pos _
  have heq (r t : ℝ) : (0 + e t * r) / e t = r := by rw [zero_add, mul_comm, mul_div_assoc, div_self (he t).ne', mul_one]
  have hb : StripWindowOrder Q Bl Br U' V' := by
    constructor
    · intro x hx y t ht
      have h := mul_le_mul_of_nonneg_left (ho.residual x hx y t ht) (he t).le
      dsimp [Parabolic2DProblem.residualOn, Parabolic2DProblem.parabolicResidual,
        U', V', affineStripWindow, W, stationaryStripWindow, affineStripSpace, zeroStripJet, Q]
      rw [heq, heq]
      unfold Parabolic2DProblem.residualOn Parabolic2DProblem.parabolicResidual at h
      linarith only [h]
    · intro y t ht
      have h := mul_le_mul_of_nonneg_left (ho.left y t ht) (he t).le
      dsimp [BoundaryOp2D.evalMinus, BoundaryOp2D.slice, BoundaryOp1D.evalLeft,
        U', V', affineStripWindow, W, stationaryStripWindow, affineStripSpace, zeroStripJet] at h ⊢
      linarith only [h]
    · intro y t ht
      have h := mul_le_mul_of_nonneg_left (ho.right y t ht) (he t).le
      dsimp [BoundaryOp2D.evalPlus, BoundaryOp2D.slice, BoundaryOp1D.evalRight,
        U', V', affineStripWindow, W, stationaryStripWindow, affineStripSpace, zeroStripJet] at h ⊢
      linarith only [h]
  have hm : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t₀ t₁ → 0 + e t * v x y t < 0 + e t * u x y t →
      Q.reaction x y t (0 + e t * v x y t) ≤ Q.reaction x y t (0 + e t * u x y t) := by
    intro x hx y t ht huv
    simp only [zero_add] at huv
    have h := mul_le_mul_of_nonneg_left (hsec x hx y t ht ((mul_lt_mul_iff_right₀ (he t)).mp huv)) (he t).le
    dsimp [Q]
    rw [heq, heq]
    linarith only [h]
  have h := strip_parabolic_window_comparison Q hl hr hb hD hm
    (fun x hx y => add_le_add_right (mul_le_mul_of_nonneg_left (hini x hx y) (he t₀).le) 0)
  intro x hx y t ht
  exact (mul_le_mul_iff_right₀ (he t)).mp (by simpa only [zero_add] using h x hx y t ht)

/-- Strip eigenmode data: the elliptic spatial sign convention is the same as in 1D. -/
structure NegativeEigenmodeStrip {S : Strip2D} (P : Parabolic2DProblem S.interior)
    (us ψ : ℝ → ℝ → ℝ) (μ : ℝ) where
  steady : StripEllipticJet2D S us
  mode : StripEllipticJet2D S ψ
  left_zero : ∀ y, ψ S.domX.a y = 0
  right_zero : ∀ y, ψ S.domX.b y = 0
  positive : ∀ x ∈ S.domX.interior, ∀ y, 0 < ψ x y
  upper : ∀ x ∈ S.domX.closed, ∀ y, ψ x y ≤ 1
  peakX : ℝ
  peakY : ℝ
  peak_mem : peakX ∈ S.domX.interior
  peak_value : ψ peakX peakY = 1
  q : ℝ → ℝ → ℝ
  eigen : ∀ x ∈ S.domX.interior, ∀ y,
    -P.a11 x y * mode.uxx x y - P.a22 x y * mode.uyy x y +
      P.b1 x y * mode.ux x y + P.b2 x y * mode.uy x y + q x y * ψ x y = μ * ψ x y
  equilibrium : ∀ x ∈ S.domX.interior, ∀ y t, P.residualOn steady.toInteriorJet2D x y t 0 = 0

def StripEscapeEstimate {S : Strip2D} {P : Parabolic2DProblem S.interior}
    {us ψ μ} (E : NegativeEigenmodeStrip P us ψ μ) (σ η d : ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 (escapeTime σ η d), ∀ x ∈ S.domX.closed, ∀ y,
    us x y + growingAmplitude σ d t * ψ x y ≤ u x y t) ∧
  η ≤ u E.peakX E.peakY (escapeTime σ η d) - us E.peakX E.peakY ∧ σ < -μ

theorem a5_spec_2d_strip_negative_eigenvalue_escape {S : Strip2D} {P : Parabolic2DProblem S.interior}
    {us ψ : ℝ → ℝ → ℝ} {μ σ η d γ : ℝ} {ω : ℝ → ℝ} (E : NegativeEigenmodeStrip P us ψ μ)
    (hσ : 0 < σ) (hd : 0 < d) (hdη : d < η) (hgap : ω η < -μ - σ)
    (hω : ∀ a ∈ Icc 0 η, ω a ≤ ω η)
    (hN : ∀ x ∈ S.domX.interior, ∀ y t, ∀ a ∈ Icc d η,
      |P.reaction x y t (us x y) - P.reaction x y t (us x y + a * ψ x y) + E.q x y * (a * ψ x y)| ≤
        ω a * a * ψ x y)
    (hD : StripQuadraticDriftBound S P.b1) {u : ℝ → ℝ → ℝ → ℝ}
    (U : StripParabolicWindowJet2D S 0 (escapeTime σ η d) u)
    (hu : ∀ x ∈ S.domX.interior, ∀ y t, ∀ ht : t ∈ Ioo 0 (escapeTime σ η d),
      P.residualOn (U.space t (Ioo_subset_Icc_self ht)).toInteriorJet2D x y t (U.ut x y t) = 0)
    (hb : ∀ y t, t ∈ Ioc 0 (escapeTime σ η d) → us S.domX.a y ≤ u S.domX.a y t ∧ us S.domX.b y ≤ u S.domX.b y t)
    (hi : ∀ x ∈ S.domX.closed, ∀ y, us x y + d * ψ x y ≤ u x y 0)
    (hsec : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo 0 (escapeTime σ η d) →
      let l := us x y + growingAmplitude σ d t * ψ x y
      u x y t < l → γ * (l - u x y t) ≤ P.reaction x y t l - P.reaction x y t (u x y t)) :
    StripEscapeEstimate E σ η d u := by
  obtain ⟨htd, ha0, ha1, hA⟩ := growing_subsolution_amplitude_props hσ hd hdη hgap
  let L := affineStripWindow (stationaryStripWindow E.steady 0 (escapeTime σ η d))
    (stationaryStripWindow E.mode 0 (escapeTime σ η d))
    (a := growingAmplitude σ d) (a' := fun t => σ * growingAmplitude σ d t)
    (by unfold growingAmplitude; fun_prop) (fun t _ => growing_deriv σ d t)
  have ho : StripWindowOrder P (.dirichlet 0) (.dirichlet 0) L U := by
    constructor
    · intro x hx y t ht
      let a := growingAmplitude σ d t
      have ha := hA t (Ioo_subset_Icc_self ht)
      have ha' := hd.le.trans ha.1
      have hp := (E.positive x hx y).le
      have hn := (hN x hx y t a ⟨ha.1, ha.2.1⟩).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hω a ⟨ha', ha.2.1⟩) ha') hp)
      have h := mode_residual_nonpos ha' hp hn (show σ + μ + ω η ≤ 0 by linarith)
      have he := congrArg (a * ·) (E.eigen x hx y)
      have hs := E.equilibrium x hx y t
      rw [hu x hx y t ht]
      dsimp [L, affineStripWindow, stationaryStripWindow, affineStripSpace,
        Parabolic2DProblem.residualOn, Parabolic2DProblem.parabolicResidual]
      unfold Parabolic2DProblem.residualOn Parabolic2DProblem.parabolicResidual at hs
      linarith only [h, he, hs]
    · intro y t ht
      have hh : us S.domX.a y ≤ u S.domX.a y t := by
        rcases ht.1.eq_or_lt with he | hpos
        · subst t
          simpa [E.left_zero] using hi S.domX.a ⟨le_rfl, S.domX.hab.le⟩ y
        · exact (hb y t ⟨hpos, ht.2⟩).1
      simpa [BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
        BoundaryOp1D.evalLeft, E.left_zero] using hh
    · intro y t ht
      have hh : us S.domX.b y ≤ u S.domX.b y t := by
        rcases ht.1.eq_or_lt with he | hpos
        · subst t
          simpa [E.right_zero] using hi S.domX.b ⟨S.domX.hab.le, le_rfl⟩ y
        · exact (hb y t ⟨hpos, ht.2⟩).2
      simpa [BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
        BoundaryOp1D.evalRight, E.right_zero] using hh
  have hB : (BoundaryOp2D.dirichlet 0).IsOutwardNonneg := by
    norm_num [BoundaryOp2D.dirichlet, BoundaryOp2D.IsOutwardNonneg]
  have h := strip_compare_secant P L U hB hB hD ho (fun x hx y => by rw [ha0]; exact hi x hx y) hsec
  refine ⟨fun t ht x hx y => h x hx y t ht, ?_, ?_⟩
  · have hh := h E.peakX (Ioo_subset_Icc_self E.peak_mem) E.peakY _ ⟨htd.le, le_rfl⟩
    rw [ha1, E.peak_value, mul_one] at hh
    linarith
  · have hωη : 0 ≤ ω η := by
      have hh := (abs_nonneg _).trans (hN E.peakX E.peak_mem E.peakY 0 η ⟨hdη.le, le_rfl⟩)
      rw [E.peak_value, mul_one] at hh
      exact nonneg_of_mul_nonneg_left hh (hd.trans hdη)
    linarith

/-- A certified comparison implication does not assert existence of a nonlinear solution. -/
def StripEscapeEstimate.dispatch {S : Strip2D} {P : Parabolic2DProblem S.interior} {us ψ μ}
    {E : NegativeEigenmodeStrip P us ψ μ} {σ η d u} (h : StripEscapeEstimate E σ η d u) :
    HonestM6bDispatch (StripEscapeEstimate E σ η d u) :=
  ⟨.certified h, .conditionalContractImplication, some .conditionalImplicationProved, by rintro ⟨⟩⟩

/-- A supplied solution along each small positive modal ray suffices for Lyapunov escape.
The initial perturbations are exactly `dψ`, not an entire positive-cone neighborhood. -/
theorem a5_spec_1d_lyapunov_instability {P : Parabolic1DProblem} {us ψ : ℝ → ℝ}
    {μ σ η : ℝ} {ω : ℝ → ℝ} (E : NegativeEigenmode1D P us ψ μ)
    (hσ : 0 < σ) (hgap : ω η < -μ - σ) (hη : 0 < η) (hD : QuadraticBarrierDriftBound P)
    (hω : ∀ a ∈ Icc 0 η, ω a ≤ ω η)
    (hN : ∀ x ∈ P.dom.interior, ∀ t, ∀ a ∈ Icc 0 η,
      |P.reaction x t (us x) - P.reaction x t (us x + a * ψ x) + E.q x * (a * ψ x)| ≤ ω a * a * ψ x)
    (hSol : ∀ d ∈ Ioo 0 η, ∃ (u : ℝ → ℝ → ℝ) (U : WeakParabolicWindowOn P.dom 0 (escapeTime σ η d) u),
      (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc 0 (escapeTime σ η d)),
        P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0) ∧
      (∀ t ∈ Ioc 0 (escapeTime σ η d), us P.dom.a ≤ u P.dom.a t ∧ us P.dom.b ≤ u P.dom.b t) ∧
      (∀ x ∈ P.dom.closed, u x 0 = us x + d * ψ x) ∧
      ∃ γ : ℝ, ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc 0 (escapeTime σ η d),
        let l := us x + growingAmplitude σ d t * ψ x
        u x t < l → γ * (l - u x t) ≤ P.reaction x t l - P.reaction x t (u x t)) :
    ∀ δ > 0, let d := min (δ / 2) (η / 2)
      ∃ (u : ℝ → ℝ → ℝ) (U : WeakParabolicWindowOn P.dom 0 (escapeTime σ η d) u),
        0 < escapeTime σ η d ∧ d < δ ∧
        (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc 0 (escapeTime σ η d)),
          P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0) ∧
        (∀ t ∈ Ioc 0 (escapeTime σ η d), us P.dom.a ≤ u P.dom.a t ∧ us P.dom.b ≤ u P.dom.b t) ∧
        (∀ x ∈ P.dom.closed, u x 0 = us x + d * ψ x ∧ |u x 0 - us x| ≤ d) ∧
        η ≤ |u E.peak (escapeTime σ η d) - us E.peak| := by
  intro δ hδ d
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdη : d < η := (min_le_right _ _).trans_lt (by linarith)
  have hdδ : d < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨u, U, hu, hb, hi, γ, hsec⟩ := hSol d ⟨hd, hdη⟩
  have h := a5_spec_1d_negative_eigenvalue_escape E hσ hd hdη hgap hω
    (fun x hx t a ha => hN x hx t a ⟨hd.le.trans ha.1, ha.2⟩) hD U hu hb
    (fun x hx => (hi x hx).ge) hsec
  refine ⟨u, U, (growing_subsolution_amplitude_props hσ hd hdη hgap).1, hdδ, hu, hb,
    fun x hx => ⟨hi x hx, ?_⟩, h.2.1.trans (le_abs_self _)⟩
  have hp : 0 ≤ ψ x := by
    rcases hx.1.eq_or_lt with rfl | hl
    · rw [E.left_zero]
    rcases hx.2.eq_or_lt with rfl | hr
    · rw [E.right_zero]
    exact (E.positive x ⟨hl, hr⟩).le
  rw [hi x hx, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hd.le hp)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (E.upper x hx) hd.le

/-- Domain used for the constant-coefficient model and higher-mode counterexample. -/
def sineDomain : Domain1D := ⟨0, Real.pi, Real.pi_pos⟩

private def sinSpaceJet : SpaceJet2On sineDomain Real.sin where
  fx := Real.cos
  fxx x := -Real.sin x
  interior_deriv x _ := ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x⟩
  left_deriv := (Real.hasDerivAt_sin _).hasDerivWithinAt
  right_deriv := (Real.hasDerivAt_sin _).hasDerivWithinAt

private def zeroSpaceJet (D : Domain1D) : SpaceJet2On D 0 where
  fx := 0
  fxx := 0
  interior_deriv x _ := ⟨hasDerivAt_const x 0, hasDerivAt_const x 0⟩
  left_deriv := hasDerivWithinAt_const _ _ 0
  right_deriv := hasDerivWithinAt_const _ _ 0

/-- The nonzero slope is obtained on both halves by Jordan's inequality. -/
theorem sine_mode_boundary_hopf : HasBoundaryHopfSlope sineDomain Real.sin (2 / Real.pi) := by
  refine ⟨by positivity, ?_, Real.sin_zero, Real.sin_pi⟩
  intro x hx
  change x ∈ Icc 0 Real.pi at hx
  by_cases hm : x ≤ Real.pi / 2
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      (by simpa only [sineDomain, sub_zero] using Real.mul_le_sin hx.1 hm)
  · have h := Real.mul_le_sin (sub_nonneg.mpr hx.2) (by linarith)
    rw [Real.sin_pi_sub] at h
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h

/-- The sign convention is `uₜ - uₓₓ - b u = 0`, with homogeneous Dirichlet traces. -/
def sineEscapeProblem (b : ℝ) : Parabolic1DProblem where
  dom := sineDomain
  timeMode := .stationary
  eps := 1
  heps := one_pos
  nu := 1
  hnu := one_pos
  drift := 0
  reaction _ _ p := -b * p
  source := 0
  bcLeft := .dirichlet 0
  bcRight := .dirichlet 0

def sine_negative_eigenmode (b : ℝ) : NegativeEigenmode1D (sineEscapeProblem b) 0 Real.sin (1 - b) where
  steady := zeroSpaceJet _
  mode := sinSpaceJet
  left_zero := Real.sin_zero
  right_zero := Real.sin_pi
  positive := fun _ hx => sine_mode_boundary_hopf.interior_pos hx
  upper := fun x _ => Real.sin_le_one x
  peak := Real.pi / 2
  peak_mem := ⟨by positivity, by change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]⟩
  peak_value := Real.sin_pi_div_two
  q := fun _ => -b
  eigen x _ := by change -1 * (-Real.sin x) + 0 * Real.cos x + -b * Real.sin x = _; ring
  equilibrium _ _ _ := by simp [Parabolic1DProblem.stdResidual, sineEscapeProblem, zeroSpaceJet]

/-- An exact solution realizes escape without an existence or comparison hypothesis. -/
theorem a5_spec_1d_sin_unconditional_escape {b d η : ℝ} (hb : 1 < b) (hd : 0 < d) (hdη : d < η) :
    let t_d := escapeTime (b - 1) η d
    let u : ℝ → ℝ → ℝ := fun x t => growingAmplitude (b - 1) d t * Real.sin x
    1 - b < 0 ∧ 0 < t_d ∧
    IsWeakWindowSolution (sineEscapeProblem b) 0 t_d u (fun x => d * Real.sin x) ∧
    η ≤ u (Real.pi / 2) t_d - (0 : ℝ) := by
  have ha := growing_subsolution_amplitude_props (μ := -b) (Ω := 0) (sub_pos.mpr hb) hd hdη (by linarith)
  let t_d := escapeTime (b - 1) η d
  let a := growingAmplitude (b - 1) d
  let u := fun x t => a t * Real.sin x
  let V : WeakParabolicWindowOn sineDomain 0 t_d u :=
    { continuous := (show Continuous (fun p : ℝ × ℝ => u p.1 p.2) by unfold u a growingAmplitude; fun_prop).continuousOn
      space := fun t _ =>
        { fx := fun x => a t * Real.cos x
          fxx := fun x => a t * -Real.sin x
          interior_deriv := fun x _ => ⟨(Real.hasDerivAt_sin x).const_mul _, (Real.hasDerivAt_cos x).const_mul _⟩
          left_deriv := ((Real.hasDerivAt_sin _).const_mul _).hasDerivWithinAt
          right_deriv := ((Real.hasDerivAt_sin _).const_mul _).hasDerivWithinAt }
      ut := fun x t => (b - 1) * a t * Real.sin x
      time := fun x _ t _ => ((growing_deriv (b - 1) d t).mul_const (Real.sin x)).hasDerivWithinAt }
  refine ⟨by linarith, ha.1, ⟨V, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x _
    change growingAmplitude (b - 1) d 0 * Real.sin x = d * Real.sin x
    rw [ha.2.1]
  · intro x _ t _
    change (b - 1) * a t * Real.sin x - 1 * (a t * -Real.sin x) + 0 * (a t * Real.cos x) +
      -b * (a t * Real.sin x) - 0 = 0
    ring
  · intro t _
    simp [sineEscapeProblem, BoundaryOp1D.dirichlet, BoundaryOp1D.evalLeft, sineDomain, Real.sin_zero]
  · intro t _
    simp [sineEscapeProblem, BoundaryOp1D.dirichlet, BoundaryOp1D.evalRight, sineDomain, Real.sin_pi]
  · simp [ha.2.2.1, Real.sin_pi_div_two]

theorem higher_mode_sin2x_changes_sign_not_in_positive_cone :
    (∃ x ∈ sineDomain.interior, 0 < Real.sin (2 * x)) ∧
    (∃ x ∈ sineDomain.interior, Real.sin (2 * x) < 0) ∧
    (fun x => Real.sin (2 * x)) ∉ C0ZeroDirichletCone sineDomain := by
  have h₁ : Real.pi / 4 ∈ sineDomain.interior :=
    ⟨by positivity, by change Real.pi / 4 < Real.pi; linarith [Real.pi_pos]⟩
  have h₂ : 3 * Real.pi / 4 ∈ sineDomain.interior :=
    ⟨by positivity, by change 3 * Real.pi / 4 < Real.pi; linarith [Real.pi_pos]⟩
  have hp : 0 < Real.sin (2 * (Real.pi / 4)) := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  have hn : Real.sin (2 * (3 * Real.pi / 4)) < 0 := by
    rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  exact ⟨⟨_, h₁, hp⟩, ⟨_, h₂, hn⟩, fun h => (not_lt_of_ge (h.2.2.2 _ (Ioo_subset_Icc_self h₂))) hn⟩

/-- Finite-window pointwise estimate, quantified over all initial bounds. -/
def WindowDecay {X : Type*} (t₀ t₁ : ℝ) (z : X → ℝ → ℝ) (C γ : ℝ) : Prop :=
  ∀ M : ℝ, (∀ x, |z x t₀| ≤ M) → ∀ x t, t ∈ Icc t₀ t₁ →
    |z x t| ≤ C * Real.exp (-γ * (t - t₀)) * M

/-- The Floquet multiplier for a positive decay rate over a positive period. -/
theorem positive_rate_period_multiplier {γ T : ℝ} (hγ : 0 < γ) (hT : 0 < T) :
    AdmissibleDecayRate .discrete (Real.exp (-γ * T)) ∧ ∀ n : ℕ,
      Real.exp (-γ * ((n : ℝ) * T)) = Real.exp (-γ * T) ^ n := by
  refine ⟨⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) hT)⟩, ?_⟩
  intro n
  rw [← Real.exp_nat_mul]; congr 1; ring

def linearizedResidual1D (P : Parabolic1DProblem) (c : ℝ → ℝ → ℝ) (x t p pt px pxx : ℝ) : ℝ :=
  pt - P.nu * pxx + P.drift x * px + c x t * p

/-- The pair difference `z = u-v` is tested using its actual secant coefficient `c`.
The strictly positive `w` is a supersolution of the same homogeneous linearized residual and traces. -/
structure StrictBarrier1DWindow (P : Parabolic1DProblem) (t₀ t₁ : ℝ) (z w : ℝ → ℝ → ℝ)
    (c₁ c₂ γ : ℝ) where
  differenceJet : WeakParabolicWindowOn P.dom t₀ t₁ z
  weightJet : WeakParabolicWindowOn P.dom t₀ t₁ w
  coefficient : ℝ → ℝ → ℝ
  lowerSecant : ℝ
  secant_ge : ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc t₀ t₁, lowerSecant ≤ coefficient x t
  left_valid : P.bcLeft.IsOutwardNonneg
  right_valid : P.bcRight.IsOutwardNonneg
  driftBound : QuadraticBarrierDriftBound P
  bounds : ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t₀ t₁, c₁ ≤ w x t ∧ w x t ≤ c₂
  difference_eq : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t₀ t₁),
    linearizedResidual1D P coefficient x t (z x t) (differenceJet.ut x t) ((differenceJet.space t ht).fx x)
      ((differenceJet.space t ht).fxx x) = 0
  difference_left : ∀ t (ht : t ∈ Ioc t₀ t₁),
    P.bcLeft.alpha * z P.dom.a t - P.bcLeft.beta * (differenceJet.space t ht).fx P.dom.a = 0
  difference_right : ∀ t (ht : t ∈ Ioc t₀ t₁),
    P.bcRight.alpha * z P.dom.b t + P.bcRight.beta * (differenceJet.space t ht).fx P.dom.b = 0
  weight_residual : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc t₀ t₁),
    γ * w x t ≤ linearizedResidual1D P coefficient x t (w x t) (weightJet.ut x t) ((weightJet.space t ht).fx x)
      ((weightJet.space t ht).fxx x)
  weight_left : ∀ t (ht : t ∈ Ioc t₀ t₁),
    0 < P.bcLeft.alpha * w P.dom.a t - P.bcLeft.beta * (weightJet.space t ht).fx P.dom.a
  weight_right : ∀ t (ht : t ∈ Ioc t₀ t₁),
    0 < P.bcRight.alpha * w P.dom.b t + P.bcRight.beta * (weightJet.space t ht).fx P.dom.b

/-- Strict-barrier comparison in the original coordinates, with no stationarity of the weight. -/
theorem nrs2010_1d_strict_barrier_decay {P : Parabolic1DProblem} {t₀ t₁ c₁ c₂ γ : ℝ}
    {z w : ℝ → ℝ → ℝ} (hc : 0 < c₁) (H : StrictBarrier1DWindow P t₀ t₁ z w c₁ c₂ γ) :
    WindowDecay t₀ t₁ (fun (x : P.dom.closed) t => z x t) (c₂ / c₁) γ := by
  intro M hi x t ht
  let a (s : ℝ) := M / c₁ * Real.exp (-γ * (s - t₀))
  have ha0 : a t₀ = M / c₁ := by simp [a]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hi x)
  have ha (s : ℝ) : 0 ≤ a s := mul_nonneg (div_nonneg hM hc.le) (Real.exp_pos _).le
  let Z := stationaryWindow1D (zeroSpaceJet P.dom) continuousOn_const t₀ t₁
  let B := affineWindow1D Z H.weightJet (a' := fun s => -γ * a s) (show Continuous a by unfold a; fun_prop)
    (fun s _ => by simpa [a, mul_left_comm] using (expRate_deriv (-γ) t₀ s).const_mul (M / c₁))
  let Q : Parabolic1DProblem := { P with reaction := fun x s p => H.coefficient x s * p, source := 0 }
  have hOne (s : ℝ) (hs : |s| = 1) : s * z x t ≤ a t * w x t := by
    let U := affineWindow1D Z H.differenceJet (a := fun _ => s) (a' := 0) continuous_const
      (fun r _ => hasDerivAt_const r s)
    have ho : WindowResidualLE (P := Q) U B := by
      constructor
      · intro y hy r hr
        have hu := congrArg (s * ·) (H.difference_eq y hy r hr)
        have hw := mul_le_mul_of_nonneg_left (H.weight_residual y hy r hr) (ha r)
        dsimp [Q, U, B, affineWindow1D, affineSpace1D, Z, stationaryWindow1D, zeroSpaceJet,
          Parabolic1DProblem.stdResidual]
        unfold linearizedResidual1D at hu hw
        linarith only [hu, hw]
      · intro r hr
        have hu := congrArg (s * ·) (H.difference_left r hr)
        have hw := mul_nonneg (ha r) (H.weight_left r hr).le
        dsimp [Q, U, B, affineWindow1D, affineSpace1D, Z, stationaryWindow1D, zeroSpaceJet, BoundaryOp1D.evalLeft]
        linarith only [hu, hw]
      · intro r hr
        have hu := congrArg (s * ·) (H.difference_right r hr)
        have hw := mul_nonneg (ha r) (H.weight_right r hr).le
        dsimp [Q, U, B, affineWindow1D, affineSpace1D, Z, stationaryWindow1D, zeroSpaceJet, BoundaryOp1D.evalRight]
        linarith only [hu, hw]
    have hini (y : ℝ) (hy : y ∈ P.dom.closed) : 0 + s * z y t₀ ≤ 0 + a t₀ * w y t₀ := by
      rw [zero_add, zero_add, ha0]
      calc
        s * z y t₀ ≤ |s * z y t₀| := le_abs_self _
        _ = |z y t₀| := by rw [abs_mul, hs, one_mul]
        _ ≤ M := hi ⟨y, hy⟩
        _ = M / c₁ * c₁ := (div_mul_cancel₀ _ hc.ne').symm
        _ ≤ M / c₁ * w y t₀ := mul_le_mul_of_nonneg_left (H.bounds y hy t₀ ⟨le_rfl, ht.1.trans ht.2⟩).1
          (div_nonneg hM hc.le)
    have hsec (y : ℝ) (hy : y ∈ P.dom.interior) (r : ℝ) (hr : r ∈ Ioc t₀ t₁)
        (h : 0 + a r * w y r < 0 + s * z y r) :
        H.lowerSecant * ((0 + s * z y r) - (0 + a r * w y r)) ≤
          Q.reaction y r (0 + s * z y r) - Q.reaction y r (0 + a r * w y r) := by
      dsimp [Q]
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_right (H.secant_ge y hy r hr) (sub_nonneg.mpr h.le)
    have hh := parabolic_window_comparison (P := Q) U B H.left_valid H.right_valid H.driftBound ho hini hsec x x.2 t ht
    simpa only [Pi.zero_apply, zero_add] using hh
  have hp := hOne 1 (by norm_num)
  have hn := hOne (-1) (by norm_num)
  calc
    |z x t| ≤ a t * w x t := abs_le.mpr ⟨by linarith, by simpa only [one_mul] using hp⟩
    _ ≤ a t * c₂ := mul_le_mul_of_nonneg_left (H.bounds x x.2 t ht).2 (ha t)
    _ = c₂ / c₁ * Real.exp (-γ * (t - t₀)) * M := by unfold a; ring

/-- A fixed-parameter certificate for a nonempty finite window. -/
def nrs2010_1d_strict_barrier_fixed_eps_stability {P : Parabolic1DProblem} {t₀ t₁ c₁ c₂ γ : ℝ}
    {z w : ℝ → ℝ → ℝ} (ht : t₀ ≤ t₁) (hc : 0 < c₁) (hγ : 0 < γ)
    (H : StrictBarrier1DWindow P t₀ t₁ z w c₁ c₂ γ) :
    FixedEpsExpStable .continuous P.eps (WindowDecay t₀ t₁ (fun (x : P.dom.closed) t => z x t)) :=
  ⟨P.heps, c₂ / c₁, γ, div_pos (hc.trans_le ((H.bounds P.dom.a ⟨le_rfl, P.dom.hab.le⟩ t₀ ⟨le_rfl, ht⟩).1.trans
    (H.bounds P.dom.a ⟨le_rfl, P.dom.hab.le⟩ t₀ ⟨le_rfl, ht⟩).2)) hc, hγ,
    nrs2010_1d_strict_barrier_decay hc H⟩

def nrs2010_1d_strict_barrier_uniform_eps_stability {ε₀ t₀ t₁ c₁ c₂ γ : ℝ} {P : ℝ → Parabolic1DProblem}
    {z w : ℝ → ℝ → ℝ → ℝ} (hε₀ : 0 < ε₀) (ht : t₀ ≤ t₁) (hc : 0 < c₁) (hγ : 0 < γ)
    (H : ∀ ε ∈ Ioc 0 ε₀, StrictBarrier1DWindow (P ε) t₀ t₁ (z ε) (w ε) c₁ c₂ γ) :
    UniformEpsExpStable .continuous ε₀ (fun ε => WindowDecay t₀ t₁ (fun (x : (P ε).dom.closed) t => z ε x t)) :=
  ⟨hε₀, c₂ / c₁, γ, (nrs2010_1d_strict_barrier_fixed_eps_stability ht hc hγ (H ε₀ ⟨hε₀, le_rfl⟩)).C_pos,
    hγ, fun ε hε => nrs2010_1d_strict_barrier_decay hc (H ε hε)⟩

def linearizedResidualStrip {S : Strip2D} (P : Parabolic2DProblem S.interior)
    (c : ℝ → ℝ → ℝ → ℝ) (x y t p pt px pxx py pyy : ℝ) : ℝ :=
  pt - P.a11 x y * pxx - P.a22 x y * pyy + P.b1 x y * px + P.b2 x y * py + c x y t * p

structure StrictBarrierStripWindow {S : Strip2D} (P : Parabolic2DProblem S.interior)
    (Bl Br : BoundaryOp2D) (t₀ t₁ : ℝ) (z w : ℝ → ℝ → ℝ → ℝ) (c₁ c₂ γ : ℝ) where
  differenceJet : StripParabolicWindowJet2D S t₀ t₁ z
  weightJet : StripParabolicWindowJet2D S t₀ t₁ w
  coefficient : ℝ → ℝ → ℝ → ℝ
  lowerSecant : ℝ
  secant_ge : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t₀ t₁ → lowerSecant ≤ coefficient x y t
  left_valid : Bl.IsOutwardNonneg
  right_valid : Br.IsOutwardNonneg
  driftBound : StripQuadraticDriftBound S P.b1
  bounds : ∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t₀ t₁ → c₁ ≤ w x y t ∧ w x y t ≤ c₂
  difference_eq : ∀ x ∈ S.domX.interior, ∀ y t (ht : t ∈ Ioo t₀ t₁),
    let J := differenceJet.space t (Ioo_subset_Icc_self ht)
    linearizedResidualStrip P coefficient x y t (z x y t) (differenceJet.ut x y t)
      (J.ux x y) (J.uxx x y) (J.uy x y) (J.uyy x y) = 0
  difference_left : ∀ y t (ht : t ∈ Icc t₀ t₁),
    Bl.alpha * z S.domX.a y t - Bl.beta * (differenceJet.space t ht).ux S.domX.a y = 0
  difference_right : ∀ y t (ht : t ∈ Icc t₀ t₁),
    Br.alpha * z S.domX.b y t + Br.beta * (differenceJet.space t ht).ux S.domX.b y = 0
  weight_residual : ∀ x ∈ S.domX.interior, ∀ y t (ht : t ∈ Ioo t₀ t₁),
    let J := weightJet.space t (Ioo_subset_Icc_self ht)
    γ * w x y t ≤ linearizedResidualStrip P coefficient x y t (w x y t) (weightJet.ut x y t)
      (J.ux x y) (J.uxx x y) (J.uy x y) (J.uyy x y)
  weight_left : ∀ y t (ht : t ∈ Icc t₀ t₁),
    0 < Bl.alpha * w S.domX.a y t - Bl.beta * (weightJet.space t ht).ux S.domX.a y
  weight_right : ∀ y t (ht : t ∈ Icc t₀ t₁),
    0 < Br.alpha * w S.domX.b y t + Br.beta * (weightJet.space t ht).ux S.domX.b y

theorem nrs2010_2d_strip_strict_barrier_decay {S : Strip2D} {P : Parabolic2DProblem S.interior}
    {Bl Br : BoundaryOp2D} {t₀ t₁ c₁ c₂ γ : ℝ} {z w : ℝ → ℝ → ℝ → ℝ}
    (hc : 0 < c₁) (H : StrictBarrierStripWindow P Bl Br t₀ t₁ z w c₁ c₂ γ) :
    WindowDecay t₀ t₁ (fun (p : S.domX.closed × ℝ) t => z p.1 p.2 t) (c₂ / c₁) γ := by
  intro M hi p t ht
  let a (s : ℝ) := M / c₁ * Real.exp (-γ * (s - t₀))
  have ha0 : a t₀ = M / c₁ := by simp [a]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hi p)
  have ha (s : ℝ) : 0 ≤ a s := mul_nonneg (div_nonneg hM hc.le) (Real.exp_pos _).le
  let Z := stationaryStripWindow (zeroStripJet S) t₀ t₁
  let B := affineStripWindow Z H.weightJet (a' := fun s => -γ * a s) (show Continuous a by unfold a; fun_prop)
    (fun s _ => by simpa [a, mul_left_comm] using (expRate_deriv (-γ) t₀ s).const_mul (M / c₁))
  let Q : Parabolic2DProblem S.interior := { P with reaction := fun x y s p => H.coefficient x y s * p, source := 0 }
  have hOne (s : ℝ) (hs : |s| = 1) : s * z p.1 p.2 t ≤ a t * w p.1 p.2 t := by
    let U := affineStripWindow Z H.differenceJet (a := fun _ => s) (a' := 0) continuous_const
      (fun r _ => hasDerivAt_const r s)
    have ho : StripWindowOrder Q Bl Br U B := by
      constructor
      · intro x hx y r hr
        have hu := congrArg (s * ·) (H.difference_eq x hx y r hr)
        have hw := mul_le_mul_of_nonneg_left (H.weight_residual x hx y r hr) (ha r)
        dsimp [Q, U, B, affineStripWindow, affineStripSpace, Z, stationaryStripWindow, zeroStripJet,
          Parabolic2DProblem.residualOn, Parabolic2DProblem.parabolicResidual]
        dsimp [linearizedResidualStrip] at hu hw
        linarith only [hu, hw]
      · intro y r hr
        have hu := congrArg (s * ·) (H.difference_left y r hr)
        have hw := mul_nonneg (ha r) (H.weight_left y r hr).le
        dsimp [U, B, affineStripWindow, affineStripSpace, Z, stationaryStripWindow, zeroStripJet,
          BoundaryOp2D.evalMinus, BoundaryOp2D.slice, BoundaryOp1D.evalLeft]
        linarith only [hu, hw]
      · intro y r hr
        have hu := congrArg (s * ·) (H.difference_right y r hr)
        have hw := mul_nonneg (ha r) (H.weight_right y r hr).le
        dsimp [U, B, affineStripWindow, affineStripSpace, Z, stationaryStripWindow, zeroStripJet,
          BoundaryOp2D.evalPlus, BoundaryOp2D.slice, BoundaryOp1D.evalRight]
        linarith only [hu, hw]
    have hini (x : ℝ) (hx : x ∈ S.domX.closed) (y : ℝ) : 0 + s * z x y t₀ ≤ 0 + a t₀ * w x y t₀ := by
      rw [zero_add, zero_add, ha0]
      calc
        s * z x y t₀ ≤ |s * z x y t₀| := le_abs_self _
        _ = |z x y t₀| := by rw [abs_mul, hs, one_mul]
        _ ≤ M := hi (⟨x, hx⟩, y)
        _ = M / c₁ * c₁ := (div_mul_cancel₀ _ hc.ne').symm
        _ ≤ M / c₁ * w x y t₀ := mul_le_mul_of_nonneg_left (H.bounds x hx y t₀ ⟨le_rfl, ht.1.trans ht.2⟩).1
          (div_nonneg hM hc.le)
    have hsec (x : ℝ) (hx : x ∈ S.domX.interior) (y r : ℝ) (hr : r ∈ Ioo t₀ t₁)
        (h : 0 + a r * w x y r < 0 + s * z x y r) :
        H.lowerSecant * ((0 + s * z x y r) - (0 + a r * w x y r)) ≤
          Q.reaction x y r (0 + s * z x y r) - Q.reaction x y r (0 + a r * w x y r) := by
      dsimp [Q]
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_right (H.secant_ge x hx y r hr) (sub_nonneg.mpr h.le)
    have hh := strip_compare_secant Q U B H.left_valid H.right_valid H.driftBound ho hini hsec p.1 p.1.2 p.2 t ht
    simpa only [zero_add] using hh
  have hp := hOne 1 (by norm_num)
  have hn := hOne (-1) (by norm_num)
  calc
    |z p.1 p.2 t| ≤ a t * w p.1 p.2 t := abs_le.mpr ⟨by linarith, by simpa only [one_mul] using hp⟩
    _ ≤ a t * c₂ := mul_le_mul_of_nonneg_left (H.bounds p.1 p.1.2 p.2 t ht).2 (ha t)
    _ = c₂ / c₁ * Real.exp (-γ * (t - t₀)) * M := by unfold a; ring

def nrs2010_2d_strip_strict_barrier_fixed_eps_stability {S : Strip2D} {P : Parabolic2DProblem S.interior}
    {Bl Br : BoundaryOp2D} {ε t₀ t₁ c₁ c₂ γ : ℝ} {z w : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (ht : t₀ ≤ t₁) (hc : 0 < c₁) (hγ : 0 < γ)
    (H : StrictBarrierStripWindow P Bl Br t₀ t₁ z w c₁ c₂ γ) :
    FixedEpsExpStable .continuous ε (WindowDecay t₀ t₁ (fun (p : S.domX.closed × ℝ) t => z p.1 p.2 t)) := by
  have hw := H.bounds S.domX.a ⟨le_rfl, S.domX.hab.le⟩ 0 t₀ ⟨le_rfl, ht⟩
  exact ⟨hε, c₂ / c₁, γ, div_pos (hc.trans_le (hw.1.trans hw.2)) hc, hγ,
    nrs2010_2d_strip_strict_barrier_decay hc H⟩

def nrs2010_2d_strip_strict_barrier_uniform_eps_stability {S : Strip2D} {P : ℝ → Parabolic2DProblem S.interior}
    {Bl Br : ℝ → BoundaryOp2D} {ε₀ t₀ t₁ c₁ c₂ γ : ℝ} {z w : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hε₀ : 0 < ε₀) (ht : t₀ ≤ t₁) (hc : 0 < c₁) (hγ : 0 < γ)
    (H : ∀ ε ∈ Ioc 0 ε₀, StrictBarrierStripWindow (P ε) (Bl ε) (Br ε) t₀ t₁ (z ε) (w ε) c₁ c₂ γ) :
    UniformEpsExpStable .continuous ε₀ (fun ε => WindowDecay t₀ t₁ (fun (p : S.domX.closed × ℝ) t => z ε p.1 p.2 t)) :=
  ⟨hε₀, c₂ / c₁, γ, (nrs2010_2d_strip_strict_barrier_fixed_eps_stability hε₀ ht hc hγ (H ε₀ ⟨hε₀, le_rfl⟩)).C_pos,
    hγ, fun ε hε => nrs2010_2d_strip_strict_barrier_decay hc (H ε hε)⟩

/-- A positive linear operator with a nonzero, nonnegative order unit. The order ideal
controlled by `e` is not assumed to be the entire function space. -/
structure OrderUnitPositiveOperator (X : Type*) where
  e : X → ℝ
  nonneg : ∀ x, 0 ≤ e x
  nonzero : ∃ x, 0 < e x
  K : (X → ℝ) →ₗ[ℝ] (X → ℝ)
  monotone : Monotone K

def OrderUnitIdeal {X : Type*} (e : X → ℝ) : Set (X → ℝ) :=
  {v | ∃ M : ℝ, ∀ x, |v x| ≤ M * e x}

private theorem iterate_upper_of_sub_eigen {X : Type*} (K : OrderUnitPositiveOperator X)
    {v w : X → ℝ} {M ρ : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hsub : K.K w ≤ ρ • w)
    (hv : v ≤ M • w) (n : ℕ) : (K.K^[n]) v ≤ (M * ρ ^ n) • w := by
  induction n with
  | zero => simpa only [iterate_zero_apply, pow_zero, mul_one] using hv
  | succ n ih =>
    rw [iterate_succ_apply']
    calc
      K.K ((K.K^[n]) v) ≤ K.K ((M * ρ ^ n) • w) := K.monotone ih
      _ = (M * ρ ^ n) • K.K w := K.K.map_smul _ _
      _ ≤ (M * ρ ^ n) • (ρ • w) := fun x => mul_le_mul_of_nonneg_left (hsub x) (mul_nonneg hM (pow_nonneg hρ _))
      _ = (M * ρ ^ (n + 1)) • w := by rw [smul_smul, pow_succ, mul_assoc]

private theorem iterate_neg {X : Type*} (K : OrderUnitPositiveOperator X) (v : X → ℝ) (n : ℕ) :
    (K.K^[n]) (-v) = -((K.K^[n]) v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, map_neg]

private theorem sub_eigen_multiplier_nonneg {X : Type*} {K : OrderUnitPositiveOperator X}
    {w : X → ℝ} {c₁ ρ : ℝ} (hc : 0 < c₁) (hw : c₁ • K.e ≤ w)
    (hsub : K.K w ≤ ρ • w) : 0 ≤ ρ := by
  obtain ⟨x, hx⟩ := K.nonzero
  have hw0 : 0 ≤ w := fun y => (mul_nonneg hc.le (K.nonneg y)).trans (hw y)
  have hkw : 0 ≤ K.K w := by simpa only [map_zero] using K.monotone hw0
  exact nonneg_of_mul_nonneg_left ((hkw x).trans (hsub x))
    ((mul_pos hc hx).trans_le (hw x))

/-- Sharp comparison constant from the two-sided order-unit bounds. The sub-eigenvalue
inequality already forces `ρ ≥ 0`; `ρ < 1` is only needed for a stability certificate. -/
theorem order_unit_sub_eigen_geometric_decay {X : Type*} (K : OrderUnitPositiveOperator X)
    {w v : X → ℝ} {c₁ c₂ ρ M : ℝ} (hc : 0 < c₁)
    (hw : c₁ • K.e ≤ w) (hw' : w ≤ c₂ • K.e) (hsub : K.K w ≤ ρ • w)
    (hv : ∀ x, |v x| ≤ M * K.e x) (n : ℕ) (x : X) :
    |(K.K^[n]) v x| ≤ (M * c₂ / c₁) * ρ ^ n * K.e x := by
  have hρ := sub_eigen_multiplier_nonneg hc hw hsub
  obtain ⟨x₀, hx₀⟩ := K.nonzero
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hv x₀)) hx₀
  let A := M / c₁
  have hA : 0 ≤ A := div_nonneg hM hc.le
  have hbound (y : X) : |v y| ≤ A * w y := by
    calc
      |v y| ≤ M * K.e y := hv y
      _ = A * (c₁ * K.e y) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
      _ ≤ A * w y := mul_le_mul_of_nonneg_left (hw y) hA
  have hpos := iterate_upper_of_sub_eigen K hρ hA hsub (v := v) (fun y => (le_abs_self _).trans (hbound y)) n x
  have hneg := iterate_upper_of_sub_eigen K hρ hA hsub (v := -v) (fun y => (neg_le_abs _).trans (hbound y)) n x
  rw [iterate_neg] at hneg
  change (K.K^[n]) v x ≤ A * ρ ^ n * w x at hpos
  change -((K.K^[n]) v x) ≤ A * ρ ^ n * w x at hneg
  calc
    |(K.K^[n]) v x| ≤ A * ρ ^ n * w x := abs_le.mpr ⟨neg_le.mp hneg, hpos⟩
    _ ≤ A * ρ ^ n * (c₂ * K.e x) := mul_le_mul_of_nonneg_left (hw' x) (mul_nonneg hA (pow_nonneg hρ _))
    _ = _ := by unfold A; ring

theorem order_unit_ideal_preserved_of_sub_eigen {X : Type*} (K : OrderUnitPositiveOperator X)
    {w : X → ℝ} {c₁ c₂ ρ : ℝ} (hc : 0 < c₁) (hw : c₁ • K.e ≤ w)
    (hw' : w ≤ c₂ • K.e) (hsub : K.K w ≤ ρ • w) : MapsTo K.K (OrderUnitIdeal K.e) (OrderUnitIdeal K.e) := by
  rintro v ⟨M, hM⟩
  refine ⟨(M * c₂ / c₁) * ρ ^ 1, fun x => ?_⟩
  simpa only [iterate_one] using order_unit_sub_eigen_geometric_decay K hc hw hw' hsub hM 1 x

def order_unit_fixed_eps_stability {X : Type*} (K : OrderUnitPositiveOperator X)
    {w : X → ℝ} {ε c₁ c₂ ρ : ℝ} (hε : 0 < ε) (hc : 0 < c₁) (hρ : ρ < 1)
    (hw : c₁ • K.e ≤ w) (hw' : w ≤ c₂ • K.e) (hsub : K.K w ≤ ρ • w) :
    FixedEpsExpStable .discrete ε (fun C r => ∀ (v : X → ℝ) (M : ℝ), (∀ x, |v x| ≤ M * K.e x) →
      ∀ n : ℕ, ∀ x, |(K.K^[n]) v x| ≤ C * M * r ^ n * K.e x) := by
  have hc' : c₁ ≤ c₂ := by
    obtain ⟨x, hx⟩ := K.nonzero
    exact (mul_le_mul_iff_left₀ hx).mp ((hw x).trans (hw' x))
  refine ⟨hε, c₂ / c₁, ρ, div_pos (hc.trans_le hc') hc,
    ⟨sub_eigen_multiplier_nonneg hc hw hsub, hρ⟩, fun v M hv n y => ?_⟩
  rw [show c₂ / c₁ * M = M * c₂ / c₁ by ring]
  exact order_unit_sub_eigen_geometric_decay K hc hw hw' hsub hv n y

private theorem iterate_lower_of_super_eigen {X : Type*} (K : OrderUnitPositiveOperator X) {w : X → ℝ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsub : ρ • w ≤ K.K w) (n : ℕ) : ρ ^ n • w ≤ (K.K^[n]) w := by
  induction n with
  | zero => simp only [pow_zero, one_smul, iterate_zero_apply, le_rfl]
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ, ← smul_smul]
    calc
      ρ ^ n • (ρ • w) ≤ ρ ^ n • K.K w := fun x => mul_le_mul_of_nonneg_left (hsub x) (pow_nonneg hρ _)
      _ = K.K (ρ ^ n • w) := (K.K.map_smul _ _).symm
      _ ≤ _ := K.monotone ih

/-- An active order-unit point witnesses genuine unbounded growth of the super-eigenmode. -/
theorem order_unit_super_eigen_geometric_growth {X : Type*} (K : OrderUnitPositiveOperator X)
    {w : X → ℝ} {c₁ ρ : ℝ} (hc : 0 < c₁) (hρ : 1 < ρ) (hw : c₁ • K.e ≤ w)
    (hsuper : ρ • w ≤ K.K w) :
    (∀ n : ℕ, ρ ^ n • w ≤ (K.K^[n]) w) ∧
      ∃ x, Filter.Tendsto (fun n : ℕ => (K.K^[n]) w x) Filter.atTop Filter.atTop := by
  have h := iterate_lower_of_super_eigen K (by linarith) hsuper
  obtain ⟨x, hx⟩ := K.nonzero
  have hwx : 0 < w x := (mul_pos hc hx).trans_le (hw x)
  refine ⟨h, x, Filter.tendsto_atTop_mono (fun n => h n x) ?_⟩
  exact (Filter.Tendsto.atTop_mul_const hwx (tendsto_pow_atTop_atTop_of_one_lt hρ))

/-- This bridge assumes the norm really is the order-unit norm, and that the bounded
operator represents `K`. It does not construct an eigenpair or a monodromy map. -/
structure OrderUnitNormModel {X : Type*} (K : OrderUnitPositiveOperator X) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eval : E →ₗ[ℝ] (X → ℝ)
  norm_ball : ∀ v : E, ∀ M : ℝ, ‖v‖ ≤ M ↔ ∀ x, |eval v x| ≤ M * K.e x
  op : E →L[ℝ] E
  intertwines : ∀ v, eval (op v) = K.K (eval v)

private theorem OrderUnitNormModel.eval_pow {X E : Type*} {K : OrderUnitPositiveOperator X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : OrderUnitNormModel K E) (v : E) (n : ℕ) :
    A.eval ((A.op ^ n) v) = (K.K^[n]) (A.eval v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change A.eval (A.op ((A.op ^ n) v)) = _
    rw [A.intertwines, ih, iterate_succ_apply']

theorem order_unit_sub_eigen_operator_norm {X E : Type*} {K : OrderUnitPositiveOperator X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : OrderUnitNormModel K E)
    {w : X → ℝ} {c₁ c₂ ρ : ℝ} (hc : 0 < c₁) (hw : c₁ • K.e ≤ w)
    (hw' : w ≤ c₂ • K.e) (hsub : K.K w ≤ ρ • w) (n : ℕ) :
    ‖A.op ^ n‖ ≤ c₂ / c₁ * ρ ^ n := by
  have hρ := sub_eigen_multiplier_nonneg hc hw hsub
  obtain ⟨x₀, hx₀⟩ := K.nonzero
  have hc₂ : 0 < c₂ := hc.trans_le ((mul_le_mul_iff_left₀ hx₀).mp ((hw x₀).trans (hw' x₀)))
  refine (A.op ^ n).opNorm_le_bound (by positivity) fun v => (A.norm_ball _ _).mpr fun x => ?_
  rw [A.eval_pow]
  have hv := (A.norm_ball v ‖v‖).mp le_rfl
  convert order_unit_sub_eigen_geometric_decay K hc hw hw' hsub hv n x using 1
  ring

/-- A nonzero represented super-eigenvector forces the same growth in the norm of the powers. -/
theorem order_unit_super_eigen_operator_norm {X E : Type*} {K : OrderUnitPositiveOperator X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : OrderUnitNormModel K E) {v : E}
    {c₁ ρ : ℝ} (hc : 0 < c₁) (hρ : 0 ≤ ρ) (hw : c₁ • K.e ≤ A.eval v)
    (hsuper : ρ • A.eval v ≤ K.K (A.eval v)) (n : ℕ) : ρ ^ n ≤ ‖A.op ^ n‖ := by
  have h := iterate_lower_of_super_eigen K hρ hsuper n
  have hv (x : X) : 0 ≤ A.eval v x := (mul_nonneg hc.le (K.nonneg x)).trans (hw x)
  have hnorm : 0 < ‖v‖ := by
    obtain ⟨x, hx⟩ := K.nonzero
    have hp := (mul_pos hc hx).trans_le (hw x)
    by_contra! hbad
    have ha := ((A.norm_ball v 0).mp hbad) x
    rw [zero_mul, abs_of_pos hp] at ha
    exact hp.not_ge ha
  have hl : ‖ρ ^ n • v‖ ≤ ‖(A.op ^ n) v‖ := by
    refine (A.norm_ball _ _).mpr fun x => ?_
    rw [A.eval.map_smul, Pi.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hρ _) (hv x))]
    exact (h x).trans ((le_abs_self _).trans (A.eval_pow v n ▸
      (A.norm_ball ((A.op ^ n) v) ‖(A.op ^ n) v‖).mp le_rfl x))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hρ _)] at hl
  exact (mul_le_mul_iff_left₀ hnorm).mp (hl.trans ((A.op ^ n).le_opNorm v))

/-- A time-periodic coefficient can be positive at a frozen time even though its
one-period map is strictly contractive. The multiplier statement includes zero data. -/
theorem periodic_floquet_vs_frozen_time_counterexample (y₀ : ℝ) :
    let a : ℝ → ℝ := fun t => -1 + 2 * Real.cos (2 * Real.pi * t)
    let y : ℝ → ℝ := fun t => y₀ * Real.exp (-t + (1 / Real.pi) * Real.sin (2 * Real.pi * t))
    Periodic a 1 ∧ y 0 = y₀ ∧ (∀ t, HasDerivAt y (a t * y t) t) ∧
      a 0 = 1 ∧ 0 < a 0 ∧ Real.exp (-1) < 1 ∧
      (∀ t, y (t + 1) = Real.exp (-1) * y t) ∧
      (y₀ ≠ 0 → y 1 / y₀ = Real.exp (-1)) ∧
      ∀ t, |y t| ≤ Real.exp (1 / Real.pi) * Real.exp (-t) * |y₀| := by
  dsimp
  have arg (t : ℝ) : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  refine ⟨fun t => by rw [arg, Real.cos_add_two_pi], by simp, ?_, by norm_num, by norm_num,
    Real.exp_lt_one_iff.mpr (by norm_num), ?_, ?_, ?_⟩
  · intro t
    have hs := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t ((hasDerivAt_id t).const_mul (2 * Real.pi))
    have he := ((hasDerivAt_id t).neg.add (hs.const_mul (1 / Real.pi))).exp.const_mul y₀
    apply he.congr_deriv
    dsimp
    field_simp [Real.pi_ne_zero]
  · intro t
    rw [arg, Real.sin_add_two_pi, show -(t + 1) + 1 / Real.pi * Real.sin (2 * Real.pi * t) =
      -1 + (-t + 1 / Real.pi * Real.sin (2 * Real.pi * t)) by ring, Real.exp_add]
    ring
  · intro h
    rw [mul_one, Real.sin_two_pi, mul_zero, add_zero, mul_comm, mul_div_assoc, div_self h, mul_one]
  · intro t
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |y₀| * Real.exp (-t + 1 / Real.pi * Real.sin (2 * Real.pi * t)) ≤
          |y₀| * Real.exp (-t + 1 / Real.pi) := by
        gcongr
        exact (mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by positivity)).trans_eq (mul_one _)
      _ = _ := by rw [Real.exp_add]; ring

/-- The estimate on all powers bounds the actual real spectrum of the represented operator. -/
theorem order_unit_sub_eigen_spectral_radius {X E : Type*} {K : OrderUnitPositiveOperator X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : OrderUnitNormModel K E)
    {w : X → ℝ} {c₁ c₂ ρ : ℝ} (hc : 0 < c₁) (hw : c₁ • K.e ≤ w)
    (hw' : w ≤ c₂ • K.e) (hsub : K.K w ≤ ρ • w) :
    spectralRadius ℝ A.op ≤ ↑(Real.toNNReal ρ) := by
  have hρ := sub_eigen_multiplier_nonneg hc hw hsub
  have hone : ‖(1 : E →L[ℝ] E)‖ ≤ 1 :=
    (1 : E →L[ℝ] E).opNorm_le_bound zero_le_one (by intro v; change ‖v‖ ≤ 1 * ‖v‖; rw [one_mul])
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun k hk => ?_
  have hpow (n : ℕ) : ‖k‖ ^ n ≤ c₂ / c₁ * ρ ^ n := by
    have h := spectrum.subset_polynomial_aeval A.op (Polynomial.monomial n (1 : ℝ))
      ⟨k, hk, rfl⟩
    have hp : k ^ n ∈ spectrum ℝ (A.op ^ n) := by
      simpa only [Polynomial.eval_monomial, one_mul, Polynomial.aeval_monomial, map_one] using h
    have hn := spectrum.norm_le_norm_mul_of_mem hp
    rw [norm_pow] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left hone (norm_nonneg _)).trans
      (by rw [mul_one]; exact order_unit_sub_eigen_operator_norm A hc hw hw' hsub n))
  have hle : ‖k‖ ≤ ρ := by
    rcases hρ.eq_or_lt with he | hp
    · simpa only [← he, pow_one, mul_zero] using hpow 1
    · by_contra! hbad
      have hevent := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp).mpr hbad)).eventually
        (Filter.eventually_gt_atTop (c₂ / c₁))
      obtain ⟨n, hn⟩ := hevent.exists
      change c₂ / c₁ < (‖k‖ / ρ) ^ n at hn
      rw [div_pow, lt_div_iff₀ (pow_pos hp _)] at hn
      exact hn.not_ge (hpow n)
  apply ENNReal.coe_le_coe.mpr
  simpa only [norm_toNNReal] using Real.toNNReal_mono hle

/-- Convert a contraction already established in normalized variables into the original norm. -/
theorem weighted_window_decay {X : Type*} {t₀ t₁ c₁ c₂ γ : ℝ} {z w : X → ℝ → ℝ}
    (hc : 0 < c₁) (hw : ∀ x t, t ∈ Icc t₀ t₁ → c₁ ≤ w x t ∧ w x t ≤ c₂)
    (h : WindowDecay t₀ t₁ z 1 γ) :
    WindowDecay t₀ t₁ (fun x t => w x t * z x t) (c₂ / c₁) γ := by
  intro M hi x t ht
  have ht₀ : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  have h0 (y : X) : |z y t₀| ≤ M / c₁ := by
    apply (le_div_iff₀' hc).mpr
    have hy := hi y
    rw [abs_mul, abs_of_nonneg (hc.le.trans (hw y t₀ ht₀).1)] at hy
    exact (mul_le_mul_of_nonneg_right (hw y t₀ ht₀).1 (abs_nonneg _)).trans hy
  rw [abs_mul, abs_of_nonneg (hc.le.trans (hw x t ht).1)]
  calc
    w x t * |z x t| ≤ c₂ * |z x t| := mul_le_mul_of_nonneg_right (hw x t ht).2 (abs_nonneg _)
    _ ≤ c₂ * (1 * Real.exp (-γ * (t - t₀)) * (M / c₁)) :=
      mul_le_mul_of_nonneg_left (h _ h0 x t ht) (hc.le.trans ((hw x t ht).1.trans (hw x t ht).2))
    _ = _ := by ring

/-- Applies when the normalized pair (or the original pair for constant weight) satisfies
exactly the hypotheses of the frozen one-dimensional contraction theorem. -/
theorem nrs2010_1d_conjugate_exp_contraction {P : Parabolic1DProblem} {t₀ t₁ c₁ c₂ γ : ℝ}
    {u v w : ℝ → ℝ → ℝ} (hc : 0 < c₁)
    (hw : ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t₀ t₁, c₁ ≤ w x t ∧ w x t ≤ c₂)
    (U : IsWeakWindowSolution P t₀ t₁ u (fun x => u x t₀))
    (V : IsWeakWindowSolution P t₀ t₁ v (fun x => v x t₀))
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg) (hb : QuadraticBarrierDriftBound P)
    (hγ : ReactionSecantOn P (Ioc t₀ t₁) γ u v) :
    WindowDecay t₀ t₁ (fun (x : P.dom.closed) t => w x t * (u x t - v x t)) (c₂ / c₁) γ := by
  apply weighted_window_decay hc (fun (x : P.dom.closed) t ht => hw x x.2 t ht)
  intro M h0 x t ht
  simpa only [one_mul, mul_comm] using
    parabolic_window_exp_contraction U V hl hr hb (fun y hy => h0 ⟨y, hy⟩) hγ x x.2 t ht

/-- Applies when the normalized strip pair has the frozen contraction jets and boundary order. -/
theorem nrs2010_2d_strip_conjugate_exp_contraction {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {t₀ t₁ c₁ c₂ γ : ℝ} {Bl Br : BoundaryOp2D} {u v w : ℝ → ℝ → ℝ → ℝ}
    {U : StripParabolicWindowJet2D S t₀ t₁ u} {V : StripParabolicWindowJet2D S t₀ t₁ v}
    (hc : 0 < c₁) (hw : ∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t₀ t₁ → c₁ ≤ w x y t ∧ w x y t ≤ c₂)
    (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg) (hD : StripQuadraticDriftBound S P.b1)
    (ho : StripWindowOrder P Bl Br U V) (ho' : StripWindowOrder P Bl Br V U)
    (hγ : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t₀ t₁ → ∀ p q : ℝ, p < q →
      γ * (q - p) ≤ P.reaction x y t q - P.reaction x y t p) :
    WindowDecay t₀ t₁ (fun (p : S.domX.closed × ℝ) t => w p.1 p.2 t * (u p.1 p.2 t - v p.1 p.2 t)) (c₂ / c₁) γ := by
  apply weighted_window_decay hc (fun p t ht => hw p.1 p.1.2 p.2 t ht)
  intro M h0 p t ht
  simpa only [one_mul, mul_comm] using strip_parabolic_window_exp_contraction P hl hr ho ho' hD hγ
    (fun x hx y => h0 (⟨x, hx⟩, y)) p.1 p.1.2 p.2 t ht

/-- Package a weighted comparison or conjugate-contraction estimate at one `ε`. -/
def windowDecayFixedEps {X : Type*} {ε t₀ t₁ C γ : ℝ} {z : X → ℝ → ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hγ : 0 < γ) (h : WindowDecay t₀ t₁ z C γ) :
    FixedEpsExpStable .continuous ε (WindowDecay t₀ t₁ z) := ⟨hε, C, γ, hC, hγ, h⟩

/-- Package the same `C` and `γ` across a possibly varying family of spatial domains. -/
def windowDecayUniformEps {X : ℝ → Type*} {ε₀ t₀ t₁ C γ : ℝ} {z : (ε : ℝ) → X ε → ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hC : 0 < C) (hγ : 0 < γ) (h : ∀ ε ∈ Ioc 0 ε₀, WindowDecay t₀ t₁ (z ε) C γ) :
    UniformEpsExpStable .continuous ε₀ (fun ε => WindowDecay t₀ t₁ (z ε)) := ⟨hε₀, C, γ, hC, hγ, h⟩

end


end M6bSpecCtrl
