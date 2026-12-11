/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.OneDim.DriftDirichlet
import SingularPerturbation.Framework.CoupledRoots.CoupledSystems
import SingularPerturbation.Framework.Quasilinear.Core

/-! Fixed-interface scalar linear Dirichlet problems with independent flux weights. -/

namespace M7a1D

open Set M8bCoupledRoots

noncomputable section

/-- Right flux minus left flux, with the prescribed jump subtracted. -/
def driftFluxJumpResidual (κL κR J dL dR : ℝ) : ℝ :=
  κR * dR - κL * dL - J

/-- The stationary convention specializes to the moving-interface residual when the flux
weights are the side diffusion coefficients. -/
theorem driftFluxJumpResidual_eq_fluxJumpResidual (P : M8aRobinQL.TwoRegionTransmissionProblem1D)
    (dL dR t : ℝ) :
    driftFluxJumpResidual P.nuL P.nuR (P.fluxJumpTarget t) dL dR =
      P.fluxJumpResidual dL dR t := rfl

/-- A fixed interface represented by adjacent intervals, with one closed-side jet on each. -/
structure DriftTransmissionSolution (L R : Domain1D) (νL νR κL κR jump gL gR : ℝ)
    (aL aR bL bR fL fR uL uR : ℝ → ℝ) where
  leftJet : StrongSpaceC2On L uL
  rightJet : StrongSpaceC2On R uR
  left_boundary : uL L.a = gL
  right_boundary : uR R.b = gR
  trace_eq : uL L.b = uR R.a
  jump_eq : driftFluxJumpResidual κL κR jump (leftJet.fx L.b) (rightJet.fx R.a) = 0
  left_equation : ∀ x ∈ L.interior,
    -νL * leftJet.fxx x - aL x * leftJet.fx x + bL x * uL x = fL x
  right_equation : ∀ x ∈ R.interior,
    -νR * rightJet.fxx x - aR x * rightJet.fx x + bR x * uR x = fR x

private theorem hopf_bounds {D : Domain1D} {a b : ℝ → ℝ}
    (ha : ContinuousOn a D.closed) (hb : ContinuousOn b D.closed)
    (hb₀ : ∀ x ∈ D.closed, 0 ≤ b x) :
    ∃ B C, (∀ x ∈ D.interior, |-a x| ≤ B) ∧ (∀ x ∈ D.interior, 0 ≤ b x ∧ b x ≤ C) := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ ha.abs
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ hb
  exact ⟨|a x|, b y, fun z hz => by rw [abs_neg]; exact hx (Ioo_subset_Icc_self hz),
    fun z hz => ⟨hb₀ z (Ioo_subset_Icc_self hz), hy (Ioo_subset_Icc_self hz)⟩⟩

private theorem addScaled_equation {D : Domain1D} {ν p : ℝ} {a b f u φ : ℝ → ℝ}
    (U : StrongSpaceC2On D u) (Φ : StrongSpaceC2On D φ)
    (hu : ∀ x ∈ D.interior, -ν * U.fxx x - a x * U.fx x + b x * u x = f x)
    (hφ : ∀ x ∈ D.interior, -ν * Φ.fxx x - a x * Φ.fx x + b x * φ x = 0)
    (x : ℝ) (hx : x ∈ D.interior) :
    -ν * (U.addScaled Φ p).fxx x - a x * (U.addScaled Φ p).fx x + b x * (u x + p * φ x) = f x := by
  dsimp only [StrongSpaceC2On.addScaled]
  linear_combination hu x hx + p * hφ x hx

private theorem one_sub_supersolution {D : Domain1D} {ν : ℝ} {a b φ : ℝ → ℝ}
    (Φ : StrongSpaceC2On D φ) (hb : ∀ x ∈ D.closed, 0 ≤ b x)
    (hφ : ∀ x ∈ D.interior, -ν * Φ.fxx x - a x * Φ.fx x + b x * φ x = 0) :
    let V := (StrongSpaceC2On.constant D 1).addScaled Φ (-1)
    ∀ x ∈ D.interior, 0 ≤ ellipticLinearResidual ν (fun x => -a x) b x
      (1 + (-1) * φ x) (V.fx x) (V.fxx x) := by
  intro V x hx
  have he := addScaled_equation (ν := ν) (p := -1) (a := a)
    (StrongSpaceC2On.constant D 1) Φ
    (f := b) (fun y _ => by simp [StrongSpaceC2On.constant]) hφ x hx
  have hp := (hb x (Ioo_subset_Icc_self hx)).trans_eq he.symm
  simpa only [ellipticLinearResidual, neg_mul, sub_eq_add_neg] using hp


/-- Linear fixed-interface existence and uniqueness on the two closed intervals.
Solve each side at interface values zero and one, and determine the common value from
the jump. The denominator is strictly positive by the two inward Hopf estimates. -/
theorem elliptic_1d_drift_transmission_exists_unique {L R : Domain1D}
    {νL νR κL κR jump gL gR : ℝ} {aL aR bL bR fL fR : ℝ → ℝ}
    (_adjacent : L.b = R.a)
    (hνL : 0 < νL) (hνR : 0 < νR) (hκL : 0 < κL) (hκR : 0 < κR)
    (haL : ContDiffOn ℝ 1 aL L.closed) (haR : ContDiffOn ℝ 1 aR R.closed)
    (hbL : ContinuousOn bL L.closed) (hbR : ContinuousOn bR R.closed)
    (hbL₀ : ∀ x ∈ L.closed, 0 ≤ bL x) (hbR₀ : ∀ x ∈ R.closed, 0 ≤ bR x)
    (hfL : ContinuousOn fL L.closed) (hfR : ContinuousOn fR R.closed) :
    ∃ uL uR, Nonempty (DriftTransmissionSolution L R νL νR κL κR jump gL gR
      aL aR bL bR fL fR uL uR) ∧
      ∀ vL vR, DriftTransmissionSolution L R νL νR κL κR jump gL gR
        aL aR bL bR fL fR vL vR → EqOn uL vL L.closed ∧ EqOn uR vR R.closed := by
  obtain ⟨l₀, ⟨JL, hl₀a, hl₀b, hl₀⟩, _⟩ :=
    elliptic_1d_drift_linear_exists_unique (ga := gL) (gb := 0) hνL haL hbL hbL₀ hfL
  obtain ⟨r₀, ⟨JR, hr₀a, hr₀b, hr₀⟩, _⟩ :=
    elliptic_1d_drift_linear_exists_unique (ga := 0) (gb := gR) hνR haR hbR hbR₀ hfR
  obtain ⟨φL, ⟨ΦL, hφLa, hφLb, hφL⟩, _⟩ :=
    elliptic_1d_drift_linear_exists_unique (ga := 0) (gb := 1) hνL haL hbL hbL₀
      (continuousOn_const (c := (0 : ℝ)))
  obtain ⟨φR, ⟨ΦR, hφRa, hφRb, hφR⟩, _⟩ :=
    elliptic_1d_drift_linear_exists_unique (ga := 1) (gb := 0) hνR haR hbR hbR₀
      (continuousOn_const (c := (0 : ℝ)))
  obtain ⟨BL, CL, hBL, hCL⟩ := hopf_bounds haL.continuousOn hbL hbL₀
  obtain ⟨BR, CR, hBR, hCR⟩ := hopf_bounds haR.continuousOn hbR hbR₀
  let WL := (StrongSpaceC2On.constant L 1).addScaled ΦL (-1)
  let WR := (StrongSpaceC2On.constant R 1).addScaled ΦR (-1)
  have hLp : 0 < ΦL.fx L.b := by
    have H := hopf_1d_elliptic_right_endpoint hνL WL.toSpaceJet2On hBL hCL
      (one_sub_supersolution ΦL hbL₀ hφL)
      (by simp [hφLb])
      (by simp [hφLb, hφLa])
    simpa [WL, StrongSpaceC2On.toSpaceJet2On, StrongSpaceC2On.addScaled, StrongSpaceC2On.constant] using H.2
  have hRn : ΦR.fx R.a < 0 := by
    have H := hopf_1d_elliptic_left_endpoint hνR WR.toSpaceJet2On hBR hCR
      (one_sub_supersolution ΦR hbR₀ hφR)
      (by simp [hφRa])
      (by simp [hφRa, hφRb])
    simpa [WR, StrongSpaceC2On.toSpaceJet2On, StrongSpaceC2On.addScaled, StrongSpaceC2On.constant] using H.2
  let den := κL * ΦL.fx L.b - κR * ΦR.fx R.a
  let num := κR * JR.fx R.a - κL * JL.fx L.b - jump
  have hden : 0 < den :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg hκR hRn).trans (mul_pos hκL hLp))
  let p := num / den
  have hp : p * den = num := div_mul_cancel₀ _ hden.ne'
  let uL := fun s x => l₀ x + s * φL x
  let uR := fun s x => r₀ x + s * φR x
  let UL := fun s => JL.addScaled ΦL s
  let UR := fun s => JR.addScaled ΦR s
  have left (s : ℝ) : IsDriftLinearDirichlet L νL aL bL fL gL s (uL s) :=
    ⟨UL s, by simp [uL, hl₀a, hφLa], by simp [uL, hl₀b, hφLb], addScaled_equation JL ΦL hl₀ hφL⟩
  have right (s : ℝ) : IsDriftLinearDirichlet R νR aR bR fR s gR (uR s) :=
    ⟨UR s, by simp [uR, hr₀a, hφRa], by simp [uR, hr₀b, hφRb], addScaled_equation JR ΦR hr₀ hφR⟩
  have flux (s : ℝ) :
      driftFluxJumpResidual κL κR jump ((UL s).fx L.b) ((UR s).fx R.a) = num - s * den := by
    dsimp [UL, UR, StrongSpaceC2On.addScaled, driftFluxJumpResidual, num, den]
    ring
  refine ⟨uL p, uR p, ⟨⟨UL p, UR p, by simp [uL, hl₀a, hφLa], by simp [uR, hr₀b, hφRb],
    by simp [uL, uR, hl₀b, hr₀a, hφLb, hφRa], by rw [flux, hp, sub_self],
    addScaled_equation JL ΦL hl₀ hφL, addScaled_equation JR ΦR hr₀ hφR⟩⟩, ?_⟩
  intro vL vR V
  let s := vL L.b
  have eL := (left s).eqOn hνL haL.continuousOn hbL₀
    (show IsDriftLinearDirichlet L νL aL bL fL gL s vL from
      ⟨V.leftJet, V.left_boundary, rfl, V.left_equation⟩)
  have eR := (right s).eqOn hνR haR.continuousOn hbR₀
    (show IsDriftLinearDirichlet R νR aR bR fR s gR vR from
      ⟨V.rightJet, V.trace_eq.symm, V.right_boundary, V.right_equation⟩)
  have dl := (UL s).deriv_eq_of_eqOn V.leftJet eL (show L.b ∈ L.closed from ⟨L.hab.le, le_rfl⟩)
  have dr := (UR s).deriv_eq_of_eqOn V.rightJet eR (show R.a ∈ R.closed from ⟨le_rfl, R.hab.le⟩)
  have hs := flux s
  rw [dl, dr, V.jump_eq] at hs
  have eq : p = s := (mul_left_inj' hden.ne').mp (hp.trans (sub_eq_zero.mp hs.symm))
  rw [eq]
  exact ⟨eL, eR⟩

end

end M7a1D
